//! The virtual machine (D22): runs bytecode.
//!
//! It only gets programs that have been checked and verified, so it doesn't
//! look at types or contracts. What it still checks is what nobody has
//! proven: overflow, division by zero, ordering a NaN, indexes out of
//! range, missing keys and too many nested calls. Its errors are the same as the tree-walker's.
//!
//! Here is how a program moves from one instruction to another. What each of the
//! others does is in `runtime.rs`.

use std::io::{Read, Write};

use crate::bytecode::{Instr, Program};
use crate::interpreter::{MAX_CALL_DEPTH, too_many_calls};
use crate::object::Object;
use crate::runtime::{Runtime, Stop};

/// A call waiting for the one it made.
struct Caller {
    routine: usize,
    pc: usize,
    numbers: usize,
    objects: usize,
}

/// Run a program, writing what it prints to `out`.
pub fn run(program: &Program, input: &mut dyn Read, out: &mut dyn Write) -> Result<(), Stop> {
    let result = execute(program, input, out);
    // What was printed before an error comes out before it.
    out.flush()?;
    result
}

fn execute(program: &Program, input: &mut dyn Read, out: &mut dyn Write) -> Result<(), Stop> {
    let mut runtime = Runtime::new(program, input, out);
    // The registers of every call in progress, one after another.
    let mut all_numbers: Vec<u64> = vec![0; 1024];
    let mut all_objects: Vec<Object> = Vec::new();
    let mut callers: Vec<Caller> = Vec::new();

    let mut routine = program.routines.len() - 1;
    let mut pc = 0;
    // Where the registers of the current call start.
    let (mut numbers, mut objects) = (0, 0);

    // One turn of this loop per call and per return.
    loop {
        let current = &program.routines[routine];
        let code = current.code.as_slice();
        let end = numbers + current.numbers as usize;
        if all_numbers.len() < end {
            all_numbers.resize(end * 2, 0);
        }
        let end_objects = objects + current.objects as usize;
        if all_objects.len() < end_objects {
            all_objects.resize(end_objects * 2, Object::Empty);
        }
        let n = &mut all_numbers[numbers..end];
        let t = &mut all_objects[objects..end_objects];

        macro_rules! int {
            ($reg:expr) => {
                n[$reg as usize] as i64
            };
        }
        macro_rules! jump_if {
            ($condition:expr, $to:expr) => {
                if $condition {
                    pc = $to as usize;
                }
            };
        }
        let back = loop {
            let instr = code[pc];
            pc += 1;
            match instr {
                Instr::Jump(to) => pc = to as usize,
                Instr::JumpIf(a, to) => jump_if!(n[a as usize] != 0, to),
                Instr::JumpIfNot(a, to) => jump_if!(n[a as usize] == 0, to),
                Instr::JumpIfEqual(a, b, to) => jump_if!(n[a as usize] == n[b as usize], to),
                Instr::JumpIfNotEqual(a, b, to) => jump_if!(n[a as usize] != n[b as usize], to),
                Instr::JumpIfLess(a, b, to) => jump_if!(int!(a) < int!(b), to),
                Instr::JumpIfLessEqual(a, b, to) => jump_if!(int!(a) <= int!(b), to),
                Instr::JumpIfEqualConst(a, k, to) => jump_if!(int!(a) == i64::from(k), to),
                Instr::JumpIfNotEqualConst(a, k, to) => jump_if!(int!(a) != i64::from(k), to),
                Instr::JumpIfLessConst(a, k, to) => jump_if!(int!(a) < i64::from(k), to),
                Instr::JumpIfLessEqualConst(a, k, to) => jump_if!(int!(a) <= i64::from(k), to),
                Instr::JumpIfGreaterConst(a, k, to) => jump_if!(int!(a) > i64::from(k), to),
                Instr::JumpIfGreaterEqualConst(a, k, to) => jump_if!(int!(a) >= i64::from(k), to),

                Instr::Call {
                    function,
                    numbers: first,
                    objects: first_object,
                } => {
                    if callers.len() >= MAX_CALL_DEPTH {
                        let name = &program.routines[function as usize].name;
                        let span = current.spans[pc - 1];
                        return Err(Stop::Error(too_many_calls(name, span)));
                    }
                    callers.push(Caller {
                        routine,
                        pc,
                        numbers,
                        objects,
                    });
                    routine = function as usize;
                    pc = 0;
                    numbers += first as usize;
                    objects += first_object as usize;
                    break false;
                }
                Instr::Return(a) => {
                    n[0] = n[a as usize];
                    t.fill(Object::Empty);
                    break true;
                }
                Instr::ReturnObject(a) => {
                    t.swap(0, a as usize);
                    t[1..].fill(Object::Empty);
                    break true;
                }
                Instr::ReturnNil => {
                    t.fill(Object::Empty);
                    break true;
                }

                other => runtime.apply(other, n, t, &current.spans, pc - 1)?,
            }
        };
        if back {
            let Some(caller) = callers.pop() else { return Ok(()) };
            routine = caller.routine;
            pc = caller.pc;
            numbers = caller.numbers;
            objects = caller.objects;
        }
    }
}

// An instruction has to stay small: the VM reads one per step.
const _: () = assert!(size_of::<Instr>() == 16);

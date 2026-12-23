//! The virtual machine (D22): runs bytecode.
//!
//! It only gets programs that have been checked and verified, so it doesn't
//! look at types or contracts. What it still checks is what nobody has
//! proven: overflow, division by zero, ordering a NaN and too many nested
//! calls. Its errors are the same as the tree-walker's.

use std::io::{self, Write};
use std::rc::Rc;

use crate::bytecode::{Instr, Program};
use crate::diagnostic::{Code, Diagnostic};
use crate::interpreter::{MAX_CALL_DEPTH, Value, too_many_calls};

/// Why a program stopped before its end.
pub enum Stop {
    Error(Diagnostic),
    /// The output couldn't be written.
    Output(io::Error),
}

impl From<io::Error> for Stop {
    fn from(error: io::Error) -> Self {
        Stop::Output(error)
    }
}

/// A call waiting for the one it made.
struct Caller {
    routine: usize,
    pc: usize,
    numbers: usize,
    texts: usize,
}

/// Run a program, writing what it prints to `out`.
pub fn run(program: &Program, out: &mut dyn Write) -> Result<(), Stop> {
    let result = execute(program, out);
    // What was printed before an error comes out before it.
    out.flush()?;
    result
}

fn execute(program: &Program, out: &mut dyn Write) -> Result<(), Stop> {
    let empty: Rc<str> = Rc::from("");
    // The registers of every call in progress, one after another.
    let mut all_numbers: Vec<u64> = vec![0; 1024];
    let mut all_texts: Vec<Rc<str>> = Vec::new();
    let mut callers: Vec<Caller> = Vec::new();

    let mut routine = program.routines.len() - 1;
    let mut pc = 0;
    // Where the registers of the current call start.
    let (mut numbers, mut texts) = (0, 0);

    // One turn of this loop per call and per return.
    loop {
        let current = &program.routines[routine];
        let code = current.code.as_slice();
        let end = numbers + current.numbers as usize;
        if all_numbers.len() < end {
            all_numbers.resize(end * 2, 0);
        }
        let end_texts = texts + current.texts as usize;
        if all_texts.len() < end_texts {
            all_texts.resize(end_texts * 2, Rc::clone(&empty));
        }
        let n = &mut all_numbers[numbers..end];
        let t = &mut all_texts[texts..end_texts];

        macro_rules! fail {
            ($code:expr, $message:expr) => {
                return Err(Stop::Error(Diagnostic::new(
                    $code,
                    current.spans[pc - 1],
                    $message,
                )))
            };
        }
        macro_rules! int {
            ($reg:expr) => {
                n[$reg as usize] as i64
            };
        }
        macro_rules! float {
            ($reg:expr) => {
                f64::from_bits(n[$reg as usize])
            };
        }
        macro_rules! set_int {
            ($reg:expr, $result:expr) => {
                match $result {
                    Some(value) => n[$reg as usize] = value as u64,
                    None => fail!(Code::E301, "Integer overflow"),
                }
            };
        }
        macro_rules! jump_if {
            ($condition:expr, $to:expr) => {
                if $condition {
                    pc = $to as usize;
                }
            };
        }
        macro_rules! order {
            ($d:expr, $a:expr, $b:expr, $op:tt) => {{
                let (a, b) = (float!($a), float!($b));
                if a.is_nan() || b.is_nan() {
                    fail!(Code::E305, "Cannot compare NaN");
                }
                n[$d as usize] = u64::from(a $op b);
            }};
        }

        let back = loop {
            let instr = code[pc];
            pc += 1;
            match instr {
                Instr::Int(d, k) => n[d as usize] = k as u64,
                Instr::Float(d, k) => n[d as usize] = k.to_bits(),
                Instr::Text(d, k) => t[d as usize] = Rc::clone(&program.constants[k as usize]),
                Instr::Move(d, a) => n[d as usize] = n[a as usize],
                Instr::MoveText(d, a) => t[d as usize] = Rc::clone(&t[a as usize]),
                Instr::ToFloat(d, a) => n[d as usize] = (int!(a) as f64).to_bits(),

                Instr::Add(d, a, b) => set_int!(d, int!(a).checked_add(int!(b))),
                Instr::Sub(d, a, b) => set_int!(d, int!(a).checked_sub(int!(b))),
                Instr::Mul(d, a, b) => set_int!(d, int!(a).checked_mul(int!(b))),
                Instr::FloorDiv(d, a, b) => {
                    let (a, b) = (int!(a), int!(b));
                    if b == 0 {
                        fail!(Code::E302, "Division by zero");
                    }
                    // Rust rounds towards zero; `//` rounds down (D9).
                    set_int!(d, a.checked_div(b).map(|q| {
                        let r = a % b;
                        if r != 0 && (r < 0) != (b < 0) { q - 1 } else { q }
                    }))
                }
                Instr::Negate(d, a) => set_int!(d, int!(a).checked_neg()),
                Instr::AddConst(d, a, k) => set_int!(d, int!(a).checked_add(i64::from(k))),
                Instr::MulConst(d, a, k) => set_int!(d, int!(a).checked_mul(i64::from(k))),
                Instr::FloorDivConst(d, a, k) => {
                    n[d as usize] = int!(a).div_euclid(i64::from(k)) as u64;
                }

                Instr::AddFloat(d, a, b) => n[d as usize] = (float!(a) + float!(b)).to_bits(),
                Instr::SubFloat(d, a, b) => n[d as usize] = (float!(a) - float!(b)).to_bits(),
                Instr::MulFloat(d, a, b) => n[d as usize] = (float!(a) * float!(b)).to_bits(),
                Instr::DivFloat(d, a, b) => {
                    if float!(b) == 0.0 {
                        fail!(Code::E302, "Division by zero");
                    }
                    n[d as usize] = (float!(a) / float!(b)).to_bits();
                }
                Instr::FloorDivFloat(d, a, b) => {
                    if float!(b) == 0.0 {
                        fail!(Code::E302, "Division by zero");
                    }
                    n[d as usize] = (float!(a) / float!(b)).floor().to_bits();
                }
                Instr::NegateFloat(d, a) => n[d as usize] = (-float!(a)).to_bits(),

                Instr::Join(d, a, b) => {
                    let joined = [&*t[a as usize], &*t[b as usize]].concat();
                    t[d as usize] = Rc::from(joined);
                }

                Instr::Equal(d, a, b) => {
                    n[d as usize] = u64::from(n[a as usize] == n[b as usize]);
                }
                Instr::NotEqual(d, a, b) => {
                    n[d as usize] = u64::from(n[a as usize] != n[b as usize]);
                }
                Instr::Less(d, a, b) => n[d as usize] = u64::from(int!(a) < int!(b)),
                Instr::LessEqual(d, a, b) => n[d as usize] = u64::from(int!(a) <= int!(b)),
                Instr::EqualFloat(d, a, b) => n[d as usize] = u64::from(float!(a) == float!(b)),
                Instr::LessFloat(d, a, b) => order!(d, a, b, <),
                Instr::LessEqualFloat(d, a, b) => order!(d, a, b, <=),
                Instr::EqualText(d, a, b) => {
                    n[d as usize] = u64::from(t[a as usize] == t[b as usize]);
                }
                Instr::Not(d, a) => n[d as usize] = n[a as usize] ^ 1,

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
                    texts: first_text,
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
                        texts,
                    });
                    routine = function as usize;
                    pc = 0;
                    numbers += first as usize;
                    texts += first_text as usize;
                    break false;
                }
                Instr::Return(a) => {
                    n[0] = n[a as usize];
                    break true;
                }
                Instr::ReturnText(a) => {
                    t.swap(0, a as usize);
                    break true;
                }
                Instr::ReturnNil => break true,

                Instr::PrintInt(a) => writeln!(out, "{}", int!(a))?,
                Instr::PrintFloat(a) => writeln!(out, "{}", Value::Float(float!(a)))?,
                Instr::PrintBool(a) => writeln!(out, "{}", n[a as usize] != 0)?,
                Instr::PrintText(a) => writeln!(out, "{}", t[a as usize])?,
                Instr::PrintNil => writeln!(out, "nil")?,
            }
        };
        if back {
            let Some(caller) = callers.pop() else { return Ok(()) };
            routine = caller.routine;
            pc = caller.pc;
            numbers = caller.numbers;
            texts = caller.texts;
        }
    }
}

// An instruction has to stay small: the VM reads one per step.
const _: () = assert!(size_of::<Instr>() == 16);

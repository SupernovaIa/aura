//! From bytecode to machine code (D27).
//!
//! One pass, one instruction at a time. Jumps, calls and numbers have their own
//! code here, and so do the parts of lists that matter for speed. The rest
//! calls `Runtime::apply`, which finds the number registers in their slots.
//!
//! It doesn't know which machine it writes for: each one has an assembler with the
//! same operations (D29), which says what every machine register is for. Here
//! they have names: `A`, `B` and `C` hold something during one instruction.
//!
//! Each call has this in the stack, from the lowest address: the arguments
//! that don't fit in registers for the calls it makes, a slot for each number
//! register, two more for a result, the registers it has to restore, and the
//! return address.

use std::mem::offset_of;

use super::asm::{If, Label, R};
use super::machine::{
    A, ARGS, Asm, B, C, CALLS_LEFT, CONTEXT, FLOAT_A, FLOAT_B, MACHINE, OBJECTS, PLACE, RESULT,
    RUST_ARGS, SP,
};
#[cfg(test)]
use super::machine::SMALL_MACHINE;
use super::plan::{Calls, Home, Plan, numbers, params, plan, result};
use super::{Context, Failed, Layout};
use crate::bytecode::{Instr, Kind, Program, Reg, Routine};
use crate::interpreter::MAX_CALL_DEPTH;
use crate::object::Object;

/// Arguments that go in registers.
const IN_REGISTERS: Reg = ARGS.len() as Reg;
const OBJECT_SIZE: u32 = size_of::<Object>() as u32;

pub struct Code {
    pub bytes: Vec<u8>,
    /// The stack that the deepest calls can need.
    pub stack: usize,
}

/// Something that rarely happens, whose code goes after the routine's.
enum Rare {
    /// `Runtime::apply` does the instruction, or reports what is wrong.
    Apply,
    Fail(Failed),
    /// Make room for the objects of this call.
    Grow,
    /// Let go of the objects of this call, from this one.
    Clear(u32),
}

struct Detour {
    rare: Rare,
    pc: usize,
    from: Label,
    back: Label,
}

struct Translator<'a> {
    program: &'a Program,
    layout: &'a Layout,
    asm: Asm,
    routines: Vec<Label>,
    /// Where the program ends, well or not.
    exit: Label,

    // Of the routine it is in.
    index: usize,
    routine: &'a Routine,
    plan: Plan,
    /// Where its slots start.
    slots: u32,
    detours: Vec<Detour>,
    failed: Label,
}

pub fn translate(program: &Program, layout: &Layout, small: bool) -> Option<Code> {
    let machine = &MACHINE;
    #[cfg(test)]
    let machine = if small { &SMALL_MACHINE } else { machine };
    #[cfg(not(test))]
    let _ = small;

    let mut asm = Asm::default();
    let mut routines: Vec<Label> = program.routines.iter().map(|_| asm.label()).collect();
    let exit = asm.label();
    asm.enter(routines[routines.len() - 1], exit);
    let mut largest = 0;
    for (index, routine) in program.routines.iter().enumerate() {
        let mut translator = Translator {
            program,
            layout,
            plan: plan(program, routine, machine, calls),
            slots: 8 * stack_args(program, routine),
            failed: asm.label(),
            asm,
            routines,
            exit,
            index,
            routine,
            detours: Vec::new(),
        };
        largest = largest.max(translator.routine()?);
        (asm, routines) = (translator.asm, translator.routines);
    }
    Some(Code {
        bytes: asm.finish()?,
        stack: largest as usize * (MAX_CALL_DEPTH + 1),
    })
}

fn calls(instr: Instr) -> Calls {
    use Instr::*;
    match instr {
        Int(..) | Float(..) | Move(..) | ToFloat(..) | Add(..) | Sub(..) | Mul(..)
        | FloorDiv(..) | Negate(..) | AddConst(..) | MulConst(..) | FloorDivConst(..)
        | Mod(..) | ModConst(..)
        | AddFloat(..) | SubFloat(..) | MulFloat(..) | DivFloat(..) | FloorDivFloat(..)
        | NegateFloat(..) | Equal(..) | NotEqual(..) | Less(..) | LessEqual(..)
        | EqualFloat(..) | LessFloat(..) | LessEqualFloat(..) | Not(..) | Return(..)
        | ReturnObject(..) | ReturnNil | GetFieldNumber(..) | Unboxed(..) | IsNil(..) => Calls::Never,
        Len(..) | GetNumber(..) | SetNumber(..) | PushNumber(..) | MoveObject(..) | Drop(..)
        | GetObject(..) | TakeObject(..) | SetObject(..) | PushObject(..) | GetFieldObject(..)
        | TakeField(..) | SetFieldNumber(..) | SetFieldObject(..) | Boxed(..) => Calls::Rarely,
        _ if instr.target().is_some() => Calls::Never,
        _ => Calls::Always,
    }
}

/// How many arguments go in the stack in the calls of this routine, at most.
fn stack_args(program: &Program, routine: &Routine) -> u32 {
    let args = routine.code.iter().map(|instr| match instr {
        Instr::Call { function, .. } => {
            params(&program.routines[*function as usize]).count() as u32
        }
        _ => 0,
    });
    args.max().unwrap_or(0).saturating_sub(IN_REGISTERS)
}

impl Translator<'_> {
    // --- Number registers ---

    fn slot(&self, reg: Reg) -> u32 {
        self.slots + 8 * reg
    }

    /// The machine register with this integer: its home, or `scratch` after
    /// bringing it.
    fn int(&mut self, reg: Reg, scratch: R) -> R {
        match self.plan.homes[reg as usize] {
            Home::Int(x) => return x,
            Home::Float(d) => self.asm.bits_from_float(scratch, d),
            Home::Slot => self.asm.ldr(scratch, SP, self.slot(reg)),
        }
        scratch
    }

    fn float(&mut self, reg: Reg, scratch: R) -> R {
        match self.plan.homes[reg as usize] {
            Home::Float(d) => return d,
            Home::Int(x) => self.asm.float_from_bits(scratch, x),
            Home::Slot => self.asm.ldr_float(scratch, SP, self.slot(reg)),
        }
        scratch
    }

    /// Where to compute an integer that goes to this register. `put_int`
    /// takes it home after.
    fn int_for(&self, reg: Reg) -> R {
        match self.plan.homes[reg as usize] {
            Home::Int(x) => x,
            _ => A,
        }
    }

    fn float_for(&self, reg: Reg) -> R {
        match self.plan.homes[reg as usize] {
            Home::Float(d) => d,
            _ => FLOAT_A,
        }
    }

    fn put_int(&mut self, reg: Reg, from: R) {
        match self.plan.homes[reg as usize] {
            Home::Int(x) => self.asm.mov(x, from),
            Home::Float(d) => self.asm.float_from_bits(d, from),
            Home::Slot => self.asm.str(from, SP, self.slot(reg)),
        }
    }

    fn put_float(&mut self, reg: Reg, from: R) {
        match self.plan.homes[reg as usize] {
            Home::Float(d) => self.asm.fmov(d, from),
            Home::Int(x) => self.asm.bits_from_float(x, from),
            Home::Slot => self.asm.str_float(from, SP, self.slot(reg)),
        }
    }

    /// Copy a register from its home to its slot, or back.
    fn save(&mut self, reg: Reg) {
        match self.plan.homes[reg as usize] {
            Home::Int(x) => self.asm.str(x, SP, self.slot(reg)),
            Home::Float(d) => self.asm.str_float(d, SP, self.slot(reg)),
            Home::Slot => {}
        }
    }

    fn load(&mut self, reg: Reg) {
        match self.plan.homes[reg as usize] {
            Home::Int(x) => self.asm.ldr(x, SP, self.slot(reg)),
            Home::Float(d) => self.asm.ldr_float(d, SP, self.slot(reg)),
            Home::Slot => {}
        }
    }

    // --- Routines ---

    /// Returns how much stack each call takes.
    fn routine(&mut self) -> Option<u32> {
        let kept_ints = self.plan.kept_ints.clone();
        let kept_floats = self.plan.kept_floats.clone();
        let rest = (self.slot(self.routine.numbers) + 16).next_multiple_of(16);
        if rest >= 1 << 24 || self.routine.objects >= (1 << 24) / OBJECT_SIZE {
            return None;
        }

        self.asm.land(self.routines[self.index]);
        let saved = self.asm.open(&kept_ints, &kept_floats, rest);
        assert!((saved + rest).is_multiple_of(16), "Rust needs its stack like that");

        // First the ones in registers, which the others would write over.
        for (reg, kind) in params(self.routine) {
            if !self.plan.alive_at_start.contains(&reg) {
                continue;
            }
            match (kind, reg < IN_REGISTERS) {
                (Kind::Float, true) => self.put_float(reg, reg as R),
                (_, true) => self.put_int(reg, ARGS[reg as usize]),
                (_, false) => {
                    let offset = rest + saved + 8 * (reg - IN_REGISTERS);
                    self.asm.ldr(A, SP, offset);
                    self.put_int(reg, A);
                }
            }
        }
        let objects = self.routine.objects;
        if objects > 0 {
            self.asm.ldr(A, CONTEXT, offset_of!(Context, objects_end) as u32);
            self.asm.add_bytes(B, OBJECTS, objects * OBJECT_SIZE);
            self.asm.cmp(B, A);
            let (from, back) = self.detour(Rare::Grow, 0);
            self.asm.b_if(If::Above, from);
            self.asm.land(back);
        }

        let starts: Vec<Label> = self.routine.code.iter().map(|_| self.asm.label()).collect();
        let leave = self.asm.label();
        for (pc, instr) in self.routine.code.iter().enumerate() {
            self.asm.land(starts[pc]);
            self.instr(pc, *instr, &starts, leave);
        }
        // The last instruction never goes on to a next one.
        self.asm.brk();

        // The result is already where the caller expects it.
        self.asm.land(leave);
        let from = u32::from(crate::compiler::is_object(self.routine.result));
        if objects > from {
            let (clear, back) = self.detour(Rare::Clear(from), 0);
            if objects - from > 8 {
                self.asm.b(clear);
            } else {
                for object in from..objects {
                    self.release(OBJECTS, object * OBJECT_SIZE, clear);
                    self.asm.clear(OBJECTS, object * OBJECT_SIZE);
                }
            }
            self.asm.land(back);
        }
        self.asm.close(&kept_ints, &kept_floats, rest);

        for detour in std::mem::take(&mut self.detours) {
            self.rare(detour);
        }
        self.asm.land(self.failed);
        self.asm.b(self.exit);
        Some(saved + rest)
    }

    // --- What rarely happens ---

    fn detour(&mut self, rare: Rare, pc: usize) -> (Label, Label) {
        let (from, back) = (self.asm.label(), self.asm.label());
        self.detours.push(Detour { rare, pc, from, back });
        (from, back)
    }

    fn fail_if(&mut self, condition: If, failed: Failed, pc: usize) {
        let (from, back) = self.detour(Rare::Fail(failed), pc);
        self.asm.b_if(condition, from);
        self.asm.land(back);
    }

    fn rare(&mut self, detour: Detour) {
        self.asm.land(detour.from);
        match detour.rare {
            Rare::Apply => {
                let alive = self.plan.alive.remove(&detour.pc).unwrap_or_default();
                alive.iter().for_each(|reg| self.save(*reg));
                self.apply(detour.pc);
                self.load_free(&alive);
            }
            Rare::Fail(failed) => {
                self.asm.number(RUST_ARGS[1], failed as i64);
                self.position(2, detour.pc);
                self.call(offset_of!(Context, fail));
                self.asm.b(self.failed);
                return;
            }
            Rare::Grow => {
                let alive = self.plan.alive_at_start.clone();
                alive.iter().for_each(|reg| self.save(*reg));
                self.asm.mov(RUST_ARGS[1], OBJECTS);
                self.asm.number(RUST_ARGS[2], i64::from(self.routine.objects));
                self.call(offset_of!(Context, grow));
                self.asm.mov(OBJECTS, RESULT);
                self.load_free(&alive);
            }
            Rare::Clear(from) => {
                let saved = self.slot(self.routine.numbers);
                self.asm.str(RESULT, SP, saved);
                self.asm.str_float(0, SP, saved + 8);
                self.asm.add_bytes(RUST_ARGS[1], OBJECTS, from * OBJECT_SIZE);
                self.asm.number(RUST_ARGS[2], i64::from(self.routine.objects - from));
                self.call(offset_of!(Context, clear));
                self.asm.ldr(RESULT, SP, saved);
                self.asm.ldr_float(0, SP, saved + 8);
            }
        }
        self.asm.b(detour.back);
    }

    /// Bring back the registers that a call has destroyed.
    fn load_free(&mut self, regs: &[Reg]) {
        for reg in regs {
            let kept = match self.plan.homes[*reg as usize] {
                Home::Int(x) => MACHINE.kept_ints.contains(&x),
                Home::Float(d) => MACHINE.kept_floats.contains(&d),
                Home::Slot => true,
            };
            if !kept {
                self.load(*reg);
            }
        }
    }

    /// Call one of the functions of the context, which is its first argument.
    fn call(&mut self, function: usize) {
        self.asm.mov(RUST_ARGS[0], CONTEXT);
        self.asm.call_rust(function);
    }

    /// The position of an instruction, in two arguments from this one.
    fn position(&mut self, first: usize, pc: usize) {
        self.asm.number(RUST_ARGS[first], self.index as i64);
        self.asm.number(RUST_ARGS[first + 1], pc as i64);
    }

    /// Let `Runtime::apply` do an instruction.
    fn apply(&mut self, pc: usize) {
        let (write, reads) = numbers(self.program, self.routine.code[pc]);
        reads.iter().for_each(|(reg, _)| self.save(*reg));
        self.asm.mov(RUST_ARGS[1], OBJECTS);
        self.asm.add_bytes(RUST_ARGS[2], SP, self.slots);
        self.position(3, pc);
        self.call(offset_of!(Context, apply));
        self.asm.cbnz(RESULT, self.failed);
        if let Some((reg, _)) = write {
            self.load(reg);
        }
    }

    // --- Instructions ---

    fn instr(&mut self, pc: usize, instr: Instr, starts: &[Label], leave: Label) {
        let label = |to: u32| starts[to as usize];
        match instr {
            Instr::Int(d, k) => {
                let to = self.int_for(d);
                self.asm.number(to, k);
                self.put_int(d, to);
            }
            Instr::Float(d, k) => {
                let to = self.float_for(d);
                if !self.asm.float(to, k) {
                    self.asm.number(A, k.to_bits() as i64);
                    self.asm.float_from_bits(to, A);
                }
                self.put_float(d, to);
            }
            Instr::Move(d, a) => match self.plan.homes[a as usize] {
                Home::Float(from) => self.put_float(d, from),
                Home::Int(from) => self.put_int(d, from),
                Home::Slot => match self.plan.homes[d as usize] {
                    Home::Float(to) => drop(self.float(a, to)),
                    Home::Int(to) => drop(self.int(a, to)),
                    Home::Slot => {
                        let from = self.int(a, A);
                        self.put_int(d, from);
                    }
                },
            },
            Instr::ToFloat(d, a) => {
                let (a, to) = (self.int(a, A), self.float_for(d));
                self.asm.float_from_int(to, a);
                self.put_float(d, to);
            }

            Instr::Add(d, a, b) => {
                let (a, b, to) = (self.int(a, A), self.int(b, B), self.int_for(d));
                self.asm.adds(to, a, b);
                self.fail_if(If::Overflow, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::Sub(d, a, b) => {
                let (a, b, to) = (self.int(a, A), self.int(b, B), self.int_for(d));
                self.asm.subs(to, a, b);
                self.fail_if(If::Overflow, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::Mul(d, a, b) => {
                let (a, b, to) = (self.int(a, A), self.int(b, B), self.int_for(d));
                let failed = self.asm.product(to, a, b);
                self.fail_if(failed, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::MulConst(d, a, k) => {
                let (a, to) = (self.int(a, A), self.int_for(d));
                let failed = self.asm.product_const(to, a, k);
                self.fail_if(failed, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::Negate(d, a) => {
                let (a, to) = (self.int(a, A), self.int_for(d));
                self.asm.negs(to, a);
                self.fail_if(If::Overflow, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::AddConst(d, a, k) => {
                let (a, to) = (self.int(a, A), self.int_for(d));
                self.asm.adds_const(to, a, k);
                self.fail_if(If::Overflow, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::FloorDiv(d, a, b) => {
                let (a, b) = (self.int(a, A), self.int(b, B));
                let (zero, back) = self.detour(Rare::Fail(Failed::DivisionByZero), pc);
                self.asm.cbz(b, zero);
                self.asm.land(back);
                let (big, back) = self.detour(Rare::Fail(Failed::Overflow), pc);
                self.asm.b_if_too_big(a, b, big);
                self.asm.land(back);
                let to = self.int_for(d);
                self.asm.floor_div(to, a, b);
                self.put_int(d, to);
            }
            Instr::FloorDivConst(d, a, k) => {
                let (a, to) = (self.int(a, A), self.int_for(d));
                if k.count_ones() == 1 {
                    self.asm.asr(to, a, k.trailing_zeros());
                } else {
                    self.asm.floor_div_const(to, a, k);
                }
                self.put_int(d, to);
            }
            Instr::Mod(d, a, b) => {
                let (a, b) = (self.int(a, A), self.int(b, B));
                let (zero, back) = self.detour(Rare::Fail(Failed::DivisionByZero), pc);
                self.asm.cbz(b, zero);
                self.asm.land(back);
                let to = self.int_for(d);
                self.asm.floor_mod(to, a, b);
                self.put_int(d, to);
            }
            Instr::ModConst(d, a, k) => {
                let (a, to) = (self.int(a, A), self.int_for(d));
                self.asm.floor_mod_const(to, a, k);
                self.put_int(d, to);
            }

            Instr::AddFloat(d, a, b) => self.floats(d, a, b, Asm::fadd),
            Instr::SubFloat(d, a, b) => self.floats(d, a, b, Asm::fsub),
            Instr::MulFloat(d, a, b) => self.floats(d, a, b, Asm::fmul),
            Instr::DivFloat(d, a, b) | Instr::FloorDivFloat(d, a, b) => {
                let divisor = self.float(b, FLOAT_B);
                let (zero, back) = self.detour(Rare::Fail(Failed::DivisionByZero), pc);
                self.asm.b_if_float_zero(divisor, zero);
                self.asm.land(back);
                let (a, to) = (self.float(a, FLOAT_A), self.float_for(d));
                self.asm.fdiv(to, a, divisor);
                if let Instr::FloorDivFloat(..) = instr {
                    self.asm.round_down(to, to);
                }
                self.put_float(d, to);
            }
            Instr::NegateFloat(d, a) => {
                let (a, to) = (self.float(a, FLOAT_A), self.float_for(d));
                self.asm.fneg(to, a);
                self.put_float(d, to);
            }

            Instr::Equal(d, a, b) => self.compare(d, a, b, If::Equal),
            Instr::NotEqual(d, a, b) => self.compare(d, a, b, If::NotEqual),
            Instr::Less(d, a, b) => self.compare(d, a, b, If::Less),
            Instr::LessEqual(d, a, b) => self.compare(d, a, b, If::LessEqual),
            Instr::EqualFloat(d, a, b) => {
                let (a, b, to) = (self.float(a, FLOAT_A), self.float(b, FLOAT_B), self.int_for(d));
                self.asm.equal_floats(to, a, b);
                self.put_int(d, to);
            }
            Instr::LessFloat(d, a, b) => {
                self.compare_floats(a, b, pc);
                self.set(d, If::LessFloat);
            }
            Instr::LessEqualFloat(d, a, b) => {
                self.compare_floats(a, b, pc);
                self.set(d, If::LessEqualFloat);
            }
            Instr::Not(d, a) => {
                let (a, to) = (self.int(a, A), self.int_for(d));
                self.asm.not(to, a);
                self.put_int(d, to);
            }

            Instr::Jump(to) => {
                if to as usize != pc + 1 {
                    self.asm.b(label(to));
                }
            }
            Instr::JumpIf(a, to) => {
                let a = self.int(a, A);
                self.asm.cbnz(a, label(to));
            }
            Instr::JumpIfNot(a, to) => {
                let a = self.int(a, A);
                self.asm.cbz(a, label(to));
            }
            Instr::JumpIfEqual(a, b, to) => self.jump_if(a, b, If::Equal, label(to)),
            Instr::JumpIfNotEqual(a, b, to) => self.jump_if(a, b, If::NotEqual, label(to)),
            Instr::JumpIfLess(a, b, to) => self.jump_if(a, b, If::Less, label(to)),
            Instr::JumpIfLessEqual(a, b, to) => self.jump_if(a, b, If::LessEqual, label(to)),
            Instr::JumpIfEqualConst(a, k, to) => self.jump_if_const(a, k, If::Equal, label(to)),
            Instr::JumpIfNotEqualConst(a, k, to) => {
                self.jump_if_const(a, k, If::NotEqual, label(to));
            }
            Instr::JumpIfLessConst(a, k, to) => self.jump_if_const(a, k, If::Less, label(to)),
            Instr::JumpIfLessEqualConst(a, k, to) => {
                self.jump_if_const(a, k, If::LessEqual, label(to));
            }
            Instr::JumpIfGreaterConst(a, k, to) => {
                self.jump_if_const(a, k, If::Greater, label(to));
            }
            Instr::JumpIfGreaterEqualConst(a, k, to) => {
                self.jump_if_const(a, k, If::GreaterEqual, label(to));
            }

            Instr::Call { function, numbers: first, objects } => {
                self.call_routine(function, first, objects, pc);
            }
            Instr::Return(a) => {
                match result(self.routine) {
                    Some(Kind::Float) => {
                        let a = self.float(a, 0);
                        self.asm.fmov(0, a);
                    }
                    _ => {
                        let a = self.int(a, RESULT);
                        self.asm.mov(RESULT, a);
                    }
                }
                self.asm.b(leave);
            }
            Instr::ReturnObject(a) => {
                // The caller takes it from the first one.
                if a != 0 {
                    for word in (0..OBJECT_SIZE).step_by(8) {
                        self.asm.ldr(A, OBJECTS, word);
                        self.asm.ldr(B, OBJECTS, a * OBJECT_SIZE + word);
                        self.asm.str(B, OBJECTS, word);
                        self.asm.str(A, OBJECTS, a * OBJECT_SIZE + word);
                    }
                }
                self.asm.b(leave);
            }
            Instr::ReturnNil => self.asm.b(leave),

            Instr::Len(d, a) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.asm.ldr(A, OBJECTS, a * OBJECT_SIZE);
                self.asm.cmp_const(A, self.layout.map as i32);
                self.asm.b_if(If::Equal, rare);
                self.list(a);
                let to = self.int_for(d);
                self.asm.ldr(to, B, self.layout.len);
                self.put_int(d, to);
                self.asm.land(back);
            }
            Instr::GetNumber(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.list(a);
                let i = self.position_in_list(b, rare);
                self.asm.ldr(B, B, self.layout.items);
                if let Home::Float(to) = self.plan.homes[d as usize] {
                    self.asm.ldr_float_item(to, B, i);
                } else {
                    let to = self.int_for(d);
                    self.asm.ldr_item(to, B, i);
                    self.put_int(d, to);
                }
                self.asm.land(back);
            }
            Instr::SetNumber(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                let i = self.position_in_list(a, rare);
                self.asm.ldr(B, B, self.layout.items);
                self.store_item(b, i);
                self.asm.land(back);
            }
            Instr::MoveObject(d, a) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                let (from, to) = (a * OBJECT_SIZE, d * OBJECT_SIZE);
                self.release(OBJECTS, to, rare);
                self.share((OBJECTS, from), (OBJECTS, to));
                self.asm.land(back);
            }
            Instr::Drop(a) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.release(OBJECTS, a * OBJECT_SIZE, rare);
                self.asm.clear(OBJECTS, a * OBJECT_SIZE);
                self.asm.land(back);
            }
            Instr::Boxed(d, a) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                let to = d * OBJECT_SIZE;
                self.release(OBJECTS, to, rare);
                self.asm.number(A, i64::from(Object::NUMBER));
                self.asm.str(A, OBJECTS, to);
                if let Home::Float(from) = self.plan.homes[a as usize] {
                    self.asm.str_float(from, OBJECTS, to + 8);
                } else {
                    let from = self.int(a, A);
                    self.asm.str(from, OBJECTS, to + 8);
                }
                self.asm.land(back);
            }
            Instr::Unboxed(d, a) => {
                let number = a * OBJECT_SIZE + 8;
                if let Home::Float(to) = self.plan.homes[d as usize] {
                    self.asm.ldr_float(to, OBJECTS, number);
                } else {
                    let to = self.int_for(d);
                    self.asm.ldr(to, OBJECTS, number);
                    self.put_int(d, to);
                }
            }
            Instr::IsNil(d, a) => {
                self.asm.ldr(A, OBJECTS, a * OBJECT_SIZE);
                self.asm.cmp_const(A, 0);
                self.set(d, If::Equal);
            }
            Instr::GetObject(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.list(a);
                self.object_in_list(b, rare);
                self.release(OBJECTS, d * OBJECT_SIZE, rare);
                self.share((PLACE, 0), (OBJECTS, d * OBJECT_SIZE));
                self.asm.land(back);
            }
            Instr::TakeObject(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(a, rare);
                self.object_in_list(b, rare);
                self.release(OBJECTS, d * OBJECT_SIZE, rare);
                self.copy_object((PLACE, 0), (OBJECTS, d * OBJECT_SIZE));
                self.asm.clear(PLACE, 0);
                self.asm.land(back);
            }
            Instr::SetObject(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                self.object_in_list(a, rare);
                self.release(PLACE, 0, rare);
                self.share((OBJECTS, b * OBJECT_SIZE), (PLACE, 0));
                self.asm.land(back);
            }
            Instr::PushObject(d, a) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                self.push(rare);
                self.item_address(A);
                self.share((OBJECTS, a * OBJECT_SIZE), (PLACE, 0));
                self.asm.land(back);
            }
            Instr::PushNumber(d, a) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                self.push(rare);
                self.asm.ldr(B, B, self.layout.items);
                self.store_item(a, A);
                self.asm.land(back);
            }

            Instr::GetFieldNumber(d, a, k) => {
                self.list(a);
                let number = self.field(k) + 8;
                if let Home::Float(to) = self.plan.homes[d as usize] {
                    self.asm.ldr_float(to, PLACE, number);
                } else {
                    let to = self.int_for(d);
                    self.asm.ldr(to, PLACE, number);
                    self.put_int(d, to);
                }
            }
            Instr::SetFieldNumber(d, k, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                let number = self.field(k) + 8;
                if let Home::Float(from) = self.plan.homes[b as usize] {
                    self.asm.str_float(from, PLACE, number);
                } else {
                    let from = self.int(b, C);
                    self.asm.str(from, PLACE, number);
                }
                self.asm.land(back);
            }
            Instr::GetFieldObject(d, a, k) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.list(a);
                let object = self.field(k);
                self.release(OBJECTS, d * OBJECT_SIZE, rare);
                self.share((PLACE, object), (OBJECTS, d * OBJECT_SIZE));
                self.asm.land(back);
            }
            Instr::TakeField(d, a, k) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(a, rare);
                let object = self.field(k);
                self.release(OBJECTS, d * OBJECT_SIZE, rare);
                self.copy_object((PLACE, object), (OBJECTS, d * OBJECT_SIZE));
                self.asm.clear(PLACE, object);
                self.asm.land(back);
            }
            Instr::SetFieldObject(d, k, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                let object = self.field(k);
                self.release(PLACE, object, rare);
                self.share((OBJECTS, b * OBJECT_SIZE), (PLACE, object));
                self.asm.land(back);
            }

            _ => self.apply(pc),
        }
    }

    fn floats(&mut self, d: Reg, a: Reg, b: Reg, op: fn(&mut Asm, R, R, R)) {
        let (a, b, to) = (self.float(a, FLOAT_A), self.float(b, FLOAT_B), self.float_for(d));
        op(&mut self.asm, to, a, b);
        self.put_float(d, to);
    }

    fn set(&mut self, d: Reg, condition: If) {
        let to = self.int_for(d);
        self.asm.set_if(to, condition);
        self.put_int(d, to);
    }

    fn compare(&mut self, d: Reg, a: Reg, b: Reg, condition: If) {
        let (a, b) = (self.int(a, A), self.int(b, B));
        self.asm.cmp(a, b);
        self.set(d, condition);
    }

    /// Which one is less. It stops the program if there is a NaN.
    fn compare_floats(&mut self, a: Reg, b: Reg, pc: usize) {
        let (a, b) = (self.float(a, FLOAT_A), self.float(b, FLOAT_B));
        self.asm.fcmp(a, b);
        self.fail_if(If::Nan, Failed::Nan, pc);
    }

    fn jump_if(&mut self, a: Reg, b: Reg, condition: If, to: Label) {
        let (a, b) = (self.int(a, A), self.int(b, B));
        self.asm.cmp(a, b);
        self.asm.b_if(condition, to);
    }

    fn jump_if_const(&mut self, a: Reg, k: i32, condition: If, to: Label) {
        let a = self.int(a, A);
        self.asm.cmp_const(a, k);
        self.asm.b_if(condition, to);
    }

    fn call_routine(&mut self, function: u32, first: Reg, objects: Reg, pc: usize) {
        self.asm.subs_one(CALLS_LEFT, CALLS_LEFT);
        self.fail_if(If::Below, Failed::TooManyCalls, pc);
        let callee = &self.program.routines[function as usize];
        // Last the ones in registers, which the others would write over.
        for (reg, _) in params(callee).skip(ARGS.len()) {
            let from = self.int(first + reg, A);
            self.asm.str(from, SP, 8 * (reg - IN_REGISTERS));
        }
        for (reg, kind) in params(callee).take(ARGS.len()) {
            if kind == Kind::Float {
                let from = self.float(first + reg, reg as R);
                self.asm.fmov(reg as R, from);
            } else {
                let to = ARGS[reg as usize];
                let from = self.int(first + reg, to);
                self.asm.mov(to, from);
            }
        }
        let bytes = objects * OBJECT_SIZE;
        if bytes > 0 {
            self.asm.add_bytes(OBJECTS, OBJECTS, bytes);
        }
        self.asm.bl(self.routines[function as usize]);
        if bytes > 0 {
            self.asm.sub_bytes(OBJECTS, OBJECTS, bytes);
        }
        self.asm.adds_const(CALLS_LEFT, CALLS_LEFT, 1);
        match result(callee) {
            Some(Kind::Float) => self.put_float(first, 0),
            Some(_) => self.put_int(first, RESULT),
            None => {}
        }
    }

    // --- Lists ---

    /// Leave in `B` the address of the list in an object register.
    fn list(&mut self, object: Reg) {
        self.asm.ldr(B, OBJECTS, object * OBJECT_SIZE + 8);
    }

    /// The same, only if nothing else holds the list.
    fn own_list(&mut self, object: Reg, shared: Label) {
        self.list(object);
        self.asm.ldr(C, B, self.layout.owners);
        self.asm.cmp_const(C, 1);
        self.asm.b_if(If::NotEqual, shared);
    }

    /// The position that an integer says, if the list in `B` has it.
    fn position_in_list(&mut self, reg: Reg, rare: Label) -> R {
        let i = self.int(reg, A);
        self.asm.ldr(C, B, self.layout.len);
        self.asm.cmp(i, C);
        self.asm.b_if(If::AtLeast, rare);
        i
    }

    /// One more item in the list in `B`, if it fits. Its position is in `A`.
    fn push(&mut self, full: Label) {
        self.asm.ldr(A, B, self.layout.len);
        self.asm.ldr(C, B, self.layout.capacity);
        self.asm.cmp(A, C);
        self.asm.b_if(If::Equal, full);
        self.asm.add_bytes(C, A, 1);
        self.asm.str(C, B, self.layout.len);
    }

    /// Leave in `PLACE` the address of the object at a position.
    fn object_in_list(&mut self, reg: Reg, rare: Label) {
        let i = self.position_in_list(reg, rare);
        self.item_address(i);
    }

    fn item_address(&mut self, i: R) {
        self.asm.ldr(PLACE, B, self.layout.items);
        self.asm.add_items(PLACE, i, OBJECT_SIZE);
    }

    /// Leave in `PLACE` the address of the fields of the struct in `B`, and
    /// give how far from it this one is.
    fn field(&mut self, k: u32) -> u32 {
        self.asm.ldr(PLACE, B, self.layout.items);
        k * OBJECT_SIZE
    }

    // --- Objects, by their address and an offset ---

    /// One owner less for what is there. If it was the last one, Rust frees
    /// it. This goes before any change, because then Rust starts again.
    fn release(&mut self, base: R, offset: u32, last: Label) {
        let alone = self.asm.label();
        self.asm.ldr(A, base, offset);
        self.skip_alone(alone);
        self.asm.ldr(B, base, offset + 8);
        self.asm.ldr(C, B, self.layout.owners);
        self.asm.subs_one(C, C);
        self.asm.b_if(If::Equal, last);
        self.asm.str(C, B, self.layout.owners);
        self.asm.land(alone);
    }

    /// Go there if the object whose kind is in `A` has no pointer: it is empty or
    /// a number.
    fn skip_alone(&mut self, to: Label) {
        self.asm.cmp_const(A, Object::NUMBER as i32);
        self.asm.b_if(If::LessEqual, to);
    }

    /// Copy an object, which gets one more owner.
    fn share(&mut self, from: (R, u32), to: (R, u32)) {
        let alone = self.asm.label();
        self.asm.ldr(A, from.0, from.1);
        self.skip_alone(alone);
        self.asm.ldr(B, from.0, from.1 + 8);
        self.asm.ldr(C, B, self.layout.owners);
        self.asm.add_bytes(C, C, 1);
        self.asm.str(C, B, self.layout.owners);
        self.asm.land(alone);
        self.copy_object(from, to);
    }

    fn copy_object(&mut self, from: (R, u32), to: (R, u32)) {
        for word in (0..OBJECT_SIZE).step_by(8) {
            self.asm.ldr(A, from.0, from.1 + word);
            self.asm.str(A, to.0, to.1 + word);
        }
    }

    /// Write a number at position `i` of the items in `B`.
    fn store_item(&mut self, reg: Reg, i: R) {
        if let Home::Float(d) = self.plan.homes[reg as usize] {
            self.asm.str_float_item(d, B, i);
        } else {
            let from = self.int(reg, C);
            self.asm.str_item(from, B, i);
        }
    }
}

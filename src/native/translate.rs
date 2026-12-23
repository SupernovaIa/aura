//! From bytecode to the machine code of Apple Silicon (D27).
//!
//! One pass, one instruction at a time. Jumps, calls and numbers have their own
//! code here, and so do the parts of lists that matter for speed. The rest
//! calls `Runtime::apply`, which finds the number registers in their slots.
//!
//! What each machine register is for:
//!
//! | | |
//! |---|---|
//! | `x0`–`x7`, `d0`–`d7` | arguments and results |
//! | `x1`, `x8`, `x16`, `x17`, `d16`, `d17` | for one instruction |
//! | `x15` | addresses that don't fit in an instruction |
//! | `x9`–`x14`, `d18`–`d31` | homes that a call destroys |
//! | `x19`–`x25`, `d8`–`d15` | homes that survive a call |
//! | `x26` | how many more nested calls there can be |
//! | `x27` | the first object register of this call |
//! | `x28` | the `Context` |
//!
//! Each call has this in the stack, from the lowest address: the arguments
//! that don't fit in registers for the calls it makes, a slot for each number
//! register, two more for a result, the registers it has to restore, and the
//! return address.

use std::mem::offset_of;

use super::asm::{Asm, If, Label, R, SP, ZERO};
use super::plan::{Calls, Home, Machine, Plan, numbers, params, plan, result};
use super::{Context, Failed, Layout};
use crate::bytecode::{Instr, Kind, Program, Reg, Routine};
use crate::interpreter::MAX_CALL_DEPTH;
use crate::object::Object;

const MACHINE: Machine = Machine {
    kept_ints: &[19, 20, 21, 22, 23, 24, 25],
    free_ints: &[9, 10, 11, 12, 13, 14],
    kept_floats: &[8, 9, 10, 11, 12, 13, 14, 15],
    free_floats: &[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
};

/// With almost none, so the tests find the mistakes of using slots.
#[cfg(test)]
const SMALL_MACHINE: Machine = Machine {
    kept_ints: &[19],
    free_ints: &[9],
    kept_floats: &[8],
    free_floats: &[18],
};

const CALLS_LEFT: R = 26;
const OBJECTS: R = 27;
const CONTEXT: R = 28;
/// Arguments that go in registers.
const IN_REGISTERS: Reg = 8;
const OBJECT_SIZE: u32 = size_of::<Object>() as u32;

pub struct Code {
    pub words: Vec<u32>,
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
    enter(&mut asm, routines[routines.len() - 1], exit);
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
        words: asm.finish()?,
        stack: largest as usize * (MAX_CALL_DEPTH + 1),
    })
}

/// From Rust: `enter(context, stack)`. It returns when the program ends.
fn enter(asm: &mut Asm, main: Label, exit: Label) {
    const SAVED: i32 = 160;
    asm.push(29, 30, SAVED);
    for (i, reg) in (19..29).step_by(2).enumerate() {
        asm.stp(reg, reg + 1, SP, 16 + 16 * i as i32);
    }
    for (i, reg) in (8..16).step_by(2).enumerate() {
        asm.stp_float(reg, reg + 1, SP, 96 + 16 * i as i32);
    }
    asm.add_number(29, SP, 0);
    asm.str(29, 0, offset_of!(Context, rust_stack) as u32);
    asm.add_number(SP, 1, 0);
    asm.mov(CONTEXT, 0);
    asm.ldr(OBJECTS, CONTEXT, offset_of!(Context, objects) as u32);
    asm.number(CALLS_LEFT, MAX_CALL_DEPTH as i64);
    asm.bl(main);

    // Also from the middle of any call: the ones in progress are forgotten.
    asm.land(exit);
    asm.ldr(16, CONTEXT, offset_of!(Context, rust_stack) as u32);
    asm.add_number(SP, 16, 0);
    for (i, reg) in (19..29).step_by(2).enumerate() {
        asm.ldp(reg, reg + 1, SP, 16 + 16 * i as i32);
    }
    for (i, reg) in (8..16).step_by(2).enumerate() {
        asm.ldp_float(reg, reg + 1, SP, 96 + 16 * i as i32);
    }
    asm.pop(29, 30, SAVED);
    asm.ret();
}

fn calls(instr: Instr) -> Calls {
    use Instr::*;
    match instr {
        Int(..) | Float(..) | Move(..) | ToFloat(..) | Add(..) | Sub(..) | Mul(..)
        | FloorDiv(..) | Negate(..) | AddConst(..) | MulConst(..) | FloorDivConst(..)
        | AddFloat(..) | SubFloat(..) | MulFloat(..) | DivFloat(..) | FloorDivFloat(..)
        | NegateFloat(..) | Equal(..) | NotEqual(..) | Less(..) | LessEqual(..)
        | EqualFloat(..) | LessFloat(..) | LessEqualFloat(..) | Not(..) | Return(..)
        | ReturnObject(..) | ReturnNil => Calls::Never,
        Len(..) | GetNumber(..) | SetNumber(..) | PushNumber(..) | MoveObject(..) | Drop(..)
        | GetObject(..) | TakeObject(..) | SetObject(..) | PushObject(..) => Calls::Rarely,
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
            _ => 16,
        }
    }

    fn float_for(&self, reg: Reg) -> R {
        match self.plan.homes[reg as usize] {
            Home::Float(d) => d,
            _ => 16,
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
        let pairs = kept_ints.len().div_ceil(2) + kept_floats.len().div_ceil(2);
        let saved = 16 + 16 * pairs as i32;
        let rest = (self.slot(self.routine.numbers) + 16).next_multiple_of(16);
        if rest >= 1 << 24 || self.routine.objects >= (1 << 24) / OBJECT_SIZE {
            return None;
        }

        self.asm.land(self.routines[self.index]);
        self.asm.push(29, 30, saved);
        self.asm.add_number(29, SP, 0);
        self.kept(&kept_ints, &kept_floats, true);
        self.asm.sub_number(SP, SP, rest & 4095);
        if rest > 4095 {
            self.asm.sub_pages(SP, SP, rest >> 12);
        }

        for (reg, kind) in params(self.routine) {
            if !self.plan.alive_at_start.contains(&reg) {
                continue;
            }
            match (kind, reg < IN_REGISTERS) {
                (Kind::Float, true) => self.put_float(reg, reg as R),
                (_, true) => self.put_int(reg, reg as R),
                (_, false) => {
                    let offset = saved as u32 + 8 * (reg - IN_REGISTERS);
                    self.asm.ldr(16, 29, offset);
                    self.put_int(reg, 16);
                }
            }
        }
        let objects = self.routine.objects;
        if objects > 0 {
            self.asm.ldr(16, CONTEXT, offset_of!(Context, objects_end) as u32);
            self.object_address(17, objects);
            self.asm.cmp(17, 16);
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
                    self.asm.str(ZERO, OBJECTS, object * OBJECT_SIZE);
                }
            }
            self.asm.land(back);
        }
        self.asm.add_number(SP, 29, 0);
        self.kept(&kept_ints, &kept_floats, false);
        self.asm.pop(29, 30, saved);
        self.asm.ret();

        for detour in std::mem::take(&mut self.detours) {
            self.rare(detour);
        }
        self.asm.land(self.failed);
        self.asm.b(self.exit);
        Some(saved as u32 + rest)
    }

    /// Save or restore the kept registers.
    fn kept(&mut self, ints: &[R], floats: &[R], save: bool) {
        let mut offset = 16;
        for pair in ints.chunks(2) {
            let (a, b) = (pair[0], *pair.last().unwrap_or(&pair[0]));
            match save {
                true => self.asm.stp(a, b, 29, offset),
                // Loading the same register twice isn't allowed.
                false if a == b => self.asm.ldr(a, 29, offset as u32),
                false => self.asm.ldp(a, b, 29, offset),
            }
            offset += 16;
        }
        for pair in floats.chunks(2) {
            let (a, b) = (pair[0], *pair.last().unwrap_or(&pair[0]));
            match save {
                true => self.asm.stp_float(a, b, 29, offset),
                false if a == b => self.asm.ldr_float(a, 29, offset as u32),
                false => self.asm.ldp_float(a, b, 29, offset),
            }
            offset += 16;
        }
    }

    fn object_address(&mut self, d: R, object: Reg) {
        let bytes = object * OBJECT_SIZE;
        self.asm.add_number(d, OBJECTS, bytes & 4095);
        if bytes > 4095 {
            self.asm.add_pages(d, d, bytes >> 12);
        }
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
                self.asm.number(1, failed as i64);
                self.position(2, detour.pc);
                self.call(offset_of!(Context, fail));
                self.asm.b(self.failed);
                return;
            }
            Rare::Grow => {
                let alive = self.plan.alive_at_start.clone();
                alive.iter().for_each(|reg| self.save(*reg));
                self.asm.mov(1, OBJECTS);
                self.asm.number(2, i64::from(self.routine.objects));
                self.call(offset_of!(Context, grow));
                self.asm.mov(OBJECTS, 0);
                self.load_free(&alive);
            }
            Rare::Clear(from) => {
                let saved = self.slot(self.routine.numbers);
                self.asm.str(0, SP, saved);
                self.asm.str_float(0, SP, saved + 8);
                self.object_address(1, from);
                self.asm.number(2, i64::from(self.routine.objects - from));
                self.call(offset_of!(Context, clear));
                self.asm.ldr(0, SP, saved);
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
        self.asm.mov(0, CONTEXT);
        self.asm.ldr(16, CONTEXT, function as u32);
        self.asm.blr(16);
    }

    /// The position of an instruction, in two arguments.
    fn position(&mut self, first: R, pc: usize) {
        self.asm.number(first, self.index as i64);
        self.asm.number(first + 1, pc as i64);
    }

    /// Let `Runtime::apply` do an instruction.
    fn apply(&mut self, pc: usize) {
        let (write, reads) = numbers(self.program, self.routine.code[pc]);
        reads.iter().for_each(|(reg, _)| self.save(*reg));
        self.asm.mov(1, OBJECTS);
        let slots = self.slots;
        self.asm.add_number(2, SP, slots & 4095);
        if slots > 4095 {
            self.asm.add_pages(2, 2, slots >> 12);
        }
        self.position(3, pc);
        self.call(offset_of!(Context, apply));
        self.asm.cbnz(0, self.failed);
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
                    self.asm.number(16, k.to_bits() as i64);
                    self.asm.float_from_bits(to, 16);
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
                        let from = self.int(a, 16);
                        self.put_int(d, from);
                    }
                },
            },
            Instr::ToFloat(d, a) => {
                let (a, to) = (self.int(a, 16), self.float_for(d));
                self.asm.float_from_int(to, a);
                self.put_float(d, to);
            }

            Instr::Add(d, a, b) => {
                let (a, b, to) = (self.int(a, 16), self.int(b, 17), self.int_for(d));
                self.asm.adds(to, a, b);
                self.fail_if(If::Overflow, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::Sub(d, a, b) => {
                let (a, b, to) = (self.int(a, 16), self.int(b, 17), self.int_for(d));
                self.asm.subs(to, a, b);
                self.fail_if(If::Overflow, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::Mul(d, a, b) => {
                let (a, b) = (self.int(a, 16), self.int(b, 17));
                self.product(d, a, b, pc);
            }
            Instr::MulConst(d, a, k) => {
                let a = self.int(a, 16);
                self.asm.number(17, i64::from(k));
                self.product(d, a, 17, pc);
            }
            Instr::Negate(d, a) => {
                let (a, to) = (self.int(a, 16), self.int_for(d));
                self.asm.subs(to, ZERO, a);
                self.fail_if(If::Overflow, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::AddConst(d, a, k) => {
                let (a, to) = (self.int(a, 16), self.int_for(d));
                match k {
                    0..4096 => self.asm.adds_number(to, a, k as u32),
                    -4095..0 => self.asm.subs_number(to, a, k.unsigned_abs()),
                    _ => {
                        self.asm.number(17, i64::from(k));
                        self.asm.adds(to, a, 17);
                    }
                }
                self.fail_if(If::Overflow, Failed::Overflow, pc);
                self.put_int(d, to);
            }
            Instr::FloorDiv(d, a, b) => {
                let (a, b) = (self.int(a, 16), self.int(b, 17));
                let (zero, back) = self.detour(Rare::Fail(Failed::DivisionByZero), pc);
                self.asm.cbz(b, zero);
                self.asm.land(back);
                // Only the smallest number divided by -1 overflows.
                self.asm.adds_number(ZERO, b, 1);
                self.asm.if_equal_cmp_one(a);
                self.fail_if(If::Overflow, Failed::Overflow, pc);
                // The machine rounds towards zero. If something is left with
                // the other sign, the result is one less (D9).
                let exact = self.asm.label();
                self.asm.sdiv(8, a, b);
                self.asm.msub(15, 8, b, a);
                self.asm.cbz(15, exact);
                self.asm.eor(15, 15, b);
                self.asm.add_sign(8, 8, 15);
                self.asm.land(exact);
                self.put_int(d, 8);
            }
            Instr::FloorDivConst(d, a, k) => {
                let (a, to) = (self.int(a, 16), self.int_for(d));
                if k.count_ones() == 1 {
                    self.asm.asr(to, a, k.trailing_zeros());
                } else {
                    self.asm.number(17, i64::from(k));
                    self.asm.sdiv(8, a, 17);
                    self.asm.msub(15, 8, 17, a);
                    self.asm.add_sign(to, 8, 15);
                }
                self.put_int(d, to);
            }

            Instr::AddFloat(d, a, b) => self.floats(d, a, b, Asm::fadd),
            Instr::SubFloat(d, a, b) => self.floats(d, a, b, Asm::fsub),
            Instr::MulFloat(d, a, b) => self.floats(d, a, b, Asm::fmul),
            Instr::DivFloat(d, a, b) | Instr::FloorDivFloat(d, a, b) => {
                let divisor = self.float(b, 17);
                self.asm.fcmp_zero(divisor);
                self.fail_if(If::Equal, Failed::DivisionByZero, pc);
                let (a, to) = (self.float(a, 16), self.float_for(d));
                self.asm.fdiv(to, a, divisor);
                if let Instr::FloorDivFloat(..) = instr {
                    self.asm.frintm(to, to);
                }
                self.put_float(d, to);
            }
            Instr::NegateFloat(d, a) => {
                let (a, to) = (self.float(a, 16), self.float_for(d));
                self.asm.fneg(to, a);
                self.put_float(d, to);
            }

            Instr::Equal(d, a, b) => self.compare(d, a, b, If::Equal),
            Instr::NotEqual(d, a, b) => self.compare(d, a, b, If::NotEqual),
            Instr::Less(d, a, b) => self.compare(d, a, b, If::Less),
            Instr::LessEqual(d, a, b) => self.compare(d, a, b, If::LessEqual),
            Instr::EqualFloat(d, a, b) => {
                self.compare_floats(a, b);
                self.set(d, If::Equal);
            }
            Instr::LessFloat(d, a, b) => {
                self.compare_floats(a, b);
                self.fail_if(If::Overflow, Failed::Nan, pc);
                self.set(d, If::LessFloat);
            }
            Instr::LessEqualFloat(d, a, b) => {
                self.compare_floats(a, b);
                self.fail_if(If::Overflow, Failed::Nan, pc);
                self.set(d, If::LessEqualFloat);
            }
            Instr::Not(d, a) => {
                let (a, to) = (self.int(a, 16), self.int_for(d));
                self.asm.not(to, a);
                self.put_int(d, to);
            }

            Instr::Jump(to) => {
                if to as usize != pc + 1 {
                    self.asm.b(label(to));
                }
            }
            Instr::JumpIf(a, to) => {
                let a = self.int(a, 16);
                self.asm.cbnz(a, label(to));
            }
            Instr::JumpIfNot(a, to) => {
                let a = self.int(a, 16);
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
                        let a = self.int(a, 0);
                        self.asm.mov(0, a);
                    }
                }
                self.asm.b(leave);
            }
            Instr::ReturnObject(a) => {
                // The caller takes it from the first one.
                if a != 0 {
                    for word in (0..OBJECT_SIZE).step_by(8) {
                        self.asm.ldr(16, OBJECTS, word);
                        self.asm.ldr(17, OBJECTS, a * OBJECT_SIZE + word);
                        self.asm.str(17, OBJECTS, word);
                        self.asm.str(16, OBJECTS, a * OBJECT_SIZE + word);
                    }
                }
                self.asm.b(leave);
            }
            Instr::ReturnNil => self.asm.b(leave),

            Instr::Len(d, a) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.asm.ldr(16, OBJECTS, a * OBJECT_SIZE);
                self.asm.subs_number(ZERO, 16, self.layout.map);
                self.asm.b_if(If::Equal, rare);
                self.list(a);
                let to = self.int_for(d);
                self.asm.ldr(to, 17, self.layout.len);
                self.put_int(d, to);
                self.asm.land(back);
            }
            Instr::GetNumber(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.list(a);
                let i = self.position_in_list(b, rare);
                self.asm.ldr(17, 17, self.layout.items);
                if let Home::Float(to) = self.plan.homes[d as usize] {
                    self.asm.ldr_float_item(to, 17, i);
                } else {
                    let to = self.int_for(d);
                    self.asm.ldr_item(to, 17, i);
                    self.put_int(d, to);
                }
                self.asm.land(back);
            }
            Instr::SetNumber(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                let i = self.position_in_list(a, rare);
                self.asm.ldr(17, 17, self.layout.items);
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
                self.asm.str(ZERO, OBJECTS, a * OBJECT_SIZE);
                self.asm.land(back);
            }
            Instr::GetObject(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.list(a);
                self.object_in_list(b, rare);
                self.release(OBJECTS, d * OBJECT_SIZE, rare);
                self.share((1, 0), (OBJECTS, d * OBJECT_SIZE));
                self.asm.land(back);
            }
            Instr::TakeObject(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(a, rare);
                self.object_in_list(b, rare);
                self.release(OBJECTS, d * OBJECT_SIZE, rare);
                self.copy_object((1, 0), (OBJECTS, d * OBJECT_SIZE));
                self.asm.str(ZERO, 1, 0);
                self.asm.land(back);
            }
            Instr::SetObject(d, a, b) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                self.object_in_list(a, rare);
                self.release(1, 0, rare);
                self.share((OBJECTS, b * OBJECT_SIZE), (1, 0));
                self.asm.land(back);
            }
            Instr::PushObject(d, a) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                self.push(rare);
                self.item_address(16);
                self.share((OBJECTS, a * OBJECT_SIZE), (1, 0));
                self.asm.land(back);
            }
            Instr::PushNumber(d, a) => {
                let (rare, back) = self.detour(Rare::Apply, pc);
                self.own_list(d, rare);
                self.push(rare);
                self.asm.ldr(17, 17, self.layout.items);
                self.store_item(a, 16);
                self.asm.land(back);
            }

            _ => self.apply(pc),
        }
    }

    fn product(&mut self, d: Reg, a: R, b: R, pc: usize) {
        self.asm.mul(8, a, b);
        // It fits if the high half only repeats the sign of the low one.
        self.asm.smulh(17, a, b);
        self.asm.cmp_sign(17, 8);
        self.fail_if(If::NotEqual, Failed::Overflow, pc);
        self.put_int(d, 8);
    }

    fn floats(&mut self, d: Reg, a: Reg, b: Reg, op: fn(&mut Asm, R, R, R)) {
        let (a, b, to) = (self.float(a, 16), self.float(b, 17), self.float_for(d));
        op(&mut self.asm, to, a, b);
        self.put_float(d, to);
    }

    fn set(&mut self, d: Reg, condition: If) {
        let to = self.int_for(d);
        self.asm.set_if(to, condition);
        self.put_int(d, to);
    }

    fn compare(&mut self, d: Reg, a: Reg, b: Reg, condition: If) {
        let (a, b) = (self.int(a, 16), self.int(b, 17));
        self.asm.cmp(a, b);
        self.set(d, condition);
    }

    fn compare_floats(&mut self, a: Reg, b: Reg) {
        let (a, b) = (self.float(a, 16), self.float(b, 17));
        self.asm.fcmp(a, b);
    }

    fn jump_if(&mut self, a: Reg, b: Reg, condition: If, to: Label) {
        let (a, b) = (self.int(a, 16), self.int(b, 17));
        self.asm.cmp(a, b);
        self.asm.b_if(condition, to);
    }

    fn jump_if_const(&mut self, a: Reg, k: i32, condition: If, to: Label) {
        let a = self.int(a, 16);
        match k {
            0..4096 => self.asm.subs_number(ZERO, a, k as u32),
            -4095..0 => self.asm.adds_number(ZERO, a, k.unsigned_abs()),
            _ => {
                self.asm.number(17, i64::from(k));
                self.asm.cmp(a, 17);
            }
        }
        self.asm.b_if(condition, to);
    }

    fn call_routine(&mut self, function: u32, first: Reg, objects: Reg, pc: usize) {
        self.asm.subs_number(CALLS_LEFT, CALLS_LEFT, 1);
        self.fail_if(If::Below, Failed::TooManyCalls, pc);
        let callee = &self.program.routines[function as usize];
        for (reg, kind) in params(callee) {
            let from = first + reg;
            match (kind, reg < IN_REGISTERS) {
                (Kind::Float, true) => {
                    let from = self.float(from, reg as R);
                    self.asm.fmov(reg as R, from);
                }
                (_, true) => {
                    let from = self.int(from, reg as R);
                    self.asm.mov(reg as R, from);
                }
                (_, false) => {
                    let from = self.int(from, 16);
                    self.asm.str(from, SP, 8 * (reg - IN_REGISTERS));
                }
            }
        }
        let bytes = objects * OBJECT_SIZE;
        if bytes > 0 {
            self.object_address(OBJECTS, objects);
        }
        self.asm.bl(self.routines[function as usize]);
        if bytes & 4095 > 0 {
            self.asm.sub_number(OBJECTS, OBJECTS, bytes & 4095);
        }
        if bytes > 4095 {
            self.asm.sub_pages(OBJECTS, OBJECTS, bytes >> 12);
        }
        self.asm.add_number(CALLS_LEFT, CALLS_LEFT, 1);
        match result(callee) {
            Some(Kind::Float) => self.put_float(first, 0),
            Some(_) => self.put_int(first, 0),
            None => {}
        }
    }

    // --- Lists ---

    /// Leave in `x17` the address of the list in an object register.
    fn list(&mut self, object: Reg) {
        self.asm.ldr(17, OBJECTS, object * OBJECT_SIZE + 8);
    }

    /// The same, only if nothing else holds the list.
    fn own_list(&mut self, object: Reg, shared: Label) {
        self.list(object);
        self.asm.ldr(8, 17, self.layout.owners);
        self.asm.subs_number(ZERO, 8, 1);
        self.asm.b_if(If::NotEqual, shared);
    }

    /// The position that an integer says, if the list in `x17` has it.
    fn position_in_list(&mut self, reg: Reg, rare: Label) -> R {
        let i = self.int(reg, 16);
        self.asm.ldr(8, 17, self.layout.len);
        self.asm.cmp(i, 8);
        self.asm.b_if(If::AtLeast, rare);
        i
    }

    /// One more item in the list in `x17`, if it fits. Its position is in `x16`.
    fn push(&mut self, full: Label) {
        self.asm.ldr(16, 17, self.layout.len);
        self.asm.ldr(8, 17, self.layout.capacity);
        self.asm.cmp(16, 8);
        self.asm.b_if(If::Equal, full);
        self.asm.add_number(8, 16, 1);
        self.asm.str(8, 17, self.layout.len);
    }

    /// Leave in `x1` the address of the object at a position.
    fn object_in_list(&mut self, reg: Reg, rare: Label) {
        let i = self.position_in_list(reg, rare);
        self.item_address(i);
    }

    fn item_address(&mut self, i: R) {
        self.asm.ldr(1, 17, self.layout.items);
        self.asm.number(8, i64::from(OBJECT_SIZE));
        self.asm.madd(1, i, 8, 1);
    }

    // --- Objects, by their address and an offset ---

    /// One owner less for what is there. If it was the last one, Rust frees
    /// it. This goes before any change, because then Rust starts again.
    fn release(&mut self, base: R, offset: u32, last: Label) {
        let empty = self.asm.label();
        self.asm.ldr(16, base, offset);
        self.asm.cbz(16, empty);
        self.asm.ldr(17, base, offset + 8);
        self.asm.ldr(8, 17, self.layout.owners);
        self.asm.subs_number(8, 8, 1);
        self.asm.b_if(If::Equal, last);
        self.asm.str(8, 17, self.layout.owners);
        self.asm.land(empty);
    }

    /// Copy an object, which gets one more owner.
    fn share(&mut self, from: (R, u32), to: (R, u32)) {
        let empty = self.asm.label();
        self.asm.ldr(16, from.0, from.1);
        self.asm.cbz(16, empty);
        self.asm.ldr(17, from.0, from.1 + 8);
        self.asm.ldr(8, 17, self.layout.owners);
        self.asm.add_number(8, 8, 1);
        self.asm.str(8, 17, self.layout.owners);
        self.asm.land(empty);
        self.copy_object(from, to);
    }

    fn copy_object(&mut self, from: (R, u32), to: (R, u32)) {
        for word in (0..OBJECT_SIZE).step_by(8) {
            self.asm.ldr(16, from.0, from.1 + word);
            self.asm.str(16, to.0, to.1 + word);
        }
    }

    /// Write a number at position `i` of the items in `x17`.
    fn store_item(&mut self, reg: Reg, i: R) {
        if let Home::Float(d) = self.plan.homes[reg as usize] {
            self.asm.str_float_item(d, 17, i);
        } else {
            let from = self.int(reg, 8);
            self.asm.str_item(from, 17, i);
        }
    }
}

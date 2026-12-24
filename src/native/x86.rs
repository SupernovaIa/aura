//! The machine instructions of x86-64 that Aura writes (D29).
//!
//! The operations have the names of `arm.rs`. Most of these instructions write over
//! their first operand, so an operation with a separate result starts with a
//! copy. Integer registers have the numbers of the manual: `rax`, `rcx`, `rdx`,
//! `rbx`, `rsp`, `rbp`, `rsi`, `rdi`, and then `r8` to `r15`.
//!
//! What each register is for:
//!
//! | | |
//! |---|---|
//! | `rax` | results, and for one instruction |
//! | `rcx`, `rdx`, `rsi` | for one instruction |
//! | `rax`, `rcx`, `rdx`, `rsi`, `xmm0`–`xmm3` | arguments between functions of Aura |
//! | `xmm1`–`xmm3` | for one instruction |
//! | `rdi`, `r8`–`r11`, `xmm4`–`xmm15` | homes that a call destroys |
//! | `rbx`, `rbp`, `r12` | homes that survive a call |
//! | `r13` | how many more nested calls there can be |
//! | `r14` | the first object register of this call |
//! | `r15` | the `Context` |

use std::mem::offset_of;

use super::Context;
use super::asm::{If, Label, Labels, R};
use super::plan::Machine;
use crate::interpreter::MAX_CALL_DEPTH;

const RAX: R = 0;
const RCX: R = 1;
const RDX: R = 2;
const RBX: R = 3;
const RSP: R = 4;
const RBP: R = 5;
const RSI: R = 6;
const RDI: R = 7;

pub const SP: R = RSP;

/// For one instruction of the bytecode. `rax` too, but only inside an
/// operation, unless it has a `PLACE`.
pub const A: R = RCX;
pub const B: R = RSI;
pub const C: R = RDX;
/// The address of an object inside a list.
pub const PLACE: R = RAX;
pub const FLOAT_A: R = 1;
pub const FLOAT_B: R = 2;
/// Only inside an operation.
const FLOAT_C: R = 3;

pub const CALLS_LEFT: R = 13;
pub const OBJECTS: R = 14;
pub const CONTEXT: R = 15;

/// Where a function gives its result, in Aura and in Rust.
pub const RESULT: R = RAX;
/// Arguments of the functions of Aura that go in registers.
pub const ARGS: &[R] = &[RAX, RCX, RDX, RSI];
/// Arguments of the functions of Rust.
pub const RUST_ARGS: [R; 5] = [RDI, RSI, RDX, RCX, 8];

pub const MACHINE: Machine = Machine {
    kept_ints: &[RBX, RBP, 12],
    free_ints: &[RDI, 8, 9, 10, 11],
    kept_floats: &[],
    free_floats: &[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
};

/// With almost none, so the tests find the mistakes of using slots.
#[cfg(test)]
pub const SMALL_MACHINE: Machine = Machine {
    kept_ints: &[RBX],
    free_ints: &[8],
    kept_floats: &[],
    free_floats: &[4],
};

/// What Rust expects to find as it left it.
const OF_RUST: [R; 6] = [RBX, RBP, 12, 13, 14, 15];

/// How the machine says each condition. After comparing floats, "less" is what
/// it calls "below".
fn code(condition: If) -> u8 {
    match condition {
        If::Overflow => 0,
        If::Below | If::LessFloat => 2,
        If::AtLeast => 3,
        If::Equal => 4,
        If::NotEqual => 5,
        If::LessEqualFloat => 6,
        If::Above => 7,
        If::Nan => 10,
        If::Less => 12,
        If::GreaterEqual => 13,
        If::LessEqual => 14,
        If::Greater => 15,
    }
}

/// The instructions with a number inside, by the digit that tells them apart.
const ADD: R = 0;
const SUB: R = 5;
const AND: R = 4;
const XOR: R = 6;
const CMP: R = 7;

/// What goes before an instruction: a prefix, if any, and whether its integers
/// have 64 bits.
type Form = (Option<u8>, bool);
const INT: Form = (None, true);
const HALF: Form = (None, false);
/// One float.
const FLOAT: Form = (Some(0xF2), false);
const BITS: Form = (Some(0x66), true);
/// Every jump takes 32 bits, so there is one sort.
struct Jump;

#[derive(Default)]
pub struct Asm {
    code: Vec<u8>,
    labels: Labels<Jump>,
}

impl Asm {
    /// Rounding down is newer than the rest: from 2008.
    pub fn can_run() -> bool {
        #[cfg(target_arch = "x86_64")]
        return std::is_x86_feature_detected!("sse4.1");
        #[cfg(not(target_arch = "x86_64"))]
        false
    }

    // --- How an instruction is written ---

    fn put(&mut self, bytes: &[u8]) {
        self.code.extend_from_slice(bytes);
    }

    fn put_i32(&mut self, k: i32) {
        self.put(&k.to_le_bytes());
    }

    /// Everything before the operands. The registers above 7 have a bit here.
    fn start(&mut self, (prefix, wide): Form, op: &[u8], reg: R, index: R, base: R) {
        self.code.extend(prefix);
        let rex = 0x40 | u8::from(wide) << 3 | (reg >> 3) << 2 | (index >> 3) << 1 | base >> 3;
        if rex != 0x40 {
            self.code.push(rex);
        }
        self.put(op);
    }

    /// An instruction with two registers.
    fn regs(&mut self, form: Form, op: &[u8], reg: R, other: R) {
        self.start(form, op, reg, 0, other);
        self.code.push(0xC0 | (reg & 7) << 3 | other & 7);
    }

    /// A register, and the memory at `base + offset`.
    fn memory(&mut self, form: Form, op: &[u8], reg: R, base: R, offset: u32) {
        self.start(form, op, reg, 0, base);
        self.address(reg, base & 7, base, offset as i32);
    }

    /// A register, and the memory at `base + index * 2^scale`.
    fn item(&mut self, form: Form, op: &[u8], reg: R, base: R, index: R, scale: u8) {
        assert_ne!(index, RSP, "it can't be an index");
        self.start(form, op, reg, index, base);
        // 4 says that there is one more byte, with an index.
        let sort = if base & 7 == RBP { 0x40 } else { 0 };
        self.put(&[sort | (reg & 7) << 3 | 4, scale << 6 | (index & 7) << 3 | base & 7]);
        if sort != 0 {
            self.code.push(0);
        }
    }

    fn address(&mut self, reg: R, low: R, base: R, offset: i32) {
        // `rbp` and `r13` can't go without an offset.
        let sort = match offset {
            0 if low != RBP => 0,
            -128..128 => 0x40,
            _ => 0x80,
        };
        self.code.push(sort | (reg & 7) << 3 | low);
        // Nor `rsp` and `r12` without this byte, which says "no index".
        if low == RSP {
            self.code.push(0x20 | base & 7);
        }
        match sort {
            0 => {}
            0x40 => self.code.push(offset as u8),
            _ => self.put_i32(offset),
        }
    }

    /// `a = a op k`
    fn with_number(&mut self, op: R, a: R, k: i32) {
        match i8::try_from(k) {
            Ok(k) => {
                self.regs(INT, &[0x83], op, a);
                self.code.push(k as u8);
            }
            Err(_) => {
                self.regs(INT, &[0x81], op, a);
                self.put_i32(k);
            }
        }
    }

    // --- Labels ---

    pub fn label(&mut self) -> Label {
        self.labels.new_label()
    }

    pub fn land(&mut self, label: Label) {
        self.labels.land(label, self.code.len());
    }

    fn jump(&mut self, op: &[u8], to: Label) {
        self.put(op);
        self.labels.jumps.push((self.code.len(), to, Jump));
        self.put_i32(0);
    }

    /// Fill in the jumps. `None` if one doesn't reach its target.
    pub fn finish(mut self) -> Option<Vec<u8>> {
        for (at, label, Jump) in &self.labels.jumps {
            // It counts from the next instruction.
            let distance = self.labels.place(*label) as i64 - (*at as i64 + 4);
            let distance = i32::try_from(distance).ok()?;
            self.code[*at..at + 4].copy_from_slice(&distance.to_le_bytes());
        }
        Some(self.code)
    }

    pub fn b(&mut self, to: Label) {
        self.jump(&[0xE9], to);
    }

    pub fn bl(&mut self, to: Label) {
        self.jump(&[0xE8], to);
    }

    pub fn b_if(&mut self, condition: If, to: Label) {
        self.jump(&[0x0F, 0x80 | code(condition)], to);
    }

    pub fn cbz(&mut self, a: R, to: Label) {
        self.regs(INT, &[0x85], a, a);
        self.b_if(If::Equal, to);
    }

    pub fn cbnz(&mut self, a: R, to: Label) {
        self.regs(INT, &[0x85], a, a);
        self.b_if(If::NotEqual, to);
    }

    /// Stop with a crash: for what is never reached.
    pub fn brk(&mut self) {
        self.put(&[0x0F, 0x0B]);
    }

    // --- Integers ---

    pub fn mov(&mut self, d: R, a: R) {
        if d != a {
            self.regs(INT, &[0x89], a, d);
        }
    }

    /// Any number, in the shortest way that leaves the last comparison alone.
    pub fn number(&mut self, d: R, k: i64) {
        if let Ok(k) = u32::try_from(k) {
            self.start(HALF, &[0xB8 | d & 7], 0, 0, d);
            self.put(&k.to_le_bytes());
        } else if let Ok(k) = i32::try_from(k) {
            self.regs(INT, &[0xC7], 0, d);
            self.put_i32(k);
        } else {
            self.start(INT, &[0xB8 | d & 7], 0, 0, d);
            self.put(&k.to_le_bytes());
        }
    }

    /// `d = a + b`, noticing an overflow, as in the next ones.
    pub fn adds(&mut self, d: R, a: R, b: R) {
        let other = if d == b { a } else { b };
        if d != b {
            self.mov(d, a);
        }
        self.regs(INT, &[0x01], other, d);
    }

    pub fn subs(&mut self, d: R, a: R, b: R) {
        if d == b {
            self.mov(RAX, a);
            self.regs(INT, &[0x29], b, RAX);
            self.mov(d, RAX);
        } else {
            self.mov(d, a);
            self.regs(INT, &[0x29], b, d);
        }
    }

    pub fn negs(&mut self, d: R, a: R) {
        self.mov(d, a);
        self.regs(INT, &[0xF7], 3, d);
    }

    pub fn adds_const(&mut self, d: R, a: R, k: i32) {
        self.mov(d, a);
        self.with_number(ADD, d, k);
    }

    pub fn subs_one(&mut self, d: R, a: R) {
        self.mov(d, a);
        self.with_number(SUB, d, 1);
    }

    /// `d = a * b`. The condition says whether it didn't fit.
    pub fn product(&mut self, d: R, a: R, b: R) -> If {
        let other = if d == b { a } else { b };
        if d != b {
            self.mov(d, a);
        }
        self.regs(INT, &[0x0F, 0xAF], d, other);
        If::Overflow
    }

    pub fn product_const(&mut self, d: R, a: R, k: i32) -> If {
        match i8::try_from(k) {
            Ok(k) => {
                self.regs(INT, &[0x6B], d, a);
                self.code.push(k as u8);
            }
            Err(_) => {
                self.regs(INT, &[0x69], d, a);
                self.put_i32(k);
            }
        }
        If::Overflow
    }

    /// Jump if `a // b` overflows: only the smallest number divided by -1.
    pub fn b_if_too_big(&mut self, a: R, b: R, to: Label) {
        let fits = self.label();
        self.cmp_const(b, -1);
        self.b_if(If::NotEqual, fits);
        // Only the smallest one can't have one less.
        self.cmp_const(a, 1);
        self.b_if(If::Overflow, to);
        self.land(fits);
    }

    /// Leave in `rax` how many times `b` fits in `a`, rounding towards zero,
    /// and in `rdx` what is left. `b` can't be one of them.
    fn divide(&mut self, a: R, b: R) {
        self.mov(RAX, a);
        // The sign of `rax`, in all of `rdx`.
        self.put(&[0x48, 0x99]);
        self.regs(INT, &[0xF7], 7, b);
    }

    /// `d = a // b`, when it is known that it can be done.
    pub fn floor_div(&mut self, d: R, a: R, b: R) {
        // If something is left with the other sign, the result is one less (D9).
        let exact = self.label();
        self.divide(a, b);
        self.cbz(RDX, exact);
        self.regs(INT, &[0x31], b, RDX);
        self.asr(RDX, RDX, 63);
        self.adds(RAX, RAX, RDX);
        self.land(exact);
        self.mov(d, RAX);
    }

    /// The same, with `k > 0`.
    pub fn floor_div_const(&mut self, d: R, a: R, k: i32) {
        self.number(B, i64::from(k));
        self.divide(a, B);
        self.asr(RDX, RDX, 63);
        self.adds(RAX, RAX, RDX);
        self.mov(d, RAX);
    }

    /// `d = a % b`, with the sign of `b` (D30). It works with every number but 0.
    pub fn floor_mod(&mut self, d: R, a: R, b: R) {
        let (divide, done) = (self.label(), self.label());
        // Nothing is ever left, and the machine fails with the smallest number.
        self.number(RDX, 0);
        self.cmp_const(b, -1);
        self.b_if(If::NotEqual, divide);
        self.b(done);
        self.land(divide);
        self.divide(a, b);
        self.cbz(RDX, done);
        self.mov(RAX, RDX);
        self.regs(INT, &[0x31], b, RAX);
        self.cmp_const(RAX, 0);
        self.b_if(If::GreaterEqual, done);
        self.adds(RDX, RDX, b);
        self.land(done);
        self.mov(d, RDX);
    }

    /// The same, with `k > 0`.
    pub fn floor_mod_const(&mut self, d: R, a: R, k: i32) {
        if k.count_ones() == 1 {
            // What is left are the lowest bits, also with a negative `a`.
            self.mov(d, a);
            return self.with_number(AND, d, k - 1);
        }
        let done = self.label();
        self.number(B, i64::from(k));
        self.divide(a, B);
        self.cmp_const(RDX, 0);
        self.b_if(If::GreaterEqual, done);
        self.adds(RDX, RDX, B);
        self.land(done);
        self.mov(d, RDX);
    }

    /// `d = a >> k`, keeping the sign.
    pub fn asr(&mut self, d: R, a: R, k: u32) {
        self.mov(d, a);
        self.regs(INT, &[0xC1], 7, d);
        self.code.push(k as u8);
    }

    /// `d = a ^ 1`
    pub fn not(&mut self, d: R, a: R) {
        self.mov(d, a);
        self.with_number(XOR, d, 1);
    }

    pub fn cmp(&mut self, a: R, b: R) {
        self.regs(INT, &[0x39], b, a);
    }

    pub fn cmp_const(&mut self, a: R, k: i32) {
        self.with_number(CMP, a, k);
    }

    pub fn set_if(&mut self, d: R, condition: If) {
        // It only writes one byte of the register. With this prefix, always the
        // lowest one.
        self.put(&[0x40 | d >> 3, 0x0F, 0x90 | code(condition), 0xC0 | d & 7]);
        self.put(&[0x40 | (d >> 3) << 2 | d >> 3, 0x0F, 0xB6, 0xC0 | (d & 7) << 3 | d & 7]);
    }

    /// `d = a + n`
    pub fn add_bytes(&mut self, d: R, a: R, n: u32) {
        match d == a {
            true => self.with_number(ADD, d, n as i32),
            false => self.memory(INT, &[0x8D], d, a, n),
        }
    }

    /// `d = a - n`
    pub fn sub_bytes(&mut self, d: R, a: R, n: u32) {
        self.mov(d, a);
        self.with_number(SUB, d, n as i32);
    }

    // --- Memory ---

    pub fn ldr(&mut self, d: R, base: R, offset: u32) {
        self.memory(INT, &[0x8B], d, base, offset);
    }

    pub fn str(&mut self, a: R, base: R, offset: u32) {
        self.memory(INT, &[0x89], a, base, offset);
    }

    /// `memory = 0`
    pub fn clear(&mut self, base: R, offset: u32) {
        self.memory(INT, &[0xC7], 0, base, offset);
        self.put_i32(0);
    }

    pub fn ldr_float(&mut self, d: R, base: R, offset: u32) {
        self.memory(FLOAT, &[0x0F, 0x10], d, base, offset);
    }

    pub fn str_float(&mut self, a: R, base: R, offset: u32) {
        self.memory(FLOAT, &[0x0F, 0x11], a, base, offset);
    }

    /// The number at position `i`.
    pub fn ldr_item(&mut self, d: R, base: R, i: R) {
        self.item(INT, &[0x8B], d, base, i, 3);
    }

    pub fn str_item(&mut self, a: R, base: R, i: R) {
        self.item(INT, &[0x89], a, base, i, 3);
    }

    pub fn ldr_float_item(&mut self, d: R, base: R, i: R) {
        self.item(FLOAT, &[0x0F, 0x10], d, base, i, 3);
    }

    pub fn str_float_item(&mut self, a: R, base: R, i: R) {
        self.item(FLOAT, &[0x0F, 0x11], a, base, i, 3);
    }

    /// `d = d + i * size`
    pub fn add_items(&mut self, d: R, i: R, size: u32) {
        let _ = self.product_const(C, i, size as i32);
        self.adds(d, d, C);
    }

    // --- Floats ---

    pub fn fmov(&mut self, d: R, a: R) {
        if d != a {
            self.regs(HALF, &[0x0F, 0x28], d, a);
        }
    }

    pub fn float_from_bits(&mut self, d: R, a: R) {
        self.regs(BITS, &[0x0F, 0x6E], d, a);
    }

    pub fn bits_from_float(&mut self, d: R, a: R) {
        self.regs(BITS, &[0x0F, 0x7E], a, d);
    }

    /// A float in one instruction, if it is one of those that fit: only zero.
    pub fn float(&mut self, d: R, k: f64) -> bool {
        let zero = k.to_bits() == 0;
        if zero {
            self.float_zero(d);
        }
        zero
    }

    fn float_zero(&mut self, d: R) {
        self.regs(HALF, &[0x0F, 0x57], d, d);
    }

    /// `d = a op b`
    fn floats(&mut self, op: u8, d: R, a: R, b: R) {
        // The place to work in: not `d` if that would destroy `b`.
        let to = if d == b && d != a { FLOAT_C } else { d };
        self.fmov(to, a);
        self.regs(FLOAT, &[0x0F, op], to, b);
        self.fmov(d, to);
    }

    pub fn fadd(&mut self, d: R, a: R, b: R) {
        self.floats(0x58, d, a, b);
    }

    pub fn fsub(&mut self, d: R, a: R, b: R) {
        self.floats(0x5C, d, a, b);
    }

    pub fn fmul(&mut self, d: R, a: R, b: R) {
        self.floats(0x59, d, a, b);
    }

    pub fn fdiv(&mut self, d: R, a: R, b: R) {
        self.floats(0x5E, d, a, b);
    }

    pub fn fneg(&mut self, d: R, a: R) {
        // Change the first bit.
        self.number(RAX, i64::MIN);
        self.float_from_bits(FLOAT_C, RAX);
        self.fmov(d, a);
        self.regs(HALF, &[0x0F, 0x57], d, FLOAT_C);
    }

    pub fn round_down(&mut self, d: R, a: R) {
        self.regs((Some(0x66), false), &[0x0F, 0x3A, 0x0B], d, a);
        self.code.push(9);
    }

    pub fn float_from_int(&mut self, d: R, a: R) {
        // It only writes half of the register. Without this, it would wait for
        // whatever was computed there before.
        self.float_zero(d);
        self.regs((Some(0xF2), true), &[0x0F, 0x2A], d, a);
    }

    pub fn fcmp(&mut self, a: R, b: R) {
        self.regs((Some(0x66), false), &[0x0F, 0x2E], a, b);
    }

    /// `d = a == b`, false for a NaN.
    pub fn equal_floats(&mut self, d: R, a: R, b: R) {
        // All ones or all zeros.
        self.fmov(FLOAT_C, a);
        self.regs(FLOAT, &[0x0F, 0xC2], FLOAT_C, b);
        self.code.push(0);
        self.bits_from_float(d, FLOAT_C);
        self.regs(INT, &[0x83], 4, d);
        self.code.push(1);
    }

    pub fn b_if_float_zero(&mut self, a: R, to: Label) {
        let nan = self.label();
        self.float_zero(FLOAT_C);
        self.fcmp(a, FLOAT_C);
        // With a NaN it says "equal" too.
        self.b_if(If::Nan, nan);
        self.b_if(If::Equal, to);
        self.land(nan);
    }

    // --- Calls ---

    fn push(&mut self, a: R) {
        self.start(HALF, &[0x50 | a & 7], 0, 0, a);
    }

    fn pop(&mut self, a: R) {
        self.start(HALF, &[0x58 | a & 7], 0, 0, a);
    }

    fn ret(&mut self) {
        self.put(&[0xC3]);
    }

    /// Call the function that is at this place of the context.
    pub fn call_rust(&mut self, function: usize) {
        self.memory(HALF, &[0xFF], 2, CONTEXT, function as u32);
    }

    /// From Rust: `enter(context, stack)`. It returns when the program ends.
    pub fn enter(&mut self, main: Label, exit: Label) {
        OF_RUST.iter().for_each(|reg| self.push(*reg));
        self.str(SP, RDI, offset_of!(Context, rust_stack) as u32);
        self.mov(SP, RSI);
        self.mov(CONTEXT, RDI);
        self.ldr(OBJECTS, CONTEXT, offset_of!(Context, objects) as u32);
        self.number(CALLS_LEFT, MAX_CALL_DEPTH as i64);
        self.bl(main);

        // Also from the middle of any call: the ones in progress are forgotten.
        self.land(exit);
        self.ldr(SP, CONTEXT, offset_of!(Context, rust_stack) as u32);
        OF_RUST.iter().rev().for_each(|reg| self.pop(*reg));
        self.ret();
    }

    /// Start a call: save the kept registers and make room for `size` bytes,
    /// a multiple of 16. Returns how many more it takes: the arguments that
    /// came in the stack are after both.
    pub fn open(&mut self, ints: &[R], _floats: &[R], size: u32) -> u32 {
        ints.iter().for_each(|reg| self.push(*reg));
        self.sub_bytes(SP, SP, size + Asm::filling(ints));
        8 + 8 * ints.len() as u32 + Asm::filling(ints)
    }

    /// End a call that started with the same arguments.
    pub fn close(&mut self, ints: &[R], _floats: &[R], size: u32) {
        self.add_bytes(SP, SP, size + Asm::filling(ints));
        ints.iter().rev().for_each(|reg| self.pop(*reg));
        self.ret();
    }

    /// Rust needs the stack at a multiple of 16. The return address and each
    /// register take 8.
    fn filling(ints: &[R]) -> u32 {
        8 * (1 + ints.len() as u32) % 16
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What it is, how Aura writes it, and the bytes.
    type Check = (&'static str, fn(&mut Asm), &'static [u8]);

    /// Each one with the instructions that a disassembler (`objdump`) reads in
    /// what Aura writes. `r12`, `r13`, `rsp` and `rbp` are special in an address.
    #[test]
    fn instructions_are_the_ones_of_the_disassembler() {
        let checks: &[Check] = &[
            ("mov r9, rbp", |x| x.mov(9, RBP), &[0x49, 0x89, 0xE9]),
            ("mov eax, 7", |x| x.number(RAX, 7), &[0xB8, 0x07, 0x00, 0x00, 0x00]),
            ("mov r12, -5", |x| x.number(12, -5), &[0x49, 0xC7, 0xC4, 0xFB, 0xFF, 0xFF, 0xFF]),
            ("movabs r8, 0x1234567890", |x| x.number(8, 0x12_3456_7890), &[0x49, 0xB8, 0x90, 0x78, 0x56, 0x34, 0x12, 0x00, 0x00, 0x00]),
            ("add rbx, r10", |x| x.adds(RBX, RBX, 10), &[0x4C, 0x01, 0xD3]),
            ("mov rdi, r8; add rdi, r9", |x| x.adds(RDI, 8, 9), &[0x4C, 0x89, 0xC7, 0x4C, 0x01, 0xCF]),
            ("add r9, r8", |x| x.adds(9, 8, 9), &[0x4D, 0x01, 0xC1]),
            ("mov rax, r8; sub rax, r9; mov r9, rax", |x| x.subs(9, 8, 9), &[0x4C, 0x89, 0xC0, 0x4C, 0x29, 0xC8, 0x49, 0x89, 0xC1]),
            ("mov rcx, rbx; neg rcx", |x| x.negs(RCX, RBX), &[0x48, 0x89, 0xD9, 0x48, 0xF7, 0xD9]),
            ("add r11, -128", |x| x.adds_const(11, 11, -128), &[0x49, 0x83, 0xC3, 0x80]),
            ("add r11, 128", |x| x.adds_const(11, 11, 128), &[0x49, 0x81, 0xC3, 0x80, 0x00, 0x00, 0x00]),
            ("sub r13, 1", |x| x.subs_one(13, 13), &[0x49, 0x83, 0xED, 0x01]),
            ("imul r9, r8", |x| assert_eq!(x.product(9, 8, 9), If::Overflow), &[0x4D, 0x0F, 0xAF, 0xC8]),
            ("imul rbx, r12, -5", |x| assert_eq!(x.product_const(RBX, 12, -5), If::Overflow), &[0x49, 0x6B, 0xDC, 0xFB]),
            ("imul rbx, r12, 70000", |x| assert_eq!(x.product_const(RBX, 12, 70_000), If::Overflow), &[0x49, 0x69, 0xDC, 0x70, 0x11, 0x01, 0x00]),
            ("mov rax, rcx; cqo; idiv rsi", |x| x.divide(RCX, RSI), &[0x48, 0x89, 0xC8, 0x48, 0x99, 0x48, 0xF7, 0xFE]),
            ("mov rbx, r8; sar rbx, 3", |x| x.asr(RBX, 8, 3), &[0x4C, 0x89, 0xC3, 0x48, 0xC1, 0xFB, 0x03]),
            ("mov rcx, rdi; xor rcx, 1", |x| x.not(RCX, RDI), &[0x48, 0x89, 0xF9, 0x48, 0x83, 0xF1, 0x01]),
            ("cmp r8, rbx", |x| x.cmp(8, RBX), &[0x49, 0x39, 0xD8]),
            ("cmp rbp, -1", |x| x.cmp_const(RBP, -1), &[0x48, 0x83, 0xFD, 0xFF]),
            ("setl dil; movzx edi, dil", |x| x.set_if(RDI, If::Less), &[0x40, 0x0F, 0x9C, 0xC7, 0x40, 0x0F, 0xB6, 0xFF]),
            ("setbe r9b; movzx r9d, r9b", |x| x.set_if(9, If::LessEqualFloat), &[0x41, 0x0F, 0x96, 0xC1, 0x45, 0x0F, 0xB6, 0xC9]),
            ("lea rsi, [r14 + 72]", |x| x.add_bytes(RSI, OBJECTS, 72), &[0x49, 0x8D, 0x76, 0x48]),
            ("sub rsp, 4096", |x| x.sub_bytes(SP, SP, 4096), &[0x48, 0x81, 0xEC, 0x00, 0x10, 0x00, 0x00]),
            ("mov r8, [rsp]", |x| x.ldr(8, SP, 0), &[0x4C, 0x8B, 0x04, 0x24]),
            ("mov r8, [rsp + 120]", |x| x.ldr(8, SP, 120), &[0x4C, 0x8B, 0x44, 0x24, 0x78]),
            ("mov [rsp + 128], r8", |x| x.str(8, SP, 128), &[0x4C, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00]),
            ("mov rax, [rbp]", |x| x.ldr(RAX, RBP, 0), &[0x48, 0x8B, 0x45, 0x00]),
            ("mov rax, [r12]", |x| x.ldr(RAX, 12, 0), &[0x49, 0x8B, 0x04, 0x24]),
            ("mov rax, [r13]", |x| x.ldr(RAX, 13, 0), &[0x49, 0x8B, 0x45, 0x00]),
            ("mov qword ptr [r14 + 24], 0", |x| x.clear(OBJECTS, 24), &[0x49, 0xC7, 0x46, 0x18, 0x00, 0x00, 0x00, 0x00]),
            ("mov r10, [rsi + 8*r9]", |x| x.ldr_item(10, RSI, 9), &[0x4E, 0x8B, 0x14, 0xCE]),
            ("mov [rbp + 8*rcx], rdx", |x| x.str_item(RDX, RBP, RCX), &[0x48, 0x89, 0x54, 0xCD, 0x00]),
            ("movsd xmm9, [rsi + 8*r12]", |x| x.ldr_float_item(9, RSI, 12), &[0xF2, 0x46, 0x0F, 0x10, 0x0C, 0xE6]),
            ("movsd [r13 + 8*rdi], xmm4", |x| x.str_float_item(4, 13, RDI), &[0xF2, 0x41, 0x0F, 0x11, 0x64, 0xFD, 0x00]),
            ("movsd xmm4, [rsp + 16]", |x| x.ldr_float(4, SP, 16), &[0xF2, 0x0F, 0x10, 0x64, 0x24, 0x10]),
            ("movsd [rsp + 16], xmm12", |x| x.str_float(12, SP, 16), &[0xF2, 0x44, 0x0F, 0x11, 0x64, 0x24, 0x10]),
            ("movaps xmm4, xmm11", |x| x.fmov(4, 11), &[0x41, 0x0F, 0x28, 0xE3]),
            ("movq xmm8, rcx", |x| x.float_from_bits(8, RCX), &[0x66, 0x4C, 0x0F, 0x6E, 0xC1]),
            ("movq r9, xmm2", |x| x.bits_from_float(9, 2), &[0x66, 0x49, 0x0F, 0x7E, 0xD1]),
            ("xorps xmm10, xmm10", |x| assert!(x.float(10, 0.0)), &[0x45, 0x0F, 0x57, 0xD2]),
            ("addsd xmm4, xmm9", |x| x.fadd(4, 4, 9), &[0xF2, 0x41, 0x0F, 0x58, 0xE1]),
            ("movaps xmm3, xmm5; subsd xmm3, xmm4; movaps xmm4, xmm3", |x| x.fsub(4, 5, 4), &[0x0F, 0x28, 0xDD, 0xF2, 0x0F, 0x5C, 0xDC, 0x0F, 0x28, 0xE3]),
            ("mulsd xmm9, xmm4", |x| x.fmul(9, 9, 4), &[0xF2, 0x44, 0x0F, 0x59, 0xCC]),
            ("movaps xmm9, xmm5; divsd xmm9, xmm4", |x| x.fdiv(9, 5, 4), &[0x44, 0x0F, 0x28, 0xCD, 0xF2, 0x44, 0x0F, 0x5E, 0xCC]),
            ("roundsd xmm4, xmm12, 9", |x| x.round_down(4, 12), &[0x66, 0x41, 0x0F, 0x3A, 0x0B, 0xE4, 0x09]),
            ("xorps xmm8, xmm8; cvtsi2sd xmm8, r9", |x| x.float_from_int(8, 9), &[0x45, 0x0F, 0x57, 0xC0, 0xF2, 0x4D, 0x0F, 0x2A, 0xC1]),
            ("ucomisd xmm4, xmm9", |x| x.fcmp(4, 9), &[0x66, 0x41, 0x0F, 0x2E, 0xE1]),
            ("movaps xmm3, xmm4; cmpeqsd xmm3, xmm9; movq rcx, xmm3; and rcx, 1", |x| x.equal_floats(RCX, 4, 9), &[0x0F, 0x28, 0xDC, 0xF2, 0x41, 0x0F, 0xC2, 0xD9, 0x00, 0x66, 0x48, 0x0F, 0x7E, 0xD9, 0x48, 0x83, 0xE1, 0x01]),
            ("movabs rax, 1 << 63; movq xmm3, rax; movaps xmm5, xmm4; xorps xmm5, xmm3", |x| x.fneg(5, 4), &[0x48, 0xB8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x66, 0x48, 0x0F, 0x6E, 0xD8, 0x0F, 0x28, 0xEC, 0x0F, 0x57, 0xEB]),
            ("push r12", |x| x.push(12), &[0x41, 0x54]),
            ("pop rbx", |x| x.pop(RBX), &[0x5B]),
            ("call [r15 + 40]", |x| x.call_rust(40), &[0x41, 0xFF, 0x57, 0x28]),
            ("ret", |x| x.ret(), &[0xC3]),
            ("ud2", |x| x.brk(), &[0x0F, 0x0B]),
        ];
        for (text, write, expected) in checks {
            let mut asm = Asm::default();
            write(&mut asm);
            assert_eq!(asm.finish().unwrap(), *expected, "{}", text);
        }
    }

    #[test]
    fn jumps_count_from_the_next_instruction() {
        let mut asm = Asm::default();
        let (back, ahead) = (asm.label(), asm.label());
        asm.land(back);
        asm.b(ahead);
        asm.b_if(If::Less, back);
        asm.land(ahead);
        asm.bl(back);
        let expected = [0xE9, 6, 0, 0, 0, 0x0F, 0x8C, 0xF5, 0xFF, 0xFF, 0xFF, 0xE8, 0xF0, 0xFF, 0xFF, 0xFF];
        assert_eq!(asm.finish().unwrap(), expected);
    }
}

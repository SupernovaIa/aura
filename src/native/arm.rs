//! The machine instructions of Apple Silicon (AArch64) that Aura writes (D27).
//!
//! Most methods add one instruction, named as in Arm's manual. Integer
//! registers are `x0` to `x30`, and `31` is the zero register or the stack
//! pointer, depending on the instruction. Float registers are `d0` to `d31`.
//!
//! What each register is for:
//!
//! | | |
//! |---|---|
//! | `x0`–`x7`, `d0`–`d7` | arguments and results |
//! | `x1`, `x8`, `x16`, `x17`, `d16`, `d17` | for one instruction |
//! | `x15` | addresses that don't fit in an instruction, remainders |
//! | `x9`–`x14`, `d18`–`d31` | homes that a call destroys |
//! | `x19`–`x25`, `d8`–`d15` | homes that survive a call |
//! | `x26` | how many more nested calls there can be |
//! | `x27` | the first object register of this call |
//! | `x28` | the `Context` |
//! | `x29`, `x30` | the frame of this call, and where it returns |

use std::mem::offset_of;

use super::Context;
use super::asm::{If, Label, Labels, R};
use super::plan::Machine;
use crate::interpreter::MAX_CALL_DEPTH;

const ZERO: R = 31;
pub const SP: R = 31;
const FRAME: R = 29;

/// For one instruction of the bytecode.
pub const A: R = 16;
pub const B: R = 17;
pub const C: R = 8;
/// The address of an object inside a list.
pub const PLACE: R = 1;
pub const FLOAT_A: R = 16;
pub const FLOAT_B: R = 17;

pub const CALLS_LEFT: R = 26;
pub const OBJECTS: R = 27;
pub const CONTEXT: R = 28;

/// Where a function gives its result, in Aura and in Rust.
pub const RESULT: R = 0;
/// Arguments of the functions of Aura that go in registers.
pub const ARGS: &[R] = &[0, 1, 2, 3, 4, 5, 6, 7];
/// Arguments of the functions of Rust.
pub const RUST_ARGS: [R; 5] = [0, 1, 2, 3, 4];

pub const MACHINE: Machine = Machine {
    kept_ints: &[19, 20, 21, 22, 23, 24, 25],
    free_ints: &[9, 10, 11, 12, 13, 14],
    kept_floats: &[8, 9, 10, 11, 12, 13, 14, 15],
    free_floats: &[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
};

/// With almost none, so the tests find the mistakes of using slots.
#[cfg(test)]
pub const SMALL_MACHINE: Machine = Machine {
    kept_ints: &[19],
    free_ints: &[9],
    kept_floats: &[8],
    free_floats: &[18],
};

/// How the machine says each condition.
fn code(condition: If) -> u32 {
    match condition {
        If::Equal => 0,
        If::NotEqual => 1,
        If::AtLeast => 2,
        If::Below => 3,
        If::LessFloat => 4,
        If::Overflow | If::Nan => 6,
        If::Above => 8,
        If::LessEqualFloat => 9,
        If::GreaterEqual => 10,
        If::Less => 11,
        If::Greater => 12,
        If::LessEqual => 13,
    }
}

#[derive(Clone, Copy)]
enum Field {
    /// 26 bits: `b` and `bl`.
    Far,
    /// 19 bits: the ones with a condition.
    Near,
}

#[derive(Default)]
pub struct Asm {
    code: Vec<u32>,
    labels: Labels<Field>,
}

fn r(reg: R, at: u32) -> u32 {
    u32::from(reg) << at
}

impl Asm {
    /// Every one of these machines has all it needs.
    pub fn can_run() -> bool {
        true
    }

    fn put(&mut self, word: u32) {
        self.code.push(word);
    }

    // --- Labels ---

    pub fn label(&mut self) -> Label {
        self.labels.new_label()
    }

    pub fn land(&mut self, label: Label) {
        self.labels.land(label, self.code.len());
    }

    fn jump(&mut self, word: u32, to: Label, field: Field) {
        self.labels.jumps.push((self.code.len(), to, field));
        self.put(word);
    }

    /// Fill in the jumps. `None` if one doesn't reach its target.
    pub fn finish(mut self) -> Option<Vec<u8>> {
        for &(at, label, field) in &self.labels.jumps {
            let distance = self.labels.place(label) as i64 - at as i64;
            let (bits, shift) = match field {
                Field::Far => (26, 0),
                Field::Near => (19, 5),
            };
            let limit = 1i64 << (bits - 1);
            if !(-limit..limit).contains(&distance) {
                return None;
            }
            self.code[at] |= (distance as u32 & ((1 << bits) - 1)) << shift;
        }
        Some(self.code.iter().flat_map(|word| word.to_le_bytes()).collect())
    }

    pub fn b(&mut self, to: Label) {
        self.jump(0x1400_0000, to, Field::Far);
    }

    pub fn bl(&mut self, to: Label) {
        self.jump(0x9400_0000, to, Field::Far);
    }

    pub fn b_if(&mut self, condition: If, to: Label) {
        self.jump(0x5400_0000 | code(condition), to, Field::Near);
    }

    pub fn cbz(&mut self, a: R, to: Label) {
        self.jump(0xB400_0000 | r(a, 0), to, Field::Near);
    }

    pub fn cbnz(&mut self, a: R, to: Label) {
        self.jump(0xB500_0000 | r(a, 0), to, Field::Near);
    }

    fn blr(&mut self, a: R) {
        self.put(0xD63F_0000 | r(a, 5));
    }

    fn ret(&mut self) {
        self.put(0xD65F_03C0);
    }

    /// Stop with a crash: for what is never reached.
    pub fn brk(&mut self) {
        self.put(0xD420_0000);
    }

    // --- Integers ---

    fn three(&mut self, word: u32, d: R, a: R, b: R) {
        self.put(word | r(b, 16) | r(a, 5) | r(d, 0));
    }

    pub fn mov(&mut self, d: R, a: R) {
        if d != a {
            self.three(0xAA00_0000, d, ZERO, a);
        }
    }

    /// Any number, in one to four instructions.
    pub fn number(&mut self, d: R, k: i64) {
        // From all zeros or from all ones, whichever leaves less to write.
        let halves = [0, 16, 32, 48].map(|shift| (k as u64 >> shift) as u16);
        let (zeros, ones) = (
            halves.iter().filter(|&&half| half == 0).count(),
            halves.iter().filter(|&&half| half == 0xFFFF).count(),
        );
        let (first, empty) = match ones > zeros {
            true => (0x9280_0000, 0xFFFF),
            false => (0xD280_0000, 0),
        };
        let mut started = false;
        for (i, half) in halves.into_iter().enumerate() {
            if half == empty {
                continue;
            }
            let bits = if !started && empty != 0 { !half } else { half };
            let word = if started { 0xF280_0000 } else { first };
            self.put(word | (i as u32) << 21 | u32::from(bits) << 5 | r(d, 0));
            started = true;
        }
        if !started {
            self.put(first | r(d, 0));
        }
    }

    /// `d = a + (b >> 63)`: one less if `b` is negative.
    fn add_sign(&mut self, d: R, a: R, b: R) {
        self.three(0x8B80_FC00, d, a, b);
    }

    pub fn adds(&mut self, d: R, a: R, b: R) {
        self.three(0xAB00_0000, d, a, b);
    }

    pub fn subs(&mut self, d: R, a: R, b: R) {
        self.three(0xEB00_0000, d, a, b);
    }

    fn eor(&mut self, d: R, a: R, b: R) {
        self.three(0xCA00_0000, d, a, b);
    }

    /// `d = a ^ 1`
    pub fn not(&mut self, d: R, a: R) {
        self.put(0xD240_0000 | r(a, 5) | r(d, 0));
    }

    fn mul(&mut self, d: R, a: R, b: R) {
        self.three(0x9B00_7C00, d, a, b);
    }

    /// The high half of the product.
    fn smulh(&mut self, d: R, a: R, b: R) {
        self.three(0x9B40_7C00, d, a, b);
    }

    /// `d = a * b + c`
    fn madd(&mut self, d: R, a: R, b: R, c: R) {
        self.three(0x9B00_0000 | r(c, 10), d, a, b);
    }

    /// `d = c - a * b`
    fn msub(&mut self, d: R, a: R, b: R, c: R) {
        self.three(0x9B00_8000 | r(c, 10), d, a, b);
    }

    fn sdiv(&mut self, d: R, a: R, b: R) {
        self.three(0x9AC0_0C00, d, a, b);
    }

    /// `d = a >> k`, keeping the sign.
    pub fn asr(&mut self, d: R, a: R, k: u32) {
        self.put(0x9340_FC00 | k << 16 | r(a, 5) | r(d, 0));
    }

    fn with_number(&mut self, word: u32, d: R, a: R, k: u32) {
        assert!(k < 4096);
        self.put(word | k << 10 | r(a, 5) | r(d, 0));
    }

    /// With `k` below 4096, as in the next three.
    fn add_number(&mut self, d: R, a: R, k: u32) {
        self.with_number(0x9100_0000, d, a, k);
    }

    fn sub_number(&mut self, d: R, a: R, k: u32) {
        self.with_number(0xD100_0000, d, a, k);
    }

    fn adds_number(&mut self, d: R, a: R, k: u32) {
        self.with_number(0xB100_0000, d, a, k);
    }

    fn subs_number(&mut self, d: R, a: R, k: u32) {
        self.with_number(0xF100_0000, d, a, k);
    }

    /// `d = a + k * 4096`
    fn add_pages(&mut self, d: R, a: R, k: u32) {
        self.with_number(0x9140_0000, d, a, k);
    }

    fn sub_pages(&mut self, d: R, a: R, k: u32) {
        self.with_number(0xD140_0000, d, a, k);
    }

    pub fn cmp(&mut self, a: R, b: R) {
        self.subs(ZERO, a, b);
    }

    /// Compare `a` with the sign of `b`: 0 or -1.
    fn cmp_sign(&mut self, a: R, b: R) {
        self.three(0xEB80_FC00, ZERO, a, b);
    }

    /// If the last comparison was equal, compare `a` with 1. If not, leave
    /// no overflow.
    fn if_equal_cmp_one(&mut self, a: R) {
        self.put(0xFA41_0800 | r(a, 5));
    }

    pub fn set_if(&mut self, d: R, condition: If) {
        self.put(0x9A9F_07E0 | (code(condition) ^ 1) << 12 | r(d, 0));
    }

    // --- Operations that take several, or a number of any size ---

    /// `d = a + n`
    pub fn add_bytes(&mut self, d: R, a: R, n: u32) {
        self.add_number(d, a, n & 4095);
        if n > 4095 {
            self.add_pages(d, d, n >> 12);
        }
    }

    /// `d = a - n`
    pub fn sub_bytes(&mut self, d: R, a: R, n: u32) {
        self.sub_number(d, a, n & 4095);
        if n > 4095 {
            self.sub_pages(d, d, n >> 12);
        }
    }

    /// `d = -a`, noticing an overflow, as in the next two.
    pub fn negs(&mut self, d: R, a: R) {
        self.subs(d, ZERO, a);
    }

    pub fn adds_const(&mut self, d: R, a: R, k: i32) {
        match k {
            0..4096 => self.adds_number(d, a, k as u32),
            -4095..0 => self.subs_number(d, a, k.unsigned_abs()),
            _ => {
                self.number(B, i64::from(k));
                self.adds(d, a, B);
            }
        }
    }

    pub fn subs_one(&mut self, d: R, a: R) {
        self.subs_number(d, a, 1);
    }

    pub fn cmp_const(&mut self, a: R, k: i32) {
        match k {
            0..4096 => self.subs_number(ZERO, a, k as u32),
            -4095..0 => self.adds_number(ZERO, a, k.unsigned_abs()),
            _ => {
                self.number(B, i64::from(k));
                self.cmp(a, B);
            }
        }
    }

    /// `d = a * b`. The condition says whether it didn't fit.
    pub fn product(&mut self, d: R, a: R, b: R) -> If {
        self.mul(C, a, b);
        // It fits if the high half only repeats the sign of the low one.
        self.smulh(B, a, b);
        self.cmp_sign(B, C);
        self.mov(d, C);
        If::NotEqual
    }

    pub fn product_const(&mut self, d: R, a: R, k: i32) -> If {
        self.number(B, i64::from(k));
        self.product(d, a, B)
    }

    /// Jump if `a // b` overflows: only the smallest number divided by -1.
    pub fn b_if_too_big(&mut self, a: R, b: R, to: Label) {
        self.adds_number(ZERO, b, 1);
        self.if_equal_cmp_one(a);
        self.b_if(If::Overflow, to);
    }

    /// `d = a // b`, when it is known that it can be done.
    pub fn floor_div(&mut self, d: R, a: R, b: R) {
        // The machine rounds towards zero. If something is left with
        // the other sign, the result is one less (D9).
        let exact = self.label();
        self.sdiv(C, a, b);
        self.msub(15, C, b, a);
        self.cbz(15, exact);
        self.eor(15, 15, b);
        self.add_sign(C, C, 15);
        self.land(exact);
        self.mov(d, C);
    }

    /// The same, with `k > 0`.
    pub fn floor_div_const(&mut self, d: R, a: R, k: i32) {
        self.number(B, i64::from(k));
        self.sdiv(C, a, B);
        self.msub(15, C, B, a);
        self.add_sign(d, C, 15);
    }

    /// `d = a % b`, with the sign of `b` (D30). It works with every number but 0.
    pub fn floor_mod(&mut self, d: R, a: R, b: R) {
        let done = self.label();
        self.sdiv(C, a, b);
        self.msub(15, C, b, a);
        self.cbz(15, done);
        self.eor(C, 15, b);
        self.cmp_const(C, 0);
        self.b_if(If::GreaterEqual, done);
        self.adds(15, 15, b);
        self.land(done);
        self.mov(d, 15);
    }

    /// The same, with `k > 0`.
    pub fn floor_mod_const(&mut self, d: R, a: R, k: i32) {
        if k.count_ones() == 1 {
            // What is left are the lowest bits, also with a negative `a`.
            self.number(B, i64::from(k) - 1);
            return self.three(0x8A00_0000, d, a, B);
        }
        self.number(B, i64::from(k));
        self.floor_mod(d, a, B);
    }

    /// `d = a == b`, false for a NaN.
    pub fn equal_floats(&mut self, d: R, a: R, b: R) {
        self.fcmp(a, b);
        self.set_if(d, If::Equal);
    }

    pub fn b_if_float_zero(&mut self, a: R, to: Label) {
        self.fcmp_zero(a);
        self.b_if(If::Equal, to);
    }

    /// `d = d + i * size`
    pub fn add_items(&mut self, d: R, i: R, size: u32) {
        self.number(C, i64::from(size));
        self.madd(d, i, C, d);
    }

    /// `memory = 0`
    pub fn clear(&mut self, base: R, offset: u32) {
        self.str(ZERO, base, offset);
    }

    /// Call the function that is at this place of the context.
    pub fn call_rust(&mut self, function: usize) {
        self.ldr(A, CONTEXT, function as u32);
        self.blr(A);
    }

    // --- Calls ---

    /// From Rust: `enter(context, stack)`. It returns when the program ends.
    pub fn enter(&mut self, main: Label, exit: Label) {
        const SAVED: i32 = 160;
        self.push(FRAME, 30, SAVED);
        for (i, reg) in (19..29).step_by(2).enumerate() {
            self.stp(reg, reg + 1, SP, 16 + 16 * i as i32);
        }
        for (i, reg) in (8..16).step_by(2).enumerate() {
            self.stp_float(reg, reg + 1, SP, 96 + 16 * i as i32);
        }
        self.add_number(FRAME, SP, 0);
        self.str(FRAME, 0, offset_of!(Context, rust_stack) as u32);
        self.add_number(SP, 1, 0);
        self.mov(CONTEXT, 0);
        self.ldr(OBJECTS, CONTEXT, offset_of!(Context, objects) as u32);
        self.number(CALLS_LEFT, MAX_CALL_DEPTH as i64);
        self.bl(main);

        // Also from the middle of any call: the ones in progress are forgotten.
        self.land(exit);
        self.ldr(A, CONTEXT, offset_of!(Context, rust_stack) as u32);
        self.add_number(SP, A, 0);
        for (i, reg) in (19..29).step_by(2).enumerate() {
            self.ldp(reg, reg + 1, SP, 16 + 16 * i as i32);
        }
        for (i, reg) in (8..16).step_by(2).enumerate() {
            self.ldp_float(reg, reg + 1, SP, 96 + 16 * i as i32);
        }
        self.pop(FRAME, 30, SAVED);
        self.ret();
    }

    /// Start a call: save the kept registers and make room for `size` bytes,
    /// a multiple of 16. Returns how many more it takes: the arguments that
    /// came in the stack are after both.
    pub fn open(&mut self, ints: &[R], floats: &[R], size: u32) -> u32 {
        let saved = Asm::saved(ints, floats);
        self.push(FRAME, 30, saved);
        self.add_number(FRAME, SP, 0);
        self.kept(ints, floats, true);
        self.sub_bytes(SP, SP, size);
        saved as u32
    }

    /// End a call that started with the same arguments.
    pub fn close(&mut self, ints: &[R], floats: &[R], _size: u32) {
        self.add_number(SP, FRAME, 0);
        self.kept(ints, floats, false);
        self.pop(FRAME, 30, Asm::saved(ints, floats));
        self.ret();
    }

    fn saved(ints: &[R], floats: &[R]) -> i32 {
        16 + 16 * (ints.len().div_ceil(2) + floats.len().div_ceil(2)) as i32
    }

    /// Save or restore the kept registers.
    fn kept(&mut self, ints: &[R], floats: &[R], save: bool) {
        let mut offset = 16;
        for pair in ints.chunks(2) {
            let (a, b) = (pair[0], *pair.last().unwrap_or(&pair[0]));
            match save {
                true => self.stp(a, b, FRAME, offset),
                // Loading the same register twice isn't allowed.
                false if a == b => self.ldr(a, FRAME, offset as u32),
                false => self.ldp(a, b, FRAME, offset),
            }
            offset += 16;
        }
        for pair in floats.chunks(2) {
            let (a, b) = (pair[0], *pair.last().unwrap_or(&pair[0]));
            match save {
                true => self.stp_float(a, b, FRAME, offset),
                false if a == b => self.ldr_float(a, FRAME, offset as u32),
                false => self.ldp_float(a, b, FRAME, offset),
            }
            offset += 16;
        }
    }

    // --- Memory ---

    /// The part of an address that doesn't fit in the instruction goes to
    /// `x15` first.
    fn at(&mut self, base: R, offset: u32) -> (R, u32) {
        assert!(offset.is_multiple_of(8));
        if offset < 32768 {
            return (base, offset / 8);
        }
        self.add_pages(15, base, offset >> 12);
        (15, (offset & 4095) / 8)
    }

    fn memory(&mut self, word: u32, a: R, base: R, offset: u32) {
        let (base, k) = self.at(base, offset);
        self.put(word | k << 10 | r(base, 5) | r(a, 0));
    }

    pub fn ldr(&mut self, d: R, base: R, offset: u32) {
        self.memory(0xF940_0000, d, base, offset);
    }

    pub fn str(&mut self, a: R, base: R, offset: u32) {
        self.memory(0xF900_0000, a, base, offset);
    }

    pub fn ldr_float(&mut self, d: R, base: R, offset: u32) {
        self.memory(0xFD40_0000, d, base, offset);
    }

    pub fn str_float(&mut self, a: R, base: R, offset: u32) {
        self.memory(0xFD00_0000, a, base, offset);
    }

    /// The number at position `i`.
    pub fn ldr_item(&mut self, d: R, base: R, i: R) {
        self.three(0xF860_7800, d, base, i);
    }

    pub fn str_item(&mut self, a: R, base: R, i: R) {
        self.three(0xF820_7800, a, base, i);
    }

    pub fn ldr_float_item(&mut self, d: R, base: R, i: R) {
        self.three(0xFC60_7800, d, base, i);
    }

    pub fn str_float_item(&mut self, a: R, base: R, i: R) {
        self.three(0xFC20_7800, a, base, i);
    }

    fn pair(&mut self, word: u32, a: R, b: R, base: R, offset: i32) {
        assert!(offset % 8 == 0 && (-512..512).contains(&offset));
        let k = (offset / 8) as u32 & 127;
        self.put(word | k << 15 | r(b, 10) | r(base, 5) | r(a, 0));
    }

    fn stp(&mut self, a: R, b: R, base: R, offset: i32) {
        self.pair(0xA900_0000, a, b, base, offset);
    }

    fn ldp(&mut self, a: R, b: R, base: R, offset: i32) {
        self.pair(0xA940_0000, a, b, base, offset);
    }

    fn stp_float(&mut self, a: R, b: R, base: R, offset: i32) {
        self.pair(0x6D00_0000, a, b, base, offset);
    }

    fn ldp_float(&mut self, a: R, b: R, base: R, offset: i32) {
        self.pair(0x6D40_0000, a, b, base, offset);
    }

    /// Move the stack pointer down by `size` and save two registers there.
    fn push(&mut self, a: R, b: R, size: i32) {
        self.pair(0xA980_0000, a, b, SP, -size);
    }

    fn pop(&mut self, a: R, b: R, size: i32) {
        self.pair(0xA8C0_0000, a, b, SP, size);
    }

    // --- Floats ---

    pub fn fmov(&mut self, d: R, a: R) {
        if d != a {
            self.put(0x1E60_4000 | r(a, 5) | r(d, 0));
        }
    }

    pub fn float_from_bits(&mut self, d: R, a: R) {
        self.put(0x9E67_0000 | r(a, 5) | r(d, 0));
    }

    pub fn bits_from_float(&mut self, d: R, a: R) {
        self.put(0x9E66_0000 | r(a, 5) | r(d, 0));
    }

    /// A float in one instruction, if it is one of those that fit: those
    /// with 4 bits after the first, from 1/8 to 31.
    pub fn float(&mut self, d: R, k: f64) -> bool {
        let bits = k.to_bits();
        let exponent = (bits >> 52 & 0x7FF) as i64 - 1023;
        if bits & 0xFFFF_FFFF_FFFF != 0 || !(-3..=4).contains(&exponent) {
            return false;
        }
        let imm = (bits >> 63) << 7 | ((exponent + 3) as u64 ^ 4) << 4 | (bits >> 48 & 15);
        self.put(0x1E60_1000 | (imm as u32) << 13 | r(d, 0));
        true
    }

    pub fn fadd(&mut self, d: R, a: R, b: R) {
        self.three(0x1E60_2800, d, a, b);
    }

    pub fn fsub(&mut self, d: R, a: R, b: R) {
        self.three(0x1E60_3800, d, a, b);
    }

    pub fn fmul(&mut self, d: R, a: R, b: R) {
        self.three(0x1E60_0800, d, a, b);
    }

    pub fn fdiv(&mut self, d: R, a: R, b: R) {
        self.three(0x1E60_1800, d, a, b);
    }

    pub fn fneg(&mut self, d: R, a: R) {
        self.put(0x1E61_4000 | r(a, 5) | r(d, 0));
    }

    /// Round down.
    pub fn round_down(&mut self, d: R, a: R) {
        self.put(0x1E65_4000 | r(a, 5) | r(d, 0));
    }

    pub fn fcmp(&mut self, a: R, b: R) {
        self.put(0x1E60_2000 | r(b, 16) | r(a, 5));
    }

    fn fcmp_zero(&mut self, a: R) {
        self.put(0x1E60_2008 | r(a, 5));
    }

    pub fn float_from_int(&mut self, d: R, a: R) {
        self.put(0x9E62_0000 | r(a, 5) | r(d, 0));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Against what Apple's assembler (`as`) writes for the same ones.
    #[test]
    fn instructions_are_the_ones_of_the_assembler() {
        let mut asm = Asm::default();
        let (back, ahead) = (asm.label(), asm.label());
        asm.mov(1, 2);
        asm.number(3, 0);
        asm.number(3, 77);
        asm.number(3, -5);
        asm.number(3, 0x12345678);
        asm.number(3, -0x12345678);
        asm.number(3, i64::MIN);
        asm.number(3, i64::MAX);
        asm.number(3, 0x1234_0000_5678_0000);
        asm.add_sign(1, 2, 3);
        asm.adds(1, 2, 3);
        asm.subs(1, 2, 3);
        asm.subs(1, ZERO, 3);
        asm.eor(1, 2, 3);
        asm.not(1, 2);
        asm.mul(1, 2, 3);
        asm.smulh(1, 2, 3);
        asm.madd(1, 2, 3, 4);
        asm.msub(1, 2, 3, 4);
        asm.sdiv(1, 2, 3);
        asm.asr(1, 2, 0);
        asm.asr(1, 2, 5);
        asm.add_number(1, SP, 9);
        asm.sub_number(SP, SP, 4095);
        asm.adds_number(1, 2, 3);
        asm.subs_number(1, 2, 3);
        asm.add_pages(1, 2, 3);
        asm.sub_pages(1, 2, 3);
        asm.cmp(1, 2);
        asm.cmp_sign(1, 2);
        asm.if_equal_cmp_one(3);
        asm.set_if(1, If::Less);
        asm.set_if(1, If::LessFloat);
        asm.set_if(1, If::LessEqualFloat);
        asm.set_if(1, If::Equal);
        asm.ldr(1, 2, 32760);
        asm.str(1, SP, 40);
        asm.ldr(1, 2, 40008);
        asm.ldr_float(1, 2, 8);
        asm.str_float(1, 2, 8);
        asm.ldr_item(1, 2, 3);
        asm.str_item(1, 2, 3);
        asm.ldr_float_item(1, 2, 3);
        asm.str_float_item(1, 2, 3);
        asm.stp(1, 2, SP, 16);
        asm.ldp(1, 2, 3, -16);
        asm.stp_float(1, 2, 3, 16);
        asm.ldp_float(1, 2, 3, 16);
        asm.push(29, 30, 160);
        asm.pop(29, 30, 160);
        asm.fmov(1, 2);
        asm.float_from_bits(1, 2);
        asm.bits_from_float(1, 2);
        let _ = asm.float(1, 1.0);
        let _ = asm.float(1, -2.5);
        let _ = asm.float(1, 0.125);
        let _ = asm.float(1, 31.0);
        let _ = asm.float(1, 0.4375);
        let _ = asm.float(1, 4.0);
        asm.fadd(1, 2, 3);
        asm.fsub(1, 2, 3);
        asm.fmul(1, 2, 3);
        asm.fdiv(1, 2, 3);
        asm.fneg(1, 2);
        asm.round_down(1, 2);
        asm.fcmp(1, 2);
        asm.fcmp_zero(1);
        asm.float_from_int(1, 2);
        asm.blr(16);
        asm.ret();
        asm.brk();
        asm.land(back);
        asm.b(back);
        asm.bl(back);
        asm.b_if(If::Overflow, back);
        asm.b_if(If::Below, ahead);
        asm.cbz(1, ahead);
        asm.cbnz(1, back);
        asm.b(ahead);
        asm.number(3, -1);
        asm.land(ahead);
        let expected = [
            0xAA02_03E1, 0xD280_0003, 0xD280_09A3, 0x9280_0083, 0xD28A_CF03, 0xF2A2_4683, 0x928A_CEE3,
            0xF2BD_B963, 0xD2F0_0003, 0x92F0_0003, 0xD2AA_CF03, 0xF2E2_4683, 0x8B83_FC41, 0xAB03_0041,
            0xEB03_0041, 0xEB03_03E1, 0xCA03_0041, 0xD240_0041, 0x9B03_7C41, 0x9B43_7C41, 0x9B03_1041,
            0x9B03_9041, 0x9AC3_0C41, 0x9340_FC41, 0x9345_FC41, 0x9100_27E1, 0xD13F_FFFF, 0xB100_0C41,
            0xF100_0C41, 0x9140_0C41, 0xD140_0C41, 0xEB02_003F, 0xEB82_FC3F, 0xFA41_0860, 0x9A9F_A7E1,
            0x9A9F_57E1, 0x9A9F_87E1, 0x9A9F_17E1, 0xF97F_FC41, 0xF900_17E1, 0x9140_244F, 0xF946_25E1,
            0xFD40_0441, 0xFD00_0441, 0xF863_7841, 0xF823_7841, 0xFC63_7841, 0xFC23_7841, 0xA901_0BE1,
            0xA97F_0861, 0x6D01_0861, 0x6D41_0861, 0xA9B6_7BFD, 0xA8CA_7BFD, 0x1E60_4041, 0x9E67_0041,
            0x9E66_0041, 0x1E6E_1001, 0x1E70_9001, 0x1E68_1001, 0x1E67_F001, 0x1E6B_9001, 0x1E62_1001,
            0x1E63_2841, 0x1E63_3841, 0x1E63_0841, 0x1E63_1841, 0x1E61_4041, 0x1E65_4041, 0x1E62_2020,
            0x1E60_2028, 0x9E62_0041, 0xD63F_0200, 0xD65F_03C0, 0xD420_0000, 0x1400_0000, 0x97FF_FFFF,
            0x54FF_FFC6, 0x5400_00A3, 0xB400_0081, 0xB5FF_FF61, 0x1400_0002, 0x9280_0003,
        ];
        let words = asm.finish().unwrap();
        for (i, (got, expected)) in words.chunks(4).zip(expected).enumerate() {
            let got = u32::from_le_bytes(got.try_into().unwrap());
            assert_eq!(got, expected, "word {}: {:08x}, not {:08x}", i, got, expected);
        }
    }
}

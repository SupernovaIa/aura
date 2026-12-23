//! The bytecode (D22): what the compiler writes and the VM runs.
//!
//! A register machine. Each call has its own registers, in two files: one of
//! 64-bit numbers (`Int`, `Float` as its bits, `Bool` as 0 or 1) and one of
//! strings. The compiler knows every type, so registers carry no tag and each
//! instruction works on one type. `nil` takes no register at all.
//!
//! In the comments, `d` is where the result goes, `a` and `b` are operands,
//! `k` is a number inside the instruction and `to` is a position in the code.

use std::rc::Rc;

use crate::diagnostic::Span;

pub type Reg = u32;

#[derive(Debug, Clone, Copy)]
pub enum Instr {
    // Moving values.
    Int(Reg, i64),
    Float(Reg, f64),
    Text(Reg, u32), // from the program's constants
    Move(Reg, Reg),
    MoveText(Reg, Reg),
    ToFloat(Reg, Reg),

    // Int arithmetic: stops the program on overflow or division by zero.
    Add(Reg, Reg, Reg),
    Sub(Reg, Reg, Reg),
    Mul(Reg, Reg, Reg),
    FloorDiv(Reg, Reg, Reg),
    Negate(Reg, Reg),
    AddConst(Reg, Reg, i32),
    MulConst(Reg, Reg, i32),
    FloorDivConst(Reg, Reg, i32), // k > 0, so it can't fail

    // Float arithmetic: only dividing by zero stops the program.
    AddFloat(Reg, Reg, Reg),
    SubFloat(Reg, Reg, Reg),
    MulFloat(Reg, Reg, Reg),
    DivFloat(Reg, Reg, Reg),
    FloorDivFloat(Reg, Reg, Reg),
    NegateFloat(Reg, Reg),

    Join(Reg, Reg, Reg), // of strings

    // Comparisons, giving a Bool. `a > b` is `b < a`. The first two also
    // compare Bools. Ordering a NaN stops the program.
    Equal(Reg, Reg, Reg),
    NotEqual(Reg, Reg, Reg),
    Less(Reg, Reg, Reg),
    LessEqual(Reg, Reg, Reg),
    EqualFloat(Reg, Reg, Reg),
    LessFloat(Reg, Reg, Reg),
    LessEqualFloat(Reg, Reg, Reg),
    EqualText(Reg, Reg, Reg),
    Not(Reg, Reg),

    // Jumps.
    Jump(u32),
    JumpIf(Reg, u32),
    JumpIfNot(Reg, u32),
    JumpIfEqual(Reg, Reg, u32),
    JumpIfNotEqual(Reg, Reg, u32),
    JumpIfLess(Reg, Reg, u32),
    JumpIfLessEqual(Reg, Reg, u32),
    JumpIfEqualConst(Reg, i32, u32),
    JumpIfNotEqualConst(Reg, i32, u32),
    JumpIfLessConst(Reg, i32, u32),
    JumpIfLessEqualConst(Reg, i32, u32),
    JumpIfGreaterConst(Reg, i32, u32),
    JumpIfGreaterEqualConst(Reg, i32, u32),

    /// Call a function. Its registers start at these two of the caller, where
    /// the arguments already are, and its result ends up in the first one.
    Call { function: u32, numbers: Reg, texts: Reg },
    Return(Reg),
    ReturnText(Reg),
    ReturnNil,

    PrintInt(Reg),
    PrintFloat(Reg),
    PrintBool(Reg),
    PrintText(Reg),
    PrintNil,
}

pub struct Routine {
    pub name: String,
    pub code: Vec<Instr>,
    /// Where each instruction comes from, for runtime errors.
    pub spans: Vec<Span>,
    /// How many registers of each file it uses.
    pub numbers: u32,
    pub texts: u32,
}

pub struct Program {
    /// The functions and, last, the code at the top level.
    pub routines: Vec<Routine>,
    pub constants: Vec<Rc<str>>,
}

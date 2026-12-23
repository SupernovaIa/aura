//! The bytecode (D22): what the compiler writes and the VM runs.
//!
//! A register machine. Each call has its own registers, in two files: one of
//! 64-bit numbers (`Int`, `Float` as its bits, `Bool` as 0 or 1) and one of
//! objects (strings and lists, which live elsewhere and are shared until one
//! of their owners changes them). The compiler knows every type, so registers carry no tag and each
//! instruction works on one type. `nil` takes no register at all.
//!
//! In the comments, `d` is where the result goes, `a` and `b` are operands,
//! `k` is a number inside the instruction and `to` is a position in the code.

use std::rc::Rc;

use crate::ast::Type;
use crate::diagnostic::Span;

pub type Reg = u32;

#[derive(Debug, Clone, Copy)]
pub enum Instr {
    // Moving values.
    Int(Reg, i64),
    Float(Reg, f64),
    Text(Reg, u32), // from the program's constants
    Move(Reg, Reg),
    MoveObject(Reg, Reg),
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

    Join(Reg, Reg, Reg), // `a + b` with strings

    // Lists. An index out of range stops the program. Changing a list that
    // something else also holds changes a copy.
    /// A list with `count` items, which are in registers one after another.
    NewNumbers { d: Reg, first: Reg, count: u32 },
    NewObjects { d: Reg, first: Reg, count: u32 },
    Len(Reg, Reg),
    /// `d = a[b]`
    GetNumber(Reg, Reg, Reg),
    GetObject(Reg, Reg, Reg),
    /// The same, leaving nothing in the list: its item is about to change,
    /// and it must have no other owner by then.
    TakeObject(Reg, Reg, Reg),
    /// `d[a] = b`
    SetNumber(Reg, Reg, Reg),
    SetObject(Reg, Reg, Reg),
    /// Add `a` at the end of `d`.
    PushNumber(Reg, Reg),
    PushObject(Reg, Reg),
    /// `d = a + b`. When `d` is `a`, it grows where it is.
    Concat(Reg, Reg, Reg),
    /// Of lists or maps. The last one says whether the numbers in it are
    /// Floats (keys never are).
    EqualList(Reg, Reg, Reg, bool),
    // Maps. A value is reached through its place, a number that says where the
    // map keeps the pair. `Number` or `Text` is about the key.
    /// An empty map; whether its keys and its values are objects.
    NewMap { d: Reg, texts: bool, objects: bool },
    /// The place of key `b` in map `a`. It stops the program if there is none.
    /// The last one says whether the key is a Bool, for the message.
    FindNumber(Reg, Reg, Reg, bool),
    FindText(Reg, Reg, Reg),
    /// The same, adding the key at the end if it is new.
    AddNumber(Reg, Reg, Reg),
    AddText(Reg, Reg, Reg),
    /// Whether map `b` has key `a`.
    HasNumber(Reg, Reg, Reg),
    HasText(Reg, Reg, Reg),
    /// The value of map `a` at place `b`.
    ValueNumber(Reg, Reg, Reg),
    ValueObject(Reg, Reg, Reg),
    /// Like `TakeObject`.
    TakeValue(Reg, Reg, Reg),
    /// The value of map `d` at place `a` becomes `b`.
    PutNumber(Reg, Reg, Reg),
    PutObject(Reg, Reg, Reg),
    Keys(Reg, Reg),

    // Text. Converting stops the program if there is no such number.
    TextOfInt(Reg, Reg),
    TextOfFloat(Reg, Reg),
    TextOfBool(Reg, Reg),
    TextOfList(Reg, Reg, u32), // and its type, as in `PrintList`
    IntOfText(Reg, Reg),
    IntOfFloat(Reg, Reg),
    FloatOfText(Reg, Reg),
    IsInt(Reg, Reg),
    IsFloat(Reg, Reg),
    Split(Reg, Reg, Reg),
    JoinAll(Reg, Reg, Reg), // `join`, of a list
    /// The lines of the input.
    Input(Reg),

    /// Forget an object nobody will use, so it doesn't count as an owner.
    Drop(Reg),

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
    Call { function: u32, numbers: Reg, objects: Reg },
    Return(Reg),
    ReturnObject(Reg),
    ReturnNil,

    PrintInt(Reg),
    PrintFloat(Reg),
    PrintBool(Reg),
    PrintText(Reg),
    PrintList(Reg, u32), // and its type, from the program's types
    PrintNil,
}

pub struct Routine {
    pub name: String,
    pub code: Vec<Instr>,
    /// Where each instruction comes from, for runtime errors.
    pub spans: Vec<Span>,
    /// How many registers of each file it uses.
    pub numbers: u32,
    pub objects: u32,
}

pub struct Program {
    /// The functions and, last, the code at the top level.
    pub routines: Vec<Routine>,
    pub constants: Vec<Rc<str>>,
    /// The types of the lists and maps it turns into text.
    pub types: Vec<Type>,
}

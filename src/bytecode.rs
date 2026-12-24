//! The bytecode (D22): what the compiler writes and the VM runs.
//!
//! A register machine. Each call has its own registers, in two files: one of
//! 64-bit numbers (`Int`, `Float` as its bits, `Bool` as 0 or 1) and one of
//! objects (strings, lists, maps and structs, which live elsewhere and are
//! shared until one of their owners changes them, and anything that may be `nil`). The compiler knows every
//! type, so registers carry no tag and each instruction works on one type. `nil` takes no register at all.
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
    /// It never overflows: `Mod(d, a, b)` with `b` -1 gives 0.
    Mod(Reg, Reg, Reg),
    Negate(Reg, Reg),
    AddConst(Reg, Reg, i32),
    MulConst(Reg, Reg, i32),
    FloorDivConst(Reg, Reg, i32), // k > 0, so it can't fail
    ModConst(Reg, Reg, i32),      // the same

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
    /// `d = a[b..c]`, with `c` in the register after `b`.
    Slice(Reg, Reg, Reg),
    /// `a` in order. The last one says whether it has Floats.
    Sort(Reg, Reg, bool),
    /// `a` without its item at `b`.
    RemoveItem(Reg, Reg, Reg),
    /// List `a` in order of the field `k` of its structs. The last one says
    /// whether it is a Float.
    SortBy(Reg, Reg, u32, bool),
    /// Of lists, maps or structs. The last one is their type, as in `PrintList`.
    EqualList(Reg, Reg, Reg, u16),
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
    /// Map `a` without key `b`, as in `FindNumber` and `FindText`.
    RemoveNumber(Reg, Reg, Reg, bool),
    RemoveText(Reg, Reg, Reg),

    // Structs. `k` is the position of a field in the declaration.
    /// A struct of this type, still without values.
    NewStruct { d: Reg, ty: u32 },
    /// `d = a.k`
    GetFieldNumber(Reg, Reg, u32),
    GetFieldObject(Reg, Reg, u32),
    /// Like `TakeObject`.
    TakeField(Reg, Reg, u32),
    /// `d.k = b`
    SetFieldNumber(Reg, u32, Reg),
    SetFieldObject(Reg, u32, Reg),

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

    /// Forget an object nobody will use, so it doesn't count as an owner. It is
    /// also how a `T?` becomes `nil`.
    Drop(Reg),

    // Values that may be missing (D35). One that is an object needs nothing.
    /// The number `a` as a `T?`.
    Boxed(Reg, Reg),
    /// The number in the `T?` `a`, which isn't `nil`.
    Unboxed(Reg, Reg),
    IsNil(Reg, Reg),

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
    LessText(Reg, Reg, Reg),
    LessEqualText(Reg, Reg, Reg),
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

/// What a number register holds, as far as an instruction can tell.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Kind {
    /// An `Int`, a `Bool` or a place in a map.
    Int,
    Float,
    /// It only passes through.
    Any,
}

/// What an instruction does with the number registers. The native code needs
/// it to know where to keep each one (D27).
pub struct Numbers {
    pub write: Option<(Reg, Kind)>,
    pub reads: [Option<(Reg, Kind)>; 2],
    /// It also reads this many registers in a row, from the first one.
    pub run: (Reg, u32),
}

impl Instr {
    /// The number registers it writes and reads. What a call does with them
    /// depends on the function, so it isn't here.
    pub fn numbers(self) -> Numbers {
        use Instr::*;
        use Kind::{Any, Float as F, Int as I};
        let (write, reads) = match self {
            Int(d, _) => (Some((d, I)), [None, None]),
            Float(d, _) => (Some((d, F)), [None, None]),
            Move(d, a) => (Some((d, Any)), [Some((a, Any)), None]),
            ToFloat(d, a) => (Some((d, F)), [Some((a, I)), None]),

            Add(d, a, b) | Sub(d, a, b) | Mul(d, a, b) | FloorDiv(d, a, b) | Mod(d, a, b)
            | Equal(d, a, b) | NotEqual(d, a, b) | Less(d, a, b) | LessEqual(d, a, b) => {
                (Some((d, I)), [Some((a, I)), Some((b, I))])
            }
            Negate(d, a) | AddConst(d, a, _) | MulConst(d, a, _) | FloorDivConst(d, a, _)
            | ModConst(d, a, _) | Not(d, a) => (Some((d, I)), [Some((a, I)), None]),
            AddFloat(d, a, b) | SubFloat(d, a, b) | MulFloat(d, a, b) | DivFloat(d, a, b)
            | FloorDivFloat(d, a, b) => (Some((d, F)), [Some((a, F)), Some((b, F))]),
            NegateFloat(d, a) => (Some((d, F)), [Some((a, F)), None]),
            EqualFloat(d, a, b) | LessFloat(d, a, b) | LessEqualFloat(d, a, b) => {
                (Some((d, I)), [Some((a, F)), Some((b, F))])
            }

            Len(d, _) | EqualList(d, ..) | FindText(d, ..) | AddText(d, ..) | HasText(d, ..)
            | IntOfText(d, _) | IsInt(d, _) | IsFloat(d, _) | EqualText(d, ..) | LessText(d, ..)
            | LessEqualText(d, ..) => {
                (Some((d, I)), [None, None])
            }
            IsNil(d, _) => (Some((d, I)), [None, None]),
            Unboxed(d, _) => (Some((d, Any)), [None, None]),
            FloatOfText(d, _) => (Some((d, F)), [None, None]),
            GetFieldNumber(d, ..) => (Some((d, Any)), [None, None]),
            IntOfFloat(d, a) => (Some((d, I)), [Some((a, F)), None]),
            GetNumber(d, _, b) | ValueNumber(d, _, b) => (Some((d, Any)), [Some((b, I)), None]),
            FindNumber(d, _, b, _) | AddNumber(d, _, b) | HasNumber(d, b, _) => {
                (Some((d, I)), [Some((b, I)), None])
            }
            SetNumber(_, a, b) | PutNumber(_, a, b) => (None, [Some((a, I)), Some((b, Any))]),
            GetObject(_, _, a) | TakeObject(_, _, a) | ValueObject(_, _, a) | TakeValue(_, _, a)
            | RemoveItem(_, _, a) | RemoveNumber(_, _, a, _) | SetObject(_, a, _) | PutObject(_, a, _) | TextOfInt(_, a) | TextOfBool(_, a)
            | PrintInt(a) | PrintBool(a) => (None, [Some((a, I)), None]),
            Slice(_, _, a) => (None, [Some((a, I)), Some((a + 1, I))]),
            TextOfFloat(_, a) | PrintFloat(a) => (None, [Some((a, F)), None]),
            PushNumber(_, a) | SetFieldNumber(_, _, a) | Boxed(_, a) | Return(a) => (None, [Some((a, Any)), None]),

            JumpIf(a, _) | JumpIfNot(a, _) | JumpIfEqualConst(a, ..) | JumpIfNotEqualConst(a, ..)
            | JumpIfLessConst(a, ..) | JumpIfLessEqualConst(a, ..) | JumpIfGreaterConst(a, ..)
            | JumpIfGreaterEqualConst(a, ..) => (None, [Some((a, I)), None]),
            JumpIfEqual(a, b, _) | JumpIfNotEqual(a, b, _) | JumpIfLess(a, b, _)
            | JumpIfLessEqual(a, b, _) => (None, [Some((a, I)), Some((b, I))]),

            Text(..) | MoveObject(..) | Join(..) | NewNumbers { .. } | NewObjects { .. }
            | PushObject(..) | Concat(..) | NewMap { .. } | Keys(..) | Sort(..)
            | SortBy(..) | NewStruct { .. } | GetFieldObject(..) | TakeField(..) | SetFieldObject(..)
            | RemoveText(..) | TextOfList(..)
            | Split(..) | JoinAll(..) | Input(..) | Drop(..) | Jump(..) | Call { .. }
            | ReturnObject(..) | ReturnNil | PrintText(..) | PrintList(..) | PrintNil => {
                (None, [None, None])
            }
        };
        let run = match self {
            NewNumbers { first, count, .. } => (first, count),
            _ => (0, 0),
        };
        Numbers { write, reads, run }
    }

    /// Where it may go instead of to the next instruction.
    pub fn target(mut self) -> Option<u32> {
        self.target_mut().copied()
    }

    pub fn target_mut(&mut self) -> Option<&mut u32> {
        match self {
            Instr::Jump(to)
            | Instr::JumpIf(_, to)
            | Instr::JumpIfNot(_, to)
            | Instr::JumpIfEqual(_, _, to)
            | Instr::JumpIfNotEqual(_, _, to)
            | Instr::JumpIfLess(_, _, to)
            | Instr::JumpIfLessEqual(_, _, to)
            | Instr::JumpIfEqualConst(_, _, to)
            | Instr::JumpIfNotEqualConst(_, _, to)
            | Instr::JumpIfLessConst(_, _, to)
            | Instr::JumpIfLessEqualConst(_, _, to)
            | Instr::JumpIfGreaterConst(_, _, to)
            | Instr::JumpIfGreaterEqualConst(_, _, to) => Some(to),
            _ => None,
        }
    }

    /// Whether the next instruction can't run after this one.
    pub fn is_last(self) -> bool {
        matches!(
            self,
            Instr::Jump(_) | Instr::Return(_) | Instr::ReturnObject(_) | Instr::ReturnNil
        )
    }
}

pub struct Routine {
    pub name: String,
    /// The arguments arrive in the first registers of each file.
    pub params: Vec<Type>,
    pub result: Type,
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
    /// The types of the lists, maps and structs that some instructions need.
    pub types: Vec<Type>,
}

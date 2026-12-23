//! Abstract syntax tree for Aura.
//!
//! Everything is an expression (D2): there is no separate statement type.
//! Constructs with nothing useful to return (`print`, `let`, assignment,
//! loops) evaluate to `nil`.
//!
//! Every node records the span of source it came from (D18).

use std::rc::Rc;

use crate::diagnostic::Span;

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Expr { kind, span }
    }

    /// Where the value of this expression comes from: for a block, its last
    /// item, recursively. Errors about a value point here, not at a whole
    /// multi-line block.
    pub fn value_span(&self) -> Span {
        match &self.kind {
            ExprKind::Block(items) => items.last().map_or(self.span, Expr::value_span),
            _ => self.span,
        }
    }
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(i64),
    Float(f64),
    Str(String),
    Bool(bool),
    Nil,
    Variable(String),
    Unary {
        op: UnaryOp,
        right: Box<Expr>,
    },
    Binary {
        left: Box<Expr>,
        op: BinaryOp,
        right: Box<Expr>,
    },
    /// `and` / `or`, which short-circuit.
    Logical {
        left: Box<Expr>,
        op: LogicalOp,
        right: Box<Expr>,
    },
    Grouping(Box<Expr>),
    /// `print <expr>`
    Print(Box<Expr>),
    /// `assert <clause>`: something that must be true here, and that the
    /// verifier may use from here on (D20).
    Assert(Box<Expr>),
    /// `let name = <expr>` (immutable) or `var name = <expr>` (mutable).
    Declare {
        name: String,
        mutable: bool,
        value: Box<Expr>,
    },
    /// `name = <expr>`, for a binding declared with `var`.
    Assign {
        name: String,
        value: Box<Expr>,
    },
    /// `{ ... }`: a new scope; evaluates to its last expression (D2).
    Block(Vec<Expr>),
    /// `if cond { ... } else { ... }`. Without `else`, evaluates to `nil`.
    If {
        condition: Box<Expr>,
        then_branch: Box<Expr>,
        else_branch: Option<Box<Expr>>,
    },
    /// `while cond`, its `invariant` clauses and `{ ... }`. Evaluates to
    /// `nil`.
    While {
        condition: Box<Expr>,
        invariants: Vec<Expr>,
        body: Box<Expr>,
    },
    Break,
    Continue,
    /// `fn name(params) -> Type { body }`, top level only (D16). Functions
    /// are registered before a program runs, so the item itself is `nil`.
    Function(Rc<Function>),
    /// `name(args)`. Functions are not values (D16), so the callee is a name.
    Call {
        name: String,
        args: Vec<Expr>,
    },
    /// `return` or `return <expr>`, only inside a function.
    Return(Option<Box<Expr>>),
}

#[derive(Debug)]
pub struct Function {
    pub name: String,
    pub name_span: Span,
    pub params: Vec<Param>,
    /// `Nil` when the signature has no `-> Type`.
    pub return_type: Type,
    /// From `fn` to the end of the signature, without the contract.
    pub signature: Span,
    /// The contract (D19): what must hold on entry and on every way out.
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub body: Expr,
}

#[derive(Debug)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

/// The types a signature can name (D16).
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Type {
    Int,
    Float,
    Bool,
    String,
    Nil,
}

impl Type {
    pub fn from_name(name: &str) -> Option<Type> {
        match name {
            "Int" => Some(Type::Int),
            "Float" => Some(Type::Float),
            "Bool" => Some(Type::Bool),
            "String" => Some(Type::String),
            "Nil" => Some(Type::Nil),
            _ => None,
        }
    }

    pub fn name(&self) -> &'static str {
        match self {
            Type::Int => "Int",
            Type::Float => "Float",
            Type::Bool => "Bool",
            Type::String => "String",
            Type::Nil => "Nil",
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub enum UnaryOp {
    Negate, // -x
    Not,    // not x
}

#[derive(Debug, Clone, Copy)]
pub enum LogicalOp {
    And,
    Or,
}

#[derive(Debug, Clone, Copy)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,      // /  (true division)
    FloorDiv, // // (floor division)
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

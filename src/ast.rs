//! Abstract syntax tree for Aura.
//!
//! Everything is an expression (D2): there is no separate statement type.
//! Constructs with nothing useful to return (`print`, `let`, assignment,
//! loops) evaluate to `nil`.

#[derive(Debug, Clone)]
pub enum Expr {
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
    /// `while cond invariant inv { ... }`. Evaluates to `nil`.
    While {
        condition: Box<Expr>,
        invariant: Option<Box<Expr>>,
        body: Box<Expr>,
    },
    Break,
    Continue,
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

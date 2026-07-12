//! Abstract syntax tree for Aura.

#[derive(Debug, Clone)]
pub enum Expr {
    Number(f64),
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
    Grouping(Box<Expr>),
}

#[derive(Debug, Clone)]
pub enum Stmt {
    /// `print <expr>`
    Print(Expr),
    /// `name = <expr>`
    Assign { name: String, value: Expr },
    /// A bare expression used as a statement.
    Expression(Expr),
}

#[derive(Debug, Clone, Copy)]
pub enum UnaryOp {
    Negate, // -x
    Not,    // !x
}

#[derive(Debug, Clone, Copy)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

//! Token definitions for the Aura language.

#[derive(Debug, Clone, PartialEq)]
pub enum Token {
    // Literals
    Number(f64),
    Str(String),
    Ident(String),

    // Keywords
    True,
    False,
    Nil,
    Print,

    // Operators
    Plus,
    Minus,
    Star,
    Slash,
    Assign, // =
    EqEq,   // ==
    BangEq, // !=
    Bang,   // !
    Less,
    LessEq,
    Greater,
    GreaterEq,

    // Grouping
    LParen,
    RParen,

    // Structural
    Newline,
    Eof,
}

//! Token definitions for the Aura language.

#[derive(Debug, Clone, PartialEq)]
pub enum Token {
    // Literals
    Int(i64),
    Float(f64),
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
    Slash,      // /  (true division)
    SlashSlash, // // (floor division)
    Assign,     // =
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

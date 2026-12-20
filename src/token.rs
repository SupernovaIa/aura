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
    Let,
    Var,
    If,
    Else,
    While,
    Invariant,
    Break,
    Continue,
    And,
    Or,
    Not,
    Fn,
    Return,

    // Operators
    Plus,
    Minus,
    Star,
    Slash,      // /  (true division)
    SlashSlash, // // (floor division)
    Assign,     // =
    EqEq,       // ==
    BangEq,     // !=
    Less,
    LessEq,
    Greater,
    GreaterEq,
    Arrow, // ->
    Colon, // :
    Comma, // ,

    // Grouping
    LParen,
    RParen,
    LBrace,
    RBrace,

    // Structural
    Newline,
    Eof,
}

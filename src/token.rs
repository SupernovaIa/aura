//! Token definitions for the Aura language.

use crate::diagnostic::Span;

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
    Assert,
    Let,
    Var,
    If,
    Else,
    While,
    For,
    In,
    Forall,
    Exists,
    Invariant,
    Break,
    Continue,
    And,
    Or,
    Not,
    Fn,
    Struct,
    Predicate,
    Return,
    Requires,
    Ensures,

    // Operators
    Plus,
    Minus,
    Star,
    Slash,      // /  (true division)
    SlashSlash, // // (floor division)
    Percent,    // %  (remainder)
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
    Dot,   // .
    DotDot, // ..
    Question, // ?

    // Grouping
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,

    // Structural
    Newline,
    Eof,
}

/// A `#` comment, kept by the lexer for the formatter (D18). `own_line` is
/// true when nothing but whitespace comes before it on its line.
#[derive(Debug, Clone)]
pub struct Comment {
    pub text: String,
    pub span: Span,
    pub own_line: bool,
}

/// A token and where it is in the source.
#[derive(Debug, Clone)]
pub struct Spanned {
    pub token: Token,
    pub span: Span,
}

impl Token {
    /// How a token is named in error messages: "`}`", "end of line".
    pub fn describe(&self) -> String {
        let symbol = match self {
            Token::Int(n) => return format!("the number `{}`", n),
            Token::Float(x) => return format!("the number `{}`", x),
            Token::Str(_) => return "a string".to_string(),
            Token::Ident(name) => return format!("the name `{}`", name),
            Token::Newline => return "end of line".to_string(),
            Token::Eof => return "end of input".to_string(),
            Token::True => "true",
            Token::False => "false",
            Token::Nil => "nil",
            Token::Print => "print",
            Token::Assert => "assert",
            Token::Let => "let",
            Token::Var => "var",
            Token::If => "if",
            Token::Else => "else",
            Token::While => "while",
            Token::For => "for",
            Token::In => "in",
            Token::Forall => "forall",
            Token::Exists => "exists",
            Token::Invariant => "invariant",
            Token::Break => "break",
            Token::Continue => "continue",
            Token::And => "and",
            Token::Or => "or",
            Token::Not => "not",
            Token::Fn => "fn",
            Token::Struct => "struct",
            Token::Predicate => "predicate",
            Token::Return => "return",
            Token::Requires => "requires",
            Token::Ensures => "ensures",
            Token::Plus => "+",
            Token::Minus => "-",
            Token::Star => "*",
            Token::Slash => "/",
            Token::SlashSlash => "//",
            Token::Percent => "%",
            Token::Assign => "=",
            Token::EqEq => "==",
            Token::BangEq => "!=",
            Token::Less => "<",
            Token::LessEq => "<=",
            Token::Greater => ">",
            Token::GreaterEq => ">=",
            Token::Arrow => "->",
            Token::Colon => ":",
            Token::Comma => ",",
            Token::LParen => "(",
            Token::RParen => ")",
            Token::LBrace => "{",
            Token::RBrace => "}",
            Token::LBracket => "[",
            Token::RBracket => "]",
            Token::Dot => ".",
            Token::DotDot => "..",
            Token::Question => "?",
        };
        format!("`{}`", symbol)
    }
}

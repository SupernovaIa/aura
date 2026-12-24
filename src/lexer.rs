//! The lexer turns raw source text into a stream of tokens, each with the
//! span it covers (D18).

use crate::diagnostic::{Code, Diagnostic, Pos, Span};
use crate::token::{Comment, Spanned, Token};

pub struct Lexer {
    chars: Vec<char>,
    pos: usize,
    line: usize,
    column: usize,
    comments: Vec<Comment>,
}

impl Lexer {
    pub fn new(source: &str) -> Self {
        Lexer {
            chars: source.chars().collect(),
            pos: 0,
            line: 1,
            column: 1,
            comments: Vec::new(),
        }
    }

    /// Like `tokenize`, also returning the comments, for the formatter.
    pub fn tokenize_with_comments(mut self) -> Result<(Vec<Spanned>, Vec<Comment>), Diagnostic> {
        let tokens = self.tokenize()?;
        Ok((tokens, self.comments))
    }

    /// Scan the whole source and return the list of tokens (ending in `Eof`).
    pub fn tokenize(&mut self) -> Result<Vec<Spanned>, Diagnostic> {
        let mut tokens: Vec<Spanned> = Vec::new();

        while let Some(c) = self.peek() {
            let start = self.here();
            let token = match c {
                // Skip horizontal whitespace.
                ' ' | '\t' | '\r' => {
                    self.advance();
                    continue;
                }
                // Newlines are meaningful: they separate statements.
                '\n' => {
                    self.advance();
                    // Collapse runs of blank lines into a single Newline token.
                    if matches!(
                        tokens.last().map(|t| &t.token),
                        Some(Token::Newline) | None
                    ) {
                        continue;
                    }
                    Token::Newline
                }
                // Comments run to the end of the line. The parser never sees
                // them; the formatter gets them from `tokenize_with_comments`.
                '#' => {
                    let begin = self.pos;
                    while self.peek().is_some_and(|c| c != '\n') {
                        self.advance();
                    }
                    let text: String = self.chars[begin..self.pos].iter().collect();
                    let own_line = !tokens.last().is_some_and(|last| {
                        last.token != Token::Newline && last.span.end.line == start.line
                    });
                    self.comments.push(Comment {
                        text: text.trim_end().to_string(),
                        span: self.since(start),
                        own_line,
                    });
                    continue;
                }
                '+' => self.single(Token::Plus),
                '-' => self.pair('>', Token::Arrow, Token::Minus),
                ':' => self.single(Token::Colon),
                ',' => self.single(Token::Comma),
                '[' => self.single(Token::LBracket),
                ']' => self.single(Token::RBracket),
                '.' if self.peek_next() == Some('.') => {
                    self.advance();
                    self.single(Token::DotDot)
                }
                '*' => self.single(Token::Star),
                '%' => self.single(Token::Percent),
                '/' => self.pair('/', Token::SlashSlash, Token::Slash),
                '(' => self.single(Token::LParen),
                ')' => self.single(Token::RParen),
                '{' => self.single(Token::LBrace),
                '}' => self.single(Token::RBrace),
                '=' => self.pair('=', Token::EqEq, Token::Assign),
                '<' => self.pair('=', Token::LessEq, Token::Less),
                '>' => self.pair('=', Token::GreaterEq, Token::Greater),
                '!' => {
                    self.advance();
                    if self.peek() == Some('=') {
                        self.advance();
                        Token::BangEq
                    } else {
                        // D15: negation is the word `not`; only `!=` uses `!`.
                        return Err(Diagnostic::new(Code::E102, self.since(start), "Unexpected '!'")
                            .with_help("use `not` to negate; `!` only appears in `!=`"));
                    }
                }
                '"' => self.string(start)?,
                c if c.is_ascii_digit() => self.number(),
                c if c.is_alphabetic() || c == '_' => self.identifier(),
                other => {
                    self.advance();
                    let error = Diagnostic::new(
                        Code::E101,
                        self.since(start),
                        format!("Unexpected character '{}'", other),
                    );
                    return Err(match other {
                        '.' => error.with_help("there are no methods: `xs = xs + [item]` adds to a list and `len(xs)` counts its items"),
                        _ => error,
                    });
                }
            };
            tokens.push(Spanned {
                token,
                span: self.since(start),
            });
        }

        let end = self.here();
        tokens.push(Spanned {
            token: Token::Eof,
            span: Span { start: end, end },
        });
        Ok(tokens)
    }

    fn single(&mut self, token: Token) -> Token {
        self.advance();
        token
    }

    /// A one-character token, or a two-character one if `next` follows.
    fn pair(&mut self, next: char, two: Token, one: Token) -> Token {
        self.advance();
        if self.peek() == Some(next) {
            self.advance();
            two
        } else {
            one
        }
    }

    fn string(&mut self, start: Pos) -> Result<Token, Diagnostic> {
        self.advance(); // consume opening quote
        let mut value = String::new();
        loop {
            match self.peek() {
                Some('"') => {
                    self.advance(); // consume closing quote
                    return Ok(Token::Str(value));
                }
                Some('\\') => {
                    self.advance();
                    match self.peek() {
                        Some('n') => value.push('\n'),
                        Some('t') => value.push('\t'),
                        Some('"') => value.push('"'),
                        Some('\\') => value.push('\\'),
                        Some(other) => value.push(other),
                        None => break,
                    }
                    self.advance();
                }
                Some(c) => {
                    value.push(c);
                    self.advance();
                }
                None => break,
            }
        }
        // Point at the opening quote: that is where the string begins.
        let quote = Span {
            start,
            end: Pos {
                line: start.line,
                column: start.column + 1,
            },
        };
        Err(Diagnostic::new(Code::E103, quote, "Unterminated string")
            .with_help("close it with a `\"`"))
    }

    fn number(&mut self) -> Token {
        let start = self.pos;
        let mut is_float = false;

        while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
            self.advance();
        }
        // Optional fractional part: a '.' followed by at least one digit.
        if self.peek() == Some('.') && matches!(self.peek_next(), Some(c) if c.is_ascii_digit()) {
            is_float = true;
            self.advance(); // consume '.'
            while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                self.advance();
            }
        }
        // Optional exponent: e / E, an optional sign, then digits.
        if matches!(self.peek(), Some('e' | 'E')) {
            let sign_offset = matches!(self.peek_next(), Some('+' | '-')) as usize;
            let digit_after = self.chars.get(self.pos + 1 + sign_offset);
            if matches!(digit_after, Some(c) if c.is_ascii_digit()) {
                is_float = true;
                self.advance(); // consume 'e'/'E'
                if matches!(self.peek(), Some('+' | '-')) {
                    self.advance(); // consume sign
                }
                while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                    self.advance();
                }
            }
        }

        let text: String = self.chars[start..self.pos].iter().collect();
        if is_float {
            Token::Float(text.parse().unwrap())
        } else {
            // A literal too large for i64 is treated as a float, matching D9's
            // "checked overflow" spirit without rejecting the literal outright.
            match text.parse::<i64>() {
                Ok(n) => Token::Int(n),
                Err(_) => Token::Float(text.parse().unwrap()),
            }
        }
    }

    fn identifier(&mut self) -> Token {
        let start = self.pos;
        while matches!(self.peek(), Some(c) if c.is_alphanumeric() || c == '_') {
            self.advance();
        }
        let text: String = self.chars[start..self.pos].iter().collect();
        match text.as_str() {
            "true" => Token::True,
            "false" => Token::False,
            "nil" => Token::Nil,
            "print" => Token::Print,
            "assert" => Token::Assert,
            "let" => Token::Let,
            "var" => Token::Var,
            "if" => Token::If,
            "else" => Token::Else,
            "while" => Token::While,
            "for" => Token::For,
            "in" => Token::In,
            "forall" => Token::Forall,
            "exists" => Token::Exists,
            "invariant" => Token::Invariant,
            "break" => Token::Break,
            "continue" => Token::Continue,
            "and" => Token::And,
            "or" => Token::Or,
            "not" => Token::Not,
            "fn" => Token::Fn,
            "return" => Token::Return,
            "requires" => Token::Requires,
            "ensures" => Token::Ensures,
            _ => Token::Ident(text),
        }
    }

    fn here(&self) -> Pos {
        Pos {
            line: self.line,
            column: self.column,
        }
    }

    fn since(&self, start: Pos) -> Span {
        Span {
            start,
            end: self.here(),
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn peek_next(&self) -> Option<char> {
        self.chars.get(self.pos + 1).copied()
    }

    fn advance(&mut self) {
        if self.peek() == Some('\n') {
            self.line += 1;
            self.column = 1;
        } else {
            self.column += 1;
        }
        self.pos += 1;
    }
}

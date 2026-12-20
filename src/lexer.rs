//! The lexer turns raw source text into a stream of tokens.

use crate::token::Token;

pub struct Lexer {
    chars: Vec<char>,
    pos: usize,
    line: usize,
}

impl Lexer {
    pub fn new(source: &str) -> Self {
        Lexer {
            chars: source.chars().collect(),
            pos: 0,
            line: 1,
        }
    }

    /// Scan the whole source and return the list of tokens (ending in `Eof`).
    pub fn tokenize(&mut self) -> Result<Vec<Token>, String> {
        let mut tokens = Vec::new();

        while let Some(c) = self.peek() {
            match c {
                // Skip horizontal whitespace.
                ' ' | '\t' | '\r' => {
                    self.advance();
                }
                // Newlines are meaningful: they separate statements.
                '\n' => {
                    self.advance();
                    self.line += 1;
                    // Collapse runs of blank lines into a single Newline token.
                    if !matches!(tokens.last(), Some(Token::Newline) | None) {
                        tokens.push(Token::Newline);
                    }
                }
                // Comments run to the end of the line.
                '#' => {
                    while let Some(c) = self.peek() {
                        if c == '\n' {
                            break;
                        }
                        self.advance();
                    }
                }
                '+' => {
                    self.advance();
                    tokens.push(Token::Plus);
                }
                '-' => {
                    self.advance();
                    if self.peek() == Some('>') {
                        self.advance();
                        tokens.push(Token::Arrow);
                    } else {
                        tokens.push(Token::Minus);
                    }
                }
                ':' => {
                    self.advance();
                    tokens.push(Token::Colon);
                }
                ',' => {
                    self.advance();
                    tokens.push(Token::Comma);
                }
                '*' => {
                    self.advance();
                    tokens.push(Token::Star);
                }
                '/' => {
                    self.advance();
                    if self.peek() == Some('/') {
                        self.advance();
                        tokens.push(Token::SlashSlash);
                    } else {
                        tokens.push(Token::Slash);
                    }
                }
                '(' => {
                    self.advance();
                    tokens.push(Token::LParen);
                }
                ')' => {
                    self.advance();
                    tokens.push(Token::RParen);
                }
                '{' => {
                    self.advance();
                    tokens.push(Token::LBrace);
                }
                '}' => {
                    self.advance();
                    tokens.push(Token::RBrace);
                }
                '=' => {
                    self.advance();
                    if self.peek() == Some('=') {
                        self.advance();
                        tokens.push(Token::EqEq);
                    } else {
                        tokens.push(Token::Assign);
                    }
                }
                '!' => {
                    self.advance();
                    if self.peek() == Some('=') {
                        self.advance();
                        tokens.push(Token::BangEq);
                    } else {
                        // D15: negation is the word `not`; only `!=` uses `!`.
                        return Err(format!(
                            "Unexpected '!' on line {}: use `not` to negate",
                            self.line
                        ));
                    }
                }
                '<' => {
                    self.advance();
                    if self.peek() == Some('=') {
                        self.advance();
                        tokens.push(Token::LessEq);
                    } else {
                        tokens.push(Token::Less);
                    }
                }
                '>' => {
                    self.advance();
                    if self.peek() == Some('=') {
                        self.advance();
                        tokens.push(Token::GreaterEq);
                    } else {
                        tokens.push(Token::Greater);
                    }
                }
                '"' => tokens.push(self.string()?),
                c if c.is_ascii_digit() => tokens.push(self.number()),
                c if c.is_alphabetic() || c == '_' => tokens.push(self.identifier()),
                other => {
                    return Err(format!(
                        "Unexpected character '{}' on line {}",
                        other, self.line
                    ));
                }
            }
        }

        tokens.push(Token::Eof);
        Ok(tokens)
    }

    fn string(&mut self) -> Result<Token, String> {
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
                        None => return Err("Unterminated string".to_string()),
                    }
                    self.advance();
                }
                Some(c) => {
                    if c == '\n' {
                        self.line += 1;
                    }
                    value.push(c);
                    self.advance();
                }
                None => return Err(format!("Unterminated string on line {}", self.line)),
            }
        }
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
            "let" => Token::Let,
            "var" => Token::Var,
            "if" => Token::If,
            "else" => Token::Else,
            "while" => Token::While,
            "invariant" => Token::Invariant,
            "break" => Token::Break,
            "continue" => Token::Continue,
            "and" => Token::And,
            "or" => Token::Or,
            "not" => Token::Not,
            "fn" => Token::Fn,
            "return" => Token::Return,
            _ => Token::Ident(text),
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn peek_next(&self) -> Option<char> {
        self.chars.get(self.pos + 1).copied()
    }

    fn advance(&mut self) {
        self.pos += 1;
    }
}

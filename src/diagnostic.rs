//! Diagnostics (D18): every error carries a stable code, a span and an
//! optional hint, and prints either for people or as JSON for agents.

use std::fmt::{self, Write};

/// A position in the source. Both line and column count from 1; a column
/// counts characters, not bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Pos {
    pub line: usize,
    pub column: usize,
}

impl Default for Pos {
    fn default() -> Self {
        Pos { line: 1, column: 1 }
    }
}

/// Where something is in the source: `end` is the position just past its
/// last character.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub start: Pos,
    pub end: Pos,
}

/// Compact, and easy to strip when comparing two ASTs whatever their
/// layout (the formatter does): `@1:9-1:16`.
impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "@{}:{}-{}:{}",
            self.start.line, self.start.column, self.end.line, self.end.column
        )
    }
}

impl Span {
    /// From the start of `self` to the end of `other`.
    pub fn to(self, other: Span) -> Span {
        Span {
            start: self.start,
            end: other.end,
        }
    }
}

/// Every error Aura can report. A code never changes meaning and is never
/// reused; each one is explained in `docs/errors.md` (a test checks it).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Code {
    // Syntax: the lexer and the parser.
    E101,
    E102,
    E103,
    E104,
    E105,
    E106,
    E107,
    E108,
    E109,
    E110,
    E111,
    // Types: the checker.
    E201,
    E202,
    E203,
    E204,
    E205,
    E206,
    E207,
    E208,
    E209,
    E210,
    E211,
    E212,
    E213,
    E214,
    E215,
    E216,
    E217,
    E218,
    E219,
    E220,
    E221,
    E222,
    E223,
    E224,
    E225,
    E226,
    E227,
    // Runtime: the interpreter.
    E300,
    E301,
    E302,
    E303,
    E304,
    E305,
    E306,
    E307,
    E308,
    E309,
    // Contracts: the checker, the verifier and the interpreter.
    E401,
    E402,
    E403,
    E404,
    E405,
    E406,
    E407,
    E408,
    E409,
    E410,
    E411,
}

impl Code {
    #[cfg(test)]
    pub const ALL: &[Code] = &[
        Code::E101,
        Code::E102,
        Code::E103,
        Code::E104,
        Code::E105,
        Code::E106,
        Code::E107,
        Code::E108,
        Code::E109,
        Code::E110,
        Code::E111,
        Code::E201,
        Code::E202,
        Code::E203,
        Code::E204,
        Code::E205,
        Code::E206,
        Code::E207,
        Code::E208,
        Code::E209,
        Code::E210,
        Code::E211,
        Code::E212,
        Code::E213,
        Code::E214,
        Code::E215,
        Code::E216,
        Code::E217,
        Code::E218,
        Code::E219,
        Code::E220,
        Code::E221,
        Code::E222,
        Code::E223,
        Code::E224,
        Code::E225,
        Code::E226,
        Code::E227,
        Code::E300,
        Code::E301,
        Code::E302,
        Code::E303,
        Code::E304,
        Code::E305,
        Code::E306,
        Code::E307,
        Code::E308,
        Code::E309,
        Code::E401,
        Code::E402,
        Code::E403,
        Code::E404,
        Code::E405,
        Code::E406,
        Code::E407,
        Code::E408,
        Code::E409,
        Code::E410,
        Code::E411,
    ];

    /// The code as written: `E203`.
    pub fn as_str(self) -> String {
        format!("{:?}", self)
    }

    /// The stage that reports it, from the first digit.
    pub fn stage(self) -> &'static str {
        match self.as_str().as_bytes()[1] {
            b'1' => "syntax",
            b'2' => "types",
            b'4' => "contracts",
            _ => "runtime",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Diagnostic {
    pub code: Code,
    pub span: Span,
    pub message: String,
    pub help: Option<String>,
}

impl Diagnostic {
    pub fn new(code: Code, span: Span, message: impl Into<String>) -> Self {
        Diagnostic {
            code,
            span,
            message: message.into(),
            help: None,
        }
    }

    pub fn with_help(mut self, help: impl Into<String>) -> Self {
        self.help = Some(help.into());
        self
    }

    pub fn with_optional_help(self, help: Option<impl Into<String>>) -> Self {
        match help {
            Some(help) => self.with_help(help),
            None => self,
        }
    }
}

/// Diagnostics for people, in Rust's style: the code and message, where it
/// is, the source line with the span marked, and the hint.
pub fn render(diagnostics: &[Diagnostic], file: &str, source: &str) -> String {
    let lines: Vec<&str> = source.lines().collect();
    let mut out = String::new();
    for (i, diagnostic) in diagnostics.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        let Span { start, end } = diagnostic.span;
        let text = lines.get(start.line - 1).copied().unwrap_or("");
        let gutter = " ".repeat(start.line.to_string().len());

        // Keep the source's tabs in the padding so the marks line up.
        let padding: String = text
            .chars()
            .take(start.column - 1)
            .map(|c| if c == '\t' { '\t' } else { ' ' })
            .collect();
        let last_column = if end.line == start.line {
            end.column
        } else {
            text.chars().count() + 1
        };
        let marks = "^".repeat(last_column.saturating_sub(start.column).max(1));

        let _ = writeln!(
            out,
            "error[{}]: {}",
            diagnostic.code.as_str(),
            diagnostic.message
        );
        let _ = writeln!(out, "{}--> {}:{}:{}", gutter, file, start.line, start.column);
        let _ = writeln!(out, "{} |", gutter);
        let _ = writeln!(out, "{} | {}", start.line, text);
        let _ = writeln!(out, "{} | {}{}", gutter, padding, marks);
        if let Some(help) = &diagnostic.help {
            let _ = writeln!(out, "{} = help: {}", gutter, help);
        }
    }
    out
}

/// Diagnostics for agents: one JSON document (D18).
pub fn to_json(diagnostics: &[Diagnostic], file: &str) -> String {
    let items: Vec<String> = diagnostics
        .iter()
        .map(|d| {
            let help = match &d.help {
                Some(help) => json_string(help),
                None => "null".to_string(),
            };
            format!(
                "{{\"code\":{},\"severity\":\"error\",\"stage\":\"{}\",\"message\":{},\"help\":{},\"file\":{},\"start\":{},\"end\":{}}}",
                json_string(&d.code.as_str()),
                d.code.stage(),
                json_string(&d.message),
                help,
                json_string(file),
                json_pos(d.span.start),
                json_pos(d.span.end)
            )
        })
        .collect();
    format!("{{\"diagnostics\":[{}]}}", items.join(","))
}

fn json_pos(pos: Pos) -> String {
    format!("{{\"line\":{},\"column\":{}}}", pos.line, pos.column)
}

fn json_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

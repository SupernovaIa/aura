//! `aura fmt` (D18): one layout for all Aura code, with no style options.
//!
//! The formatter prints the AST back out and puts the comments, which the
//! lexer keeps aside, back where they were. Numbers and strings are copied
//! from the source as written. Before returning, it parses its own output
//! and checks that the program and its comments are unchanged.
//!
//! Layout rules:
//! - 2-space indentation, spaces around binary operators, `{` on the line of
//!   its construct, `} else {` on one line.
//! - A block with a single simple item (no block, `if` or `while` inside)
//!   stays on one line if it fits: `if x < lo { return lo }`. Function bodies
//!   and blocks with several items always take several lines.
//! - Each clause of a contract or a loop (`invariant`) goes on its own line,
//!   one level in, and the body's `{` on the line after the last one.
//! - A signature, a call or a list stays on one line if it fits in 100 characters;
//!   otherwise one element per line with a trailing comma. A list with a
//!   comment inside is always split.
//! - A condition that doesn't fit takes one line per side of its `and`s or
//!   its `or`s, which go at the start of each line, one level in. A `forall` or an
//!   `exists` that doesn't fit has its condition below, one level in.
//! - Each field of a struct's declaration goes on its own line, without commas.
//! - At most one blank line in a row, never at the start or end of a block,
//!   and always one around each function and each struct.
//! - A trailing comment is kept on its line. Trailing comments on
//!   consecutive lines line up, two spaces after the longest line's code.

use crate::ast::{
    BinaryOp, Expr, ExprKind, FieldName, Function, Header, LogicalOp, Param, Step, Struct, Type, UnaryOp,
};
use crate::diagnostic::{Diagnostic, Pos, Span};
use crate::lexer::Lexer;
use crate::parser::Parser;
use crate::token::Comment;

const WIDTH: usize = 100;
const INDENT: &str = "  ";

/// Marks where a trailing comment starts in a line, until `align` decides
/// its column.
const TRAILING: char = '\u{1}';

pub enum FormatError {
    /// The source doesn't parse: it is left as it is.
    Syntax(Diagnostic),
    /// The formatter would have changed the program: a bug in Aura.
    Internal(String),
}

/// Format a whole program.
pub fn format(source: &str) -> Result<String, FormatError> {
    let (items, comments) = parse(source).map_err(FormatError::Syntax)?;
    let mut formatter = Formatter {
        chars: source.chars().collect(),
        line_starts: line_starts(source),
        lines: source.lines().map(str::to_string).collect(),
        comments,
        next: 0,
    };
    let output = align(&formatter.items(&items, 0, None));
    let output = output.trim_end_matches('\n');
    let output = if output.is_empty() {
        String::new()
    } else {
        format!("{}\n", output)
    };

    // Safety net: the formatted program must be the same program.
    let Ok((new_items, new_comments)) = parse(&output) else {
        return Err(FormatError::Internal("the formatted code doesn't parse".into()));
    };
    if shape(&items) != shape(&new_items) {
        return Err(FormatError::Internal("formatting would change the program".into()));
    }
    let texts = |comments: &[Comment]| -> Vec<String> {
        comments.iter().map(|c| c.text.clone()).collect()
    };
    if texts(&formatter.comments) != texts(&new_comments) {
        return Err(FormatError::Internal("formatting would lose or move a comment".into()));
    }
    Ok(output)
}

/// Line up the trailing comments of each run of consecutive lines that have
/// one, two spaces after the longest code among them.
fn align(text: &str) -> String {
    let lines: Vec<&str> = text.split('\n').collect();
    let mut out = Vec::with_capacity(lines.len());
    let mut i = 0;
    while i < lines.len() {
        if !lines[i].contains(TRAILING) {
            out.push(lines[i].to_string());
            i += 1;
            continue;
        }
        let run_end = (i..lines.len())
            .find(|&j| !lines[j].contains(TRAILING))
            .unwrap_or(lines.len());
        let run: Vec<(&str, &str)> = lines[i..run_end]
            .iter()
            .map(|line| line.split_once(TRAILING).expect("the run has comments"))
            .collect();
        let column = run.iter().map(|(code, _)| width(code)).max().unwrap_or(0) + 2;
        for (code, comment) in run {
            out.push(format!("{}{}{}", code, " ".repeat(column - width(code)), comment));
        }
        i = run_end;
    }
    out.join("\n")
}

fn parse(source: &str) -> Result<(Vec<Expr>, Vec<Comment>), Diagnostic> {
    let (tokens, comments) = Lexer::new(source).tokenize_with_comments()?;
    let items = Parser::new(tokens).parse()?;
    Ok((items, comments))
}

/// The AST without its positions, to compare two layouts of one program.
/// Spans print as `@line:col-line:col` (see `Span`'s `Debug`).
pub fn shape(items: &[Expr]) -> String {
    // A struct or a predicate shows only its name, so what it has goes apart.
    let declared: Vec<String> = items
        .iter()
        .filter_map(|item| match item.kind {
            ExprKind::Struct(ty) => Some(format!("{:?}", ty.fields())),
            ExprKind::Predicate(predicate) => Some(format!("{:?}", predicate.declared)),
            _ => None,
        })
        .collect();
    let debug = format!("{:?} {}", items, declared.join(" "));
    let mut out = String::with_capacity(debug.len());
    let mut chars = debug.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '@' {
            while chars
                .peek()
                .is_some_and(|c| c.is_ascii_digit() || *c == ':' || *c == '-')
            {
                chars.next();
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn line_starts(source: &str) -> Vec<usize> {
    let mut starts = vec![0];
    for (i, c) in source.chars().enumerate() {
        if c == '\n' {
            starts.push(i + 1);
        }
    }
    starts
}

fn width(text: &str) -> usize {
    text.chars().count()
}

/// The column after writing `text` from column `col`.
fn advance(col: usize, text: &str) -> usize {
    match text.rfind('\n') {
        Some(i) => width(&text[i + 1..]),
        None => col + width(text),
    }
}

fn indent(level: usize) -> String {
    INDENT.repeat(level)
}

/// Whether an expression holds a block, `if`, `while` or function, which
/// keeps the block around it from staying on one line.
fn has_construct(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(_)
        | ExprKind::If { .. }
        | ExprKind::While { .. }
        | ExprKind::For { .. }
        | ExprKind::Struct(_)
        | ExprKind::Predicate(_)
        | ExprKind::Function(_) => true,
        ExprKind::Unary { right, .. } => has_construct(right),
        ExprKind::Binary { left, right, .. } | ExprKind::Logical { left, right, .. } => {
            has_construct(left) || has_construct(right)
        }
        ExprKind::Grouping(inner) | ExprKind::Print(inner) | ExprKind::Assert(inner) => has_construct(inner),
        ExprKind::Declare { value, .. } | ExprKind::Assign { value, .. } => has_construct(value),
        ExprKind::Return(value) => value.as_deref().is_some_and(has_construct),
        ExprKind::Call { args: parts, .. }
        | ExprKind::Holds { args: parts, .. }
        | ExprKind::List { items: parts, .. } => parts.iter().any(has_construct),
        ExprKind::Map { pairs, .. } => {
            pairs.iter().any(|(key, value)| has_construct(key) || has_construct(value))
        }
        ExprKind::Index { list, index } => has_construct(list) || has_construct(index),
        ExprKind::Slice { list, start, end } => {
            [list, start, end].into_iter().any(|part| has_construct(part))
        }
        ExprKind::AssignItem { path, value, .. } => {
            let mut indexes = path.iter().filter_map(|step| match step {
                Step::Index(index) => Some(index),
                Step::Field(_) => None,
            });
            indexes.any(has_construct) || has_construct(value)
        }
        ExprKind::Field { value, .. } | ExprKind::SortBy { list: value, .. } => has_construct(value),
        ExprKind::New { fields, .. } => fields.iter().any(|(_, value)| has_construct(value)),
        _ => false,
    }
}

pub fn binary_symbol(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Div => "/",
        BinaryOp::FloorDiv => "//",
        BinaryOp::Mod => "%",
        BinaryOp::Equal => "==",
        BinaryOp::NotEqual => "!=",
        BinaryOp::Less => "<",
        BinaryOp::LessEqual => "<=",
        BinaryOp::Greater => ">",
        BinaryOp::GreaterEqual => ">=",
        BinaryOp::In => "in",
    }
}

pub fn logical_symbol(op: LogicalOp) -> &'static str {
    match op {
        LogicalOp::And => "and",
        LogicalOp::Or => "or",
    }
}

/// `let name: Type = `, up to the value.
fn declaration(name: &str, mutable: bool, annotation: Option<Type>) -> String {
    let keyword = if mutable { "var" } else { "let" };
    match annotation {
        Some(ty) => format!("{} {}: {} = ", keyword, name, ty.name()),
        None => format!("{} {} = ", keyword, name),
    }
}

/// `for x in `, up to what it goes through.
fn opening(keyword: &str, header: &Header) -> String {
    match &header.second {
        Some(second) => format!("{} {}, {} in ", keyword, header.first, second),
        None => format!("{} {} in ", keyword, header.first),
    }
}

fn quantifier(all: bool) -> &'static str {
    if all { "forall" } else { "exists" }
}

/// The level of a condition before a `{`. If it takes several lines, they go
/// further in than the block, to tell them apart.
fn inside(condition: &Expr, level: usize) -> usize {
    match &condition.kind {
        ExprKind::Logical { .. } => level + 1,
        ExprKind::Grouping(inner) | ExprKind::Unary { right: inner, .. } => inside(inner, level),
        _ => level,
    }
}

/// The name of the function or the predicate that is given something.
fn called(expr: &Expr) -> &str {
    match &expr.kind {
        ExprKind::Call { name, .. } => name,
        ExprKind::Holds { predicate, .. } => &predicate.name,
        _ => unreachable!("only those are called"),
    }
}

struct Formatter {
    chars: Vec<char>,
    line_starts: Vec<usize>,
    lines: Vec<String>,
    comments: Vec<Comment>,
    /// The first comment not written yet. Comments are written in order.
    next: usize,
}

impl Formatter {
    // --- Comments and blank lines ---

    fn next_comment(&self) -> Option<&Comment> {
        self.comments.get(self.next)
    }

    /// The comment at the end of source line `line`, if it is the next one,
    /// ready to append (`align` places it later).
    fn trailing(&mut self, line: usize) -> String {
        match self.next_comment() {
            Some(c) if !c.own_line && c.span.start.line == line => {
                let text = format!("{}{}", TRAILING, c.text);
                self.next += 1;
                text
            }
            _ => String::new(),
        }
    }

    /// Every comment before `pos`, each on its own line.
    fn comments_before(&mut self, pos: Pos, level: usize) -> String {
        let mut out = String::new();
        while let Some(c) = self.next_comment() {
            if c.span.start >= pos {
                break;
            }
            out.push_str(&format!("{}{}\n", indent(level), c.text));
            self.next += 1;
        }
        out
    }

    /// Whether a comment sits inside `span`, which keeps it from being
    /// joined onto one line.
    fn comment_in(&self, span: Span) -> bool {
        self.comments[self.next..]
            .iter()
            .any(|c| c.span.start > span.start && c.span.start < span.end)
    }

    /// Whether the source has a blank line strictly between two lines.
    fn blank_between(&self, after: usize, before: usize) -> bool {
        (after + 1..before).any(|line| {
            self.lines
                .get(line - 1)
                .is_some_and(|text| text.trim().is_empty())
        })
    }

    fn text(&self, span: Span) -> String {
        let offset = |pos: Pos| self.line_starts[pos.line - 1] + pos.column - 1;
        self.chars[offset(span.start)..offset(span.end)]
            .iter()
            .collect()
    }

    // --- Items ---

    /// The items of a block (or the file, when `end` is `None`), one per
    /// line at `level`, with their comments and blank lines.
    fn items(&mut self, items: &[Expr], level: usize, end: Option<Pos>) -> String {
        let mut out = String::new();
        let mut last_line: Option<usize> = None;
        let mut after_function = false;

        // Separates two elements: a blank line if the source had one, or
        // always around a function, a struct or a predicate.
        let gap = |out: &mut String, this: &Self, last: Option<usize>, next: usize, force: bool| {
            if let Some(last) = last
                && (force || this.blank_between(last, next))
            {
                out.push('\n');
            }
        };

        for item in items {
            let is_function = matches!(
                item.kind,
                ExprKind::Function(_) | ExprKind::Struct(_) | ExprKind::Predicate(_)
            );
            let mut force = is_function || after_function;
            while let Some(c) = self.next_comment() {
                if c.span.start >= item.span.start {
                    break;
                }
                let (line, text) = (c.span.start.line, c.text.clone());
                gap(&mut out, self, last_line, line, force);
                force = false;
                out.push_str(&format!("{}{}\n", indent(level), text));
                last_line = Some(line);
                self.next += 1;
            }
            gap(&mut out, self, last_line, item.span.start.line, force);
            let text = self.expr(item, level, level * INDENT.len());
            let trailing = self.trailing(item.span.end.line);
            out.push_str(&format!("{}{}{}\n", indent(level), text, trailing));
            last_line = Some(item.span.end.line);
            after_function = is_function;
        }

        // Comments after the last item, up to the end of the block.
        while let Some(c) = self.next_comment() {
            if end.is_some_and(|end| c.span.start >= end) {
                break;
            }
            let (line, text) = (c.span.start.line, c.text.clone());
            gap(&mut out, self, last_line, line, after_function);
            after_function = false;
            out.push_str(&format!("{}{}\n", indent(level), text));
            last_line = Some(line);
            self.next += 1;
        }
        out
    }

    // --- Expressions ---

    /// An expression starting at column `col`, inside a block at `level`.
    /// Its first line continues the current one; later lines carry their
    /// own indentation.
    fn expr(&mut self, expr: &Expr, level: usize, col: usize) -> String {
        match &expr.kind {
            ExprKind::Block(_)
            | ExprKind::If { .. }
            | ExprKind::While { .. }
            | ExprKind::For { .. }
            | ExprKind::List { .. }
            | ExprKind::Map { .. }
            | ExprKind::New { .. }
            | ExprKind::Holds { .. }
            | ExprKind::Call { .. } => {
                if let Some(flat) = self.flat(expr)
                    && col + width(&flat) <= WIDTH
                {
                    return flat;
                }
                self.expanded(expr, level, col)
            }
            ExprKind::Function(function) => self.function(function, expr.span),
            ExprKind::Struct(ty) => self.declared(ty, expr.span),
            ExprKind::Predicate(predicate) => {
                let (params, body) = predicate.declared.get().expect("the parser has read it");
                let start = format!("predicate {}", predicate.name);
                let close = body.span.start;
                let signature = self.signature(&start, params, "", expr.span.start, close);
                self.with_clauses(signature, close.line, &[], body, 0)
            }
            ExprKind::Field { value, field } => {
                format!("{}.{}", self.expr(value, level, col), field.name)
            }
            ExprKind::SortBy { list, field } => match self.fitting(expr, col) {
                Some(flat) => flat,
                None => {
                    let elements = [(Ok(&**list), list.span), (Err(&field.name), field.span)];
                    let list = self.list(&elements, level, expr.span.end, |f, part, level| match part {
                        Ok(list) => f.expr(list, level, level * INDENT.len()),
                        Err(field) => field.to_string(),
                    });
                    format!("sort({})", list)
                }
            },
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Str(_) => self.text(expr.span),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Nil => "nil".to_string(),
            ExprKind::Variable(name) => name.clone(),
            ExprKind::Break => "break".to_string(),
            ExprKind::Continue => "continue".to_string(),
            ExprKind::Grouping(inner) => format!("({})", self.expr(inner, level, col + 1)),
            ExprKind::Unary { op, right } => {
                let prefix = match op {
                    UnaryOp::Negate => "-",
                    UnaryOp::Not => "not ",
                };
                format!("{}{}", prefix, self.expr(right, level, col + prefix.len()))
            }
            ExprKind::Binary { left, op, right } => {
                self.infix(left, binary_symbol(*op), right, level, col)
            }
            ExprKind::Logical { op, .. } => match self.fitting(expr, col) {
                Some(flat) => flat,
                None => self.chain(expr, *op, level, col),
            },
            ExprKind::Print(value) => self.prefixed("print ", value, level, col),
            ExprKind::Assert(clause) => self.prefixed("assert ", clause, level, col),
            ExprKind::Declare {
                name,
                mutable,
                annotation,
                value,
                ..
            } => self.prefixed(&declaration(name, *mutable, *annotation), value, level, col),
            ExprKind::Index { list, index } => {
                let list = self.expr(list, level, col);
                let index_col = advance(col, &list) + 1;
                format!("{}[{}]", list, self.expr(index, level, index_col))
            }
            ExprKind::Slice { list, start, end } => {
                let mut text = self.expr(list, level, col);
                for (sign, part) in [("[", start), ("..", end)] {
                    text.push_str(sign);
                    let col = advance(col, &text);
                    text.push_str(&self.expr(part, level, col));
                }
                text + "]"
            }
            ExprKind::AssignItem { name, path, value } => {
                let mut place = name.clone();
                for step in path {
                    let index_col = advance(col, &place) + 1;
                    match step {
                        Step::Index(index) => {
                            place = format!("{}[{}]", place, self.expr(index, level, index_col));
                        }
                        Step::Field(field) => place.push_str(&format!(".{}", field.name)),
                    }
                }
                place.push_str(" = ");
                let col = advance(col, &place);
                format!("{}{}", place, self.expr(value, level, col))
            }
            ExprKind::Quantifier { all, header, body } => {
                if let Some(flat) = self.fitting(expr, col) {
                    return flat;
                }
                let mut text = self.header(quantifier(*all), header, level, col);
                text.push(':');
                let last = header.end.as_ref().unwrap_or(&header.over).span.end.line;
                self.next_line(&mut text, last, body, level + 1);
                text + &self.expr(body, level + 1, (level + 1) * INDENT.len())
            }
            ExprKind::Sum { value, header, condition } => {
                if let Some(flat) = self.fitting(expr, col) {
                    return flat;
                }
                let inner = (level + 1) * INDENT.len();
                // What is inside, on a line of its own if it fits.
                if !self.comment_in(expr.span)
                    && let Some(flat) = self.flat(expr)
                    && let Some(inside) = flat.strip_prefix("sum(").and_then(|rest| rest.strip_suffix(')'))
                    && inner + width(inside) <= WIDTH
                {
                    return format!("sum(\n{}{}\n{})", indent(level + 1), inside, indent(level));
                }
                let mut text = "sum(".to_string();
                self.next_line(&mut text, expr.span.start.line, value, level + 1);
                text.push_str(&self.expr(value, level + 1, inner));
                self.next_line(&mut text, value.span.end.line, &header.over, level + 1);
                text.push_str(&self.header("for", header, level + 1, inner));
                let mut last = header.end.as_ref().unwrap_or(&header.over).span.end.line;
                if let Some(condition) = condition {
                    self.next_line(&mut text, last, condition, level + 1);
                    text.push_str(&self.prefixed("if ", condition, level + 1, inner));
                    last = condition.span.end.line;
                }
                if expr.span.end.line > last {
                    text.push_str(&self.trailing(last));
                }
                text.push('\n');
                text.push_str(&self.comments_before(expr.span.end, level + 1));
                text + &indent(level) + ")"
            }
            ExprKind::Assign { name, value } => {
                self.prefixed(&format!("{} = ", name), value, level, col)
            }
            ExprKind::Return(None) => "return".to_string(),
            ExprKind::Return(Some(value)) => self.prefixed("return ", value, level, col),
        }
    }

    fn prefixed(&mut self, prefix: &str, value: &Expr, level: usize, col: usize) -> String {
        format!("{}{}", prefix, self.expr(value, level, col + width(prefix)))
    }

    fn header(&mut self, keyword: &str, header: &Header, level: usize, col: usize) -> String {
        let mut text = self.prefixed(&opening(keyword, header), &header.over, level, col);
        if let Some(end) = &header.end {
            text.push_str("..");
            let col = advance(col, &text);
            text.push_str(&self.expr(end, level, col));
        }
        text
    }

    fn flat_header(&self, keyword: &str, header: &Header) -> Option<String> {
        let mut text = format!("{}{}", opening(keyword, header), self.flat(&header.over)?);
        if let Some(end) = &header.end {
            text.push_str(&format!("..{}", self.flat(end)?));
        }
        Some(text)
    }

    /// The one-line form, if it fits and there is no comment inside.
    fn fitting(&self, expr: &Expr, col: usize) -> Option<String> {
        if self.comment_in(expr.span) {
            return None;
        }
        self.flat(expr).filter(|flat| col + width(flat) <= WIDTH)
    }

    /// `a and b and c`, each side on its own line.
    fn chain(&mut self, expr: &Expr, op: LogicalOp, level: usize, col: usize) -> String {
        let mut sides = Vec::new();
        let mut rest = expr;
        while let ExprKind::Logical { left, op: other, right } = &rest.kind
            && *other == op
        {
            sides.push(right);
            rest = left;
        }
        let mut text = self.expr(rest, level, col);
        let mut last = rest.span.end.line;
        for side in sides.into_iter().rev() {
            self.next_line(&mut text, last, side, level + 1);
            let start = format!("{} ", logical_symbol(op));
            text.push_str(&start);
            text.push_str(&self.expr(side, level + 1, (level + 1) * INDENT.len() + start.len()));
            last = side.span.end.line;
        }
        text
    }

    /// Go to a new line for `next`, with the comments between it and the
    /// source line `last`, where what is before it ends.
    fn next_line(&mut self, text: &mut String, last: usize, next: &Expr, level: usize) {
        if next.span.start.line > last {
            text.push_str(&self.trailing(last));
        }
        text.push('\n');
        text.push_str(&self.comments_before(next.span.start, level));
        text.push_str(&indent(level));
    }

    fn infix(&mut self, left: &Expr, symbol: &str, right: &Expr, level: usize, col: usize) -> String {
        let left = self.expr(left, level, col);
        let right_col = advance(col, &left) + symbol.len() + 2;
        let right = self.expr(right, level, right_col);
        format!("{} {} {}", left, symbol, right)
    }

    /// The one-line form of an expression, if it may have one: no comment
    /// inside and every block in it small enough. Writes no comments.
    fn flat(&self, expr: &Expr) -> Option<String> {
        let text = match &expr.kind {
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Str(_) => self.text(expr.span),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Nil => "nil".to_string(),
            ExprKind::Variable(name) => name.clone(),
            ExprKind::Break => "break".to_string(),
            ExprKind::Continue => "continue".to_string(),
            ExprKind::Grouping(inner) => format!("({})", self.flat(inner)?),
            ExprKind::Unary { op, right } => match op {
                UnaryOp::Negate => format!("-{}", self.flat(right)?),
                UnaryOp::Not => format!("not {}", self.flat(right)?),
            },
            ExprKind::Binary { left, op, right } => {
                format!("{} {} {}", self.flat(left)?, binary_symbol(*op), self.flat(right)?)
            }
            ExprKind::Logical { left, op, right } => {
                format!("{} {} {}", self.flat(left)?, logical_symbol(*op), self.flat(right)?)
            }
            ExprKind::Print(value) => format!("print {}", self.flat(value)?),
            ExprKind::Assert(clause) => format!("assert {}", self.flat(clause)?),
            ExprKind::Declare {
                name,
                mutable,
                annotation,
                value,
                ..
            } => format!("{}{}", declaration(name, *mutable, *annotation), self.flat(value)?),
            ExprKind::Index { list, index } => format!("{}[{}]", self.flat(list)?, self.flat(index)?),
            ExprKind::Slice { list, start, end } => {
                format!("{}[{}..{}]", self.flat(list)?, self.flat(start)?, self.flat(end)?)
            }
            ExprKind::Field { value, field } => format!("{}.{}", self.flat(value)?, field.name),
            ExprKind::SortBy { list, field } => format!("sort({}, {})", self.flat(list)?, field.name),
            ExprKind::New { ty, fields } => {
                if self.comment_in(expr.span) {
                    return None;
                }
                let fields: Option<Vec<String>> = fields
                    .iter()
                    .map(|(field, value)| Some(format!("{}: {}", field.name, self.flat(value)?)))
                    .collect();
                format!("{}({})", ty.name, fields?.join(", "))
            }
            ExprKind::AssignItem { name, path, value } => {
                let mut text = name.clone();
                for step in path {
                    text.push_str(&match step {
                        Step::Index(index) => format!("[{}]", self.flat(index)?),
                        Step::Field(field) => format!(".{}", field.name),
                    });
                }
                format!("{} = {}", text, self.flat(value)?)
            }
            ExprKind::Quantifier { all, header, body } => {
                format!("{}: {}", self.flat_header(quantifier(*all), header)?, self.flat(body)?)
            }
            ExprKind::Sum { value, header, condition } => {
                let condition = match condition {
                    Some(condition) => format!(" if {}", self.flat(condition)?),
                    None => String::new(),
                };
                format!("sum({} {}{})", self.flat(value)?, self.flat_header("for", header)?, condition)
            }
            ExprKind::List { items, .. } => {
                if self.comment_in(expr.span) {
                    return None;
                }
                let items: Option<Vec<String>> = items.iter().map(|item| self.flat(item)).collect();
                format!("[{}]", items?.join(", "))
            }
            ExprKind::Map { pairs, .. } => {
                if self.comment_in(expr.span) {
                    return None;
                }
                if pairs.is_empty() {
                    return Some("[:]".to_string());
                }
                let pairs: Option<Vec<String>> = pairs
                    .iter()
                    .map(|(key, value)| Some(format!("{}: {}", self.flat(key)?, self.flat(value)?)))
                    .collect();
                format!("[{}]", pairs?.join(", "))
            }
            ExprKind::For {
                header,
                invariants,
                body,
            } => {
                if !invariants.is_empty() || self.comment_in(expr.span) {
                    return None;
                }
                format!("{} {}", self.flat_header("for", header)?, self.flat(body)?)
            }
            ExprKind::Assign { name, value } => format!("{} = {}", name, self.flat(value)?),
            ExprKind::Return(None) => "return".to_string(),
            ExprKind::Return(Some(value)) => format!("return {}", self.flat(value)?),
            ExprKind::Function(_) | ExprKind::Struct(_) | ExprKind::Predicate(_) => return None,
            ExprKind::Call { args, .. } | ExprKind::Holds { args, .. } => {
                let name = called(expr);
                if self.comment_in(expr.span) {
                    return None;
                }
                let args: Option<Vec<String>> = args.iter().map(|arg| self.flat(arg)).collect();
                format!("{}({})", name, args?.join(", "))
            }
            ExprKind::Block(items) => {
                if self.comment_in(expr.span) {
                    return None;
                }
                match items.as_slice() {
                    [] => "{}".to_string(),
                    [item] if !has_construct(item) => format!("{{ {} }}", self.flat(item)?),
                    _ => return None,
                }
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                if self.comment_in(expr.span) {
                    return None;
                }
                let mut text = format!("if {} {}", self.flat(condition)?, self.flat(then_branch)?);
                if let Some(else_branch) = else_branch {
                    text.push_str(&format!(" else {}", self.flat(else_branch)?));
                }
                text
            }
            ExprKind::While {
                condition,
                invariants,
                body,
            } => {
                if !invariants.is_empty() || self.comment_in(expr.span) {
                    return None;
                }
                format!("while {} {}", self.flat(condition)?, self.flat(body)?)
            }
        };
        Some(text)
    }

    /// The several-line form of a block, `if`, `while` or call.
    fn expanded(&mut self, expr: &Expr, level: usize, col: usize) -> String {
        match &expr.kind {
            ExprKind::Block(_) => self.block(expr, level),
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let condition = self.expr(condition, inside(condition, level), col + 3);
                let mut text = format!("if {} {}", condition, self.block(then_branch, level));
                if let Some(else_branch) = else_branch {
                    text.push_str(" else ");
                    let col = advance(col, &text);
                    // Every branch of a chain takes several lines.
                    let branch = match else_branch.kind {
                        ExprKind::If { .. } => self.expanded(else_branch, level, col),
                        _ => self.block(else_branch, level),
                    };
                    text.push_str(&branch);
                }
                text
            }
            ExprKind::While {
                condition,
                invariants,
                body,
            } => {
                let text = format!("while {}", self.expr(condition, inside(condition, level), col + 6));
                let clauses: Vec<(&str, &Expr)> =
                    invariants.iter().map(|clause| ("invariant", clause)).collect();
                self.with_clauses(text, condition.span.end.line, &clauses, body, level)
            }
            ExprKind::For {
                header,
                invariants,
                body,
            } => {
                let text = self.header("for", header, level, col);
                let last = header.end.as_ref().unwrap_or(&header.over);
                let clauses: Vec<(&str, &Expr)> =
                    invariants.iter().map(|clause| ("invariant", clause)).collect();
                self.with_clauses(text, last.span.end.line, &clauses, body, level)
            }
            ExprKind::Call { args: parts, .. }
            | ExprKind::Holds { args: parts, .. }
            | ExprKind::List { items: parts, .. } => {
                let open = match &expr.kind {
                    ExprKind::List { .. } => "[".to_string(),
                    _ => format!("{}(", called(expr)),
                };
                let elements: Vec<(&Expr, Span)> =
                    parts.iter().map(|part| (part, part.span)).collect();
                let list = self.list(&elements, level, expr.span.end, |f, part, level| {
                    f.expr(part, level, level * INDENT.len())
                });
                let close = if open == "[" { "]" } else { ")" };
                format!("{}{}{}", open, list, close)
            }
            ExprKind::Map { pairs, .. } => {
                let elements: Vec<(&(Expr, Expr), Span)> = pairs
                    .iter()
                    .map(|pair| {
                        let (start, end) = (pair.0.span.start, pair.1.span.end);
                        (pair, Span { start, end })
                    })
                    .collect();
                let list = self.list(&elements, level, expr.span.end, |f, (key, value), level| {
                    let mut text = f.expr(key, level, level * INDENT.len());
                    text.push_str(": ");
                    let col = advance(level * INDENT.len(), &text);
                    text + &f.expr(value, level, col)
                });
                // An empty one is only here because of a comment inside.
                format!("[{}{}]", list, if pairs.is_empty() { ":" } else { "" })
            }
            ExprKind::New { ty, fields } => {
                let elements: Vec<(&(FieldName, Expr), Span)> = fields
                    .iter()
                    .map(|given| (given, given.0.span.to(given.1.span)))
                    .collect();
                let list = self.list(&elements, level, expr.span.end, |f, (field, value), level| {
                    let name = format!("{}: ", field.name);
                    let value = f.expr(value, level, level * INDENT.len() + width(&name));
                    name + &value
                });
                format!("{}({})", ty.name, list)
            }
            _ => unreachable!("only blocks, if, loops, lists, maps, structs and calls expand"),
        }
    }

    /// A block over several lines: `{`, its items one level in, `}`.
    fn block(&mut self, block: &Expr, level: usize) -> String {
        let ExprKind::Block(items) = &block.kind else {
            unreachable!("branches and bodies are blocks");
        };
        if items.is_empty() && !self.comment_in(block.span) {
            return "{}".to_string();
        }
        let mut text = format!("{{{}\n", self.trailing(block.span.start.line));
        text.push_str(&self.items(items, level + 1, Some(block.span.end)));
        text.push_str(&format!("{}}}", indent(level)));
        text
    }

    /// `struct Name {`, its fields, one per line, and `}`.
    fn declared(&mut self, ty: &Struct, span: Span) -> String {
        let mut text = format!("struct {} {{", ty.name);
        // The line of the source where what is already written ends.
        let mut last = span.start.line;
        for (i, field) in ty.fields().iter().enumerate() {
            if field.span.start.line > last {
                text.push_str(&self.trailing(last));
            }
            text.push('\n');
            if i > 0 && self.blank_between(last, field.span.start.line) {
                text.push('\n');
            }
            text.push_str(&self.comments_before(field.span.start, 1));
            text.push_str(&format!("{}{}: {}", INDENT, field.name, field.ty.name()));
            last = field.span.end.line;
        }
        if span.end.line > last {
            text.push_str(&self.trailing(last));
        }
        text.push('\n');
        text.push_str(&self.comments_before(span.end, 1));
        text + "}"
    }

    /// The elements of a split list, one per line with a trailing comma,
    /// up to where the closing `)` goes. The caller writes both brackets.
    fn list<T>(
        &mut self,
        elements: &[(T, Span)],
        level: usize,
        close: Pos,
        mut write: impl FnMut(&mut Self, &T, usize) -> String,
    ) -> String {
        let inner = level + 1;
        let mut text = String::from("\n");
        for (i, (element, span)) in elements.iter().enumerate() {
            text.push_str(&self.comments_before(span.start, inner));
            let written = write(self, element, inner);
            text.push_str(&format!("{}{},", indent(inner), written));
            // A comment on this line belongs to the last thing on it: the
            // next element, or what closes the list (`)`, or a body's `{`).
            let next_line = elements
                .get(i + 1)
                .map_or(close.line, |(_, next)| next.start.line);
            if next_line > span.end.line {
                text.push_str(&self.trailing(span.end.line));
            }
            text.push('\n');
        }
        text.push_str(&self.comments_before(close, inner));
        text.push_str(&indent(level));
        text
    }

    fn function(&mut self, function: &Function, span: Span) -> String {
        let clauses: Vec<(&str, &Expr)> = function
            .requires
            .iter()
            .map(|clause| ("requires", clause))
            .chain(function.ensures.iter().map(|clause| ("ensures", clause)))
            .collect();
        let body = function.body.span.start;
        // What closes the signature's line: `{`, unless there is a contract.
        let close = if clauses.is_empty() {
            body
        } else {
            function.signature.end
        };
        let return_type = match function.return_type {
            crate::ast::Type::Nil => String::new(),
            ty => format!(" -> {}", ty.name()),
        };
        let start = format!("fn {}", function.name);
        let signature = self.signature(&start, &function.params, &return_type, span.start, close);
        // Function bodies always take several lines, unless empty.
        self.with_clauses(signature, close.line, &clauses, &function.body, 0)
    }

    /// `fn name(a: T) -> T`, or the same of a predicate, from `from` up to `close`.
    fn signature(&mut self, start: &str, params: &[Param], end: &str, from: Pos, close: Pos) -> String {
        let texts: Vec<String> =
            params.iter().map(|param| format!("{}: {}", param.name, param.ty.name())).collect();
        let flat = format!("{}({}){}", start, texts.join(", "), end);
        if width(&flat) + " {".len() <= WIDTH && !self.comment_in(Span { start: from, end: close }) {
            return flat;
        }
        let elements: Vec<(String, Span)> =
            texts.into_iter().zip(params).map(|(text, param)| (text, param.span)).collect();
        let list = self.list(&elements, 0, close, |_, text, _| text.clone());
        format!("{}({}){}", start, list, end)
    }

    /// A header that ends on source line `last_line`, its clauses, one per
    /// line, and its body. Without clauses, `{` stays on the header's line.
    fn with_clauses(
        &mut self,
        header: String,
        mut last_line: usize,
        clauses: &[(&str, &Expr)],
        block: &Expr,
        level: usize,
    ) -> String {
        if clauses.is_empty() {
            return format!("{} {}", header, self.block(block, level));
        }
        let body = block.span.start;
        // A comment at the end of a line belongs to the last thing on it.
        let mut text = header;
        for (keyword, clause) in clauses {
            if clause.span.start.line > last_line {
                text.push_str(&self.trailing(last_line));
            }
            text.push_str(&format!("\n{}", self.comments_before(clause.span.start, level + 1)));
            let col = (level + 1) * INDENT.len() + keyword.len() + 1;
            let written = self.expr(clause, level + 1, col);
            text.push_str(&format!("{}{} {}", indent(level + 1), keyword, written));
            last_line = clause.span.end.line;
        }
        if body.line > last_line {
            text.push_str(&self.trailing(last_line));
        }
        text.push_str(&format!("\n{}", self.comments_before(body, level + 1)));
        text.push_str(&indent(level));
        text.push_str(&self.block(block, level));
        text
    }
}

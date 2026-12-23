//! Contracts (D12, D19): what a `requires`, `ensures` or `invariant` clause
//! may contain, and how it is evaluated at runtime.
//!
//! A clause is a formula, not code: values, names, arithmetic, comparisons
//! `and` / `or` / `not`, lists and `forall` / `exists`. Its integers are mathematical, so `a + b <= max`
//! means what it says even when `a + b` doesn't fit in an `Int`. The runtime
//! computes with 128 bits and reports `E405` when even that isn't enough,
//! instead of giving a wrong answer.

use std::rc::Rc;

use crate::ast::{BinaryOp, Expr, ExprKind, Header, LogicalOp, Type, UnaryOp};
use crate::diagnostic::{Code, Diagnostic, Span};
use crate::fmt::{binary_symbol, logical_symbol};
use crate::interpreter::{Interpreter, Value, out_of_range};

/// Every part of a clause that a contract can't contain.
pub fn violations(clause: &Expr) -> Vec<Diagnostic> {
    let mut found = Vec::new();
    collect(clause, &mut found);
    found
}

fn collect(expr: &Expr, found: &mut Vec<Diagnostic>) {
    let what = match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Nil
        | ExprKind::Variable(_) => return,
        ExprKind::Grouping(inner) => return collect(inner, found),
        ExprKind::Unary { right, .. } => return collect(right, found),
        ExprKind::Binary { left, right, .. } | ExprKind::Logical { left, right, .. } => {
            collect(left, found);
            return collect(right, found);
        }
        ExprKind::Index { list, index } => {
            collect(list, found);
            return collect(index, found);
        }
        ExprKind::List { items: parts, .. } => {
            return parts.iter().for_each(|part| collect(part, found));
        }
        ExprKind::Call { name, args: parts } if name == "len" => {
            return parts.iter().for_each(|part| collect(part, found));
        }
        ExprKind::Quantifier { header, body, .. } => {
            collect(&header.over, found);
            if let Some(end) = &header.end {
                collect(end, found);
            }
            return collect(body, found);
        }
        ExprKind::Call { .. } => "call a function",
        ExprKind::If { .. } => "contain an `if`",
        ExprKind::While { .. } => "contain a `while`",
        ExprKind::For { .. } => "contain a `for`",
        _ => "contain a block",
    };
    found.push(
        Diagnostic::new(Code::E401, expr.span, format!("A contract can't {}", what))
            .with_help("use only values, names, arithmetic, comparisons, `and`, `or`, `not`, `len`, `forall` and `exists`"),
    );
}

/// The names a clause mentions, once each, in order. Not the ones that a
/// `forall` or an `exists` inside it brings.
pub fn names(clause: &Expr) -> Vec<&str> {
    fn walk<'a>(expr: &'a Expr, own: &mut Vec<&'a str>, names: &mut Vec<&'a str>) {
        match &expr.kind {
            ExprKind::Variable(name) => {
                let name = name.as_str();
                if !own.contains(&name) && !names.contains(&name) {
                    names.push(name);
                }
            }
            ExprKind::Grouping(inner) => walk(inner, own, names),
            ExprKind::Unary { right, .. } => walk(right, own, names),
            ExprKind::Binary { left, right, .. }
            | ExprKind::Logical { left, right, .. }
            | ExprKind::Index {
                list: left,
                index: right,
            } => {
                walk(left, own, names);
                walk(right, own, names);
            }
            ExprKind::List { items: parts, .. } | ExprKind::Call { args: parts, .. } => {
                for part in parts {
                    walk(part, own, names);
                }
            }
            ExprKind::Quantifier { header, body, .. } => {
                walk(&header.over, own, names);
                if let Some(end) = &header.end {
                    walk(end, own, names);
                }
                let outer = own.len();
                own.push(&header.first);
                own.extend(header.second.as_deref());
                walk(body, own, names);
                own.truncate(outer);
            }
            _ => {}
        }
    }
    let mut found = Vec::new();
    walk(clause, &mut Vec::new(), &mut found);
    found
}

/// A clause as source text, for error messages: the call that breaks a
/// `requires` may be far from where it is written.
pub fn text(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Variable(name) => name.clone(),
        ExprKind::Int(n) => n.to_string(),
        ExprKind::Float(x) => Value::Float(*x).to_string(),
        ExprKind::Str(s) => quoted(s),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Nil => "nil".to_string(),
        ExprKind::Grouping(inner) => format!("({})", text(inner)),
        ExprKind::Unary { op, right } => match op {
            UnaryOp::Negate => format!("-{}", text(right)),
            UnaryOp::Not => format!("not {}", text(right)),
        },
        ExprKind::Binary { left, op, right } => {
            format!("{} {} {}", text(left), binary_symbol(*op), text(right))
        }
        ExprKind::Logical { left, op, right } => {
            format!("{} {} {}", text(left), logical_symbol(*op), text(right))
        }
        ExprKind::Index { list, index } => format!("{}[{}]", text(list), text(index)),
        ExprKind::List { items, .. } => format!("[{}]", texts(items)),
        ExprKind::Call { name, args } => format!("{}({})", name, texts(args)),
        ExprKind::Quantifier { all, header, body } => {
            let keyword = if *all { "forall" } else { "exists" };
            let second = header.second.as_ref().map_or(String::new(), |name| format!(", {}", name));
            let end = header.end.as_ref().map_or(String::new(), |end| format!("..{}", text(end)));
            format!(
                "{} {}{} in {}{}: {}",
                keyword,
                header.first,
                second,
                text(&header.over),
                end,
                text(body)
            )
        }
        // The checker rejects anything else (E401).
        _ => "...".to_string(),
    }
}

fn texts(parts: &[Expr]) -> String {
    parts.iter().map(text).collect::<Vec<_>>().join(", ")
}

/// A value as written in source, so a `String` shows its quotes.
pub fn literal(value: &Value) -> String {
    match value {
        Value::Str(s) => quoted(s),
        other => other.to_string(),
    }
}

pub fn quoted(text: &str) -> String {
    let escaped = text
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
        .replace('\t', "\\t");
    format!("\"{}\"", escaped)
}

/// A value inside a clause: like `Value`, with a wider integer.
#[derive(Clone)]
enum Term {
    Int(i128),
    Other(Value),
}

impl Term {
    /// For operations where at least one side isn't an `Int`: the other one
    /// is promoted to `Float`, as in ordinary code (D9).
    fn promoted(self) -> Value {
        match self {
            Term::Int(n) => Value::Float(n as f64),
            Term::Other(value) => value,
        }
    }
}

impl From<Value> for Term {
    fn from(value: Value) -> Self {
        match value {
            Value::Int(n) => Term::Int(i128::from(n)),
            value => Term::Other(value),
        }
    }
}

/// The value of each name a clause can see.
type Names<'a> = &'a dyn Fn(&str) -> Option<Term>;

/// Whether a clause holds, given the values of the names it can see.
pub fn holds(clause: &Expr, lookup: &dyn Fn(&str) -> Option<Value>) -> Result<bool, Diagnostic> {
    truth(clause, &|name| lookup(name).map(Term::from))
}

fn truth(clause: &Expr, lookup: Names) -> Result<bool, Diagnostic> {
    match term(clause, lookup)? {
        Term::Other(Value::Bool(b)) => Ok(b),
        _ => Err(internal(clause.span, "A contract must be a Bool")),
    }
}

fn term(expr: &Expr, lookup: Names) -> Result<Term, Diagnostic> {
    let span = expr.span;
    let value = match &expr.kind {
        ExprKind::Int(n) => return Ok(Term::Int(i128::from(*n))),
        ExprKind::Float(x) => Value::Float(*x),
        ExprKind::Str(s) => Value::Str(s.clone()),
        ExprKind::Bool(b) => Value::Bool(*b),
        ExprKind::Nil => Value::Nil,
        ExprKind::Variable(name) => match lookup(name) {
            Some(term) => return Ok(term),
            None => return Err(internal(span, format!("Undefined variable '{}'", name))),
        },
        ExprKind::Grouping(inner) => return term(inner, lookup),
        ExprKind::Unary { op: UnaryOp::Negate, right } => match term(right, lookup)? {
            Term::Int(n) => return n.checked_neg().map(Term::Int).ok_or_else(|| too_large(span)),
            Term::Other(Value::Float(x)) => Value::Float(-x),
            Term::Other(_) => return Err(internal(span, "Cannot negate this value")),
        },
        ExprKind::Unary { op: UnaryOp::Not, right } => Value::Bool(!truth(right, lookup)?),
        ExprKind::Logical { left, op, right } => {
            let left = truth(left, lookup)?;
            Value::Bool(match op {
                LogicalOp::And => left && truth(right, lookup)?,
                LogicalOp::Or => left || truth(right, lookup)?,
            })
        }
        ExprKind::Binary { left, op, right } => {
            let left = term(left, lookup)?;
            let right = term(right, lookup)?;
            if let (Term::Int(a), Term::Int(b)) = (&left, &right)
                && !matches!(op, BinaryOp::Div)
            {
                return integers(*a, *op, *b, span);
            }
            if let (Term::Other(left @ Value::List(..)), Term::Other(right)) = (&left, &right) {
                let result = Interpreter::binary(left, *op, right);
                return result.map(Term::from).map_err(|(_, message)| internal(span, message));
            }
            Interpreter::binary(&left.promoted(), *op, &right.promoted()).map_err(
                |(code, message)| match code {
                    Code::E300 => internal(span, message),
                    code => Diagnostic::new(code, span, message),
                },
            )?
        }
        ExprKind::List { items, item } => {
            let mut values = Vec::new();
            for part in items {
                values.push(match term(part, lookup)? {
                    Term::Int(n) => Value::Int(i64::try_from(n).map_err(|_| too_large(part.span))?),
                    Term::Other(value) => value,
                });
            }
            let item = item.get().copied().unwrap_or(Type::Nil);
            Value::List(item, Rc::new(values))
        }
        ExprKind::Index { list, index } => {
            let items = items(list, lookup)?;
            let i = int(index, lookup)?;
            let item = usize::try_from(i).ok().and_then(|i| items.get(i));
            return match item {
                Some(item) => Ok(item.clone().into()),
                None => Err(out_of_range(i, items.len(), index.span)),
            };
        }
        ExprKind::Call { name, args } if name == "len" && args.len() == 1 => {
            return Ok(Term::Int(items(&args[0], lookup)?.len() as i128));
        }
        ExprKind::Quantifier { all, header, body } => {
            Value::Bool(quantifier(*all, header, body, lookup)?)
        }
        _ => return Err(internal(span, "This can't be part of a contract")),
    };
    Ok(Term::Other(value))
}

fn items(list: &Expr, lookup: Names) -> Result<Rc<Vec<Value>>, Diagnostic> {
    match term(list, lookup)? {
        Term::Other(Value::List(_, items)) => Ok(items),
        _ => Err(internal(list.span, "This must be a list")),
    }
}

fn int(expr: &Expr, lookup: Names) -> Result<i128, Diagnostic> {
    match term(expr, lookup)? {
        Term::Int(n) => Ok(n),
        _ => Err(internal(expr.span, "This must be an Int")),
    }
}

/// It goes through every value even once the answer is known, so an error in
/// any of them counts, as it does for the verifier.
fn quantifier(all: bool, header: &Header, body: &Expr, lookup: Names) -> Result<bool, Diagnostic> {
    let (list, start, end) = match &header.end {
        Some(end) => (None, int(&header.over, lookup)?, int(end, lookup)?),
        None => {
            let list = items(&header.over, lookup)?;
            let end = list.len() as i128;
            (Some(list), 0, end)
        }
    };
    let mut answer = all;
    let mut i = start;
    while i < end {
        let item = list.as_ref().map(|list| Term::from(list[i as usize].clone()));
        let holds = truth(body, &|name| {
            if header.index_name() == Some(name) {
                Some(Term::Int(i))
            } else if header.item_name() == Some(name) {
                item.clone()
            } else {
                lookup(name)
            }
        })?;
        answer = if all { answer && holds } else { answer || holds };
        i += 1;
    }
    Ok(answer)
}

fn integers(a: i128, op: BinaryOp, b: i128, span: Span) -> Result<Term, Diagnostic> {
    use BinaryOp::*;
    let number = match op {
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        Mul => a.checked_mul(b),
        FloorDiv if b == 0 => return Err(Diagnostic::new(Code::E302, span, "Division by zero")),
        // Rounds down, like `//` in ordinary code (D9).
        FloorDiv => a.checked_div(b).map(|q| {
            let r = a % b;
            if r != 0 && (r < 0) != (b < 0) { q - 1 } else { q }
        }),
        Div => unreachable!("`/` always works on Floats"),
        Equal => return Ok(Term::Other(Value::Bool(a == b))),
        NotEqual => return Ok(Term::Other(Value::Bool(a != b))),
        Less => return Ok(Term::Other(Value::Bool(a < b))),
        LessEqual => return Ok(Term::Other(Value::Bool(a <= b))),
        Greater => return Ok(Term::Other(Value::Bool(a > b))),
        GreaterEqual => return Ok(Term::Other(Value::Bool(a >= b))),
    };
    number.map(Term::Int).ok_or_else(|| too_large(span))
}

fn too_large(span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::E405,
        span,
        "This number is too large to check the contract at runtime",
    )
    .with_help("bound the values it multiplies in an earlier clause")
}

fn internal(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(Code::E300, span, message)
        .with_help("this is a bug in Aura: the type checker should have caught it")
}

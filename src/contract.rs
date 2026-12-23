//! Contracts (D12, D19): what a `requires`, `ensures` or `invariant` clause
//! may contain, and how it is evaluated at runtime.
//!
//! A clause is a formula, not code: values, names, arithmetic, comparisons
//! and `and` / `or` / `not`. Its integers are mathematical, so `a + b <= max`
//! means what it says even when `a + b` doesn't fit in an `Int`. The runtime
//! computes with 128 bits and reports `E405` when even that isn't enough,
//! instead of giving a wrong answer.

use crate::ast::{BinaryOp, Expr, ExprKind, LogicalOp, UnaryOp};
use crate::diagnostic::{Code, Diagnostic, Span};
use crate::fmt::{binary_symbol, logical_symbol};
use crate::interpreter::{Interpreter, Value};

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
        ExprKind::Call { .. } => "call a function",
        ExprKind::If { .. } => "contain an `if`",
        ExprKind::While { .. } => "contain a `while`",
        _ => "contain a block",
    };
    found.push(
        Diagnostic::new(Code::E401, expr.span, format!("A contract can't {}", what))
            .with_help("use only values, names, arithmetic, comparisons, `and`, `or` and `not`"),
    );
}

/// The names a clause mentions, once each, in order.
pub fn names(clause: &Expr) -> Vec<&str> {
    fn walk<'a>(expr: &'a Expr, names: &mut Vec<&'a str>) {
        match &expr.kind {
            ExprKind::Variable(name) if !names.contains(&name.as_str()) => names.push(name),
            ExprKind::Grouping(inner) => walk(inner, names),
            ExprKind::Unary { right, .. } => walk(right, names),
            ExprKind::Binary { left, right, .. } | ExprKind::Logical { left, right, .. } => {
                walk(left, names);
                walk(right, names);
            }
            _ => {}
        }
    }
    let mut found = Vec::new();
    walk(clause, &mut found);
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
        // The checker rejects anything else (E401).
        _ => "...".to_string(),
    }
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

/// Whether a clause holds, given the values of the names it can see.
pub fn holds(clause: &Expr, lookup: &dyn Fn(&str) -> Option<Value>) -> Result<bool, Diagnostic> {
    match term(clause, lookup)? {
        Term::Other(Value::Bool(b)) => Ok(b),
        _ => Err(internal(clause.span, "A contract must be a Bool")),
    }
}

fn term(expr: &Expr, lookup: &dyn Fn(&str) -> Option<Value>) -> Result<Term, Diagnostic> {
    let span = expr.span;
    let value = match &expr.kind {
        ExprKind::Int(n) => return Ok(Term::Int(i128::from(*n))),
        ExprKind::Float(x) => Value::Float(*x),
        ExprKind::Str(s) => Value::Str(s.clone()),
        ExprKind::Bool(b) => Value::Bool(*b),
        ExprKind::Nil => Value::Nil,
        ExprKind::Variable(name) => match lookup(name) {
            Some(Value::Int(n)) => return Ok(Term::Int(i128::from(n))),
            Some(value) => value,
            None => return Err(internal(span, format!("Undefined variable '{}'", name))),
        },
        ExprKind::Grouping(inner) => return term(inner, lookup),
        ExprKind::Unary { op: UnaryOp::Negate, right } => match term(right, lookup)? {
            Term::Int(n) => return n.checked_neg().map(Term::Int).ok_or_else(|| too_large(span)),
            Term::Other(Value::Float(x)) => Value::Float(-x),
            Term::Other(_) => return Err(internal(span, "Cannot negate this value")),
        },
        ExprKind::Unary { op: UnaryOp::Not, right } => Value::Bool(!holds(right, lookup)?),
        ExprKind::Logical { left, op, right } => {
            let left = holds(left, lookup)?;
            Value::Bool(match op {
                LogicalOp::And => left && holds(right, lookup)?,
                LogicalOp::Or => left || holds(right, lookup)?,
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
            Interpreter::binary(&left.promoted(), *op, &right.promoted()).map_err(
                |(code, message)| match code {
                    Code::E300 => internal(span, message),
                    code => Diagnostic::new(code, span, message),
                },
            )?
        }
        _ => return Err(internal(span, "This can't be part of a contract")),
    };
    Ok(Term::Other(value))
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

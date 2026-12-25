//! Contracts (D12, D19): what a `requires`, `ensures` or `invariant` clause
//! may contain, and how it is evaluated at runtime.
//!
//! A clause is a formula, not code: values, names, arithmetic, comparisons
//! `and` / `or` / `not`, lists and `forall` / `exists`. Its integers are mathematical, so `a + b <= max`
//! means what it says even when `a + b` doesn't fit in an `Int`. The runtime
//! computes with 128 bits and reports `E405` when even that isn't enough,
//! instead of giving a wrong answer.

use std::rc::Rc;

use crate::ast::{BinaryOp, Expr, ExprKind, Header, LogicalOp, Predicate, Type, UnaryOp};
use crate::builtin;
use crate::diagnostic::{Code, Diagnostic, Span};
use crate::fmt::{binary_symbol, logical_symbol};
use crate::builtin::{bad_slice, slice};
use crate::interpreter::{Interpreter, Value, missing_key, out_of_range, put, sorted_by};

/// The parts of an expression that can be in a clause, or `None` if it can't.
pub fn parts(expr: &Expr) -> Option<Vec<&Expr>> {
    Some(match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Nil
        | ExprKind::Variable(_) => Vec::new(),
        ExprKind::Grouping(inner)
        | ExprKind::Unary { right: inner, .. }
        | ExprKind::Field { value: inner, .. }
        | ExprKind::SortBy { list: inner, .. } => vec![inner],
        ExprKind::Binary { left, right, .. }
        | ExprKind::Logical { left, right, .. }
        | ExprKind::Index { list: left, index: right } => vec![left, right],
        ExprKind::Slice { list, start, end } => vec![list, start, end],
        ExprKind::List { items, .. } | ExprKind::Holds { args: items, .. } => items.iter().collect(),
        ExprKind::New { fields, .. } => fields.iter().map(|(_, value)| value).collect(),
        ExprKind::Map { pairs, .. } => pairs.iter().flat_map(|(key, value)| [key, value]).collect(),
        ExprKind::Call { name, args } if name != "input" && builtin::is_built_in(name) => {
            args.iter().collect()
        }
        ExprKind::Quantifier { header, body, .. } => {
            let end = header.end.as_deref();
            [Some(&*header.over), end, Some(&**body)].into_iter().flatten().collect()
        }
        ExprKind::Sum { value, header, condition } => {
            let parts = [Some(&*header.over), header.end.as_deref(), condition.as_deref(), Some(&**value)];
            parts.into_iter().flatten().collect()
        }
        _ => return None,
    })
}

/// The same parts, in the same order, to change them.
pub fn parts_mut(expr: &mut Expr) -> Vec<&mut Expr> {
    match &mut expr.kind {
        ExprKind::Grouping(inner)
        | ExprKind::Unary { right: inner, .. }
        | ExprKind::Field { value: inner, .. }
        | ExprKind::SortBy { list: inner, .. } => vec![inner],
        ExprKind::Binary { left, right, .. }
        | ExprKind::Logical { left, right, .. }
        | ExprKind::Index { list: left, index: right } => vec![left, right],
        ExprKind::Slice { list, start, end } => vec![list, start, end],
        ExprKind::List { items, .. }
        | ExprKind::Holds { args: items, .. }
        | ExprKind::Call { args: items, .. } => items.iter_mut().collect(),
        ExprKind::New { fields, .. } => fields.iter_mut().map(|(_, value)| value).collect(),
        ExprKind::Map { pairs, .. } => pairs.iter_mut().flat_map(|(key, value)| [key, value]).collect(),
        ExprKind::Quantifier { header, body, .. } => {
            let end = header.end.as_deref_mut();
            [Some(&mut *header.over), end, Some(&mut **body)].into_iter().flatten().collect()
        }
        ExprKind::Sum { value, header, condition } => {
            let end = header.end.as_deref_mut();
            let parts = [Some(&mut *header.over), end, condition.as_deref_mut(), Some(&mut **value)];
            parts.into_iter().flatten().collect()
        }
        _ => Vec::new(),
    }
}

/// Every part of a clause that a contract can't contain. `is_function` says
/// whether the program has a function with that name.
pub fn violations(clause: &Expr, is_function: &dyn Fn(&str) -> bool) -> Vec<Diagnostic> {
    let mut found = Vec::new();
    collect(clause, is_function, &mut found);
    found
}

fn collect(expr: &Expr, is_function: &dyn Fn(&str) -> bool, found: &mut Vec<Diagnostic>) {
    if let Some(parts) = parts(expr) {
        return parts.into_iter().for_each(|part| collect(part, is_function, found));
    }
    let what = match &expr.kind {
        ExprKind::Call { name, .. } if name != "input" && !is_function(name) => {
            let message = format!("Undefined predicate '{}'", name);
            let help = match name.as_str() {
                "sum" => "say what to add of each item: `sum(x for x in xs)`".to_string(),
                _ => format!("declare it at the top level: `predicate {}(...) {{ ... }}`", name),
            };
            return found.push(Diagnostic::new(Code::E212, expr.span, message).with_help(help));
        }
        ExprKind::Call { name, .. } if name == "input" => "read the input",
        ExprKind::Call { .. } => "call a function",
        ExprKind::If { .. } => "contain an `if`",
        ExprKind::While { .. } => "contain a `while`",
        ExprKind::For { .. } => "contain a `for`",
        _ => "contain a block",
    };
    let help = match what {
        "call a function" => {
            "only the ones Aura brings, such as `len`; a condition with a name is a `predicate`: `predicate small(x: Int) { x < 10 }`"
        }
        _ => {
            "use only values, names, arithmetic, comparisons, `and`, `or`, `not`, `in`, `forall`, `exists`, `sum`, predicates and the functions Aura brings, such as `len`"
        }
    };
    let message = format!("A contract can't {}", what);
    found.push(Diagnostic::new(Code::E401, expr.span, message).with_help(help));
}

/// The names a clause mentions, or an expression with calls, once each, in order.
/// Not the ones that a `forall`, an `exists` or a `sum` inside it brings.
pub fn names(clause: &Expr) -> Vec<&str> {
    fn walk<'a>(expr: &'a Expr, own: &mut Vec<&'a str>, names: &mut Vec<&'a str>) {
        if let ExprKind::Variable(name) = &expr.kind
            && !own.contains(&name.as_str())
            && !names.contains(&name.as_str())
        {
            names.push(name);
        }
        let mut parts = match &expr.kind {
            ExprKind::Call { args, .. } => args.iter().collect(),
            _ => parts(expr).unwrap_or_default(),
        };
        if let ExprKind::Quantifier { header, .. } | ExprKind::Sum { header, .. } = &expr.kind {
            // Only what comes after what it goes through sees them.
            let inside = parts.split_off(if header.end.is_some() { 2 } else { 1 });
            parts.into_iter().for_each(|part| walk(part, own, names));
            let outer = own.len();
            own.push(&header.first);
            own.extend(header.second.as_deref());
            inside.into_iter().for_each(|part| walk(part, own, names));
            own.truncate(outer);
        } else {
            parts.into_iter().for_each(|part| walk(part, own, names));
        }
    }
    let mut found = Vec::new();
    walk(clause, &mut Vec::new(), &mut found);
    found
}

/// The predicates a clause uses, once each: first its own, in order, and then the
/// ones that those use.
pub fn predicates(clause: &Expr) -> Vec<&'static Predicate> {
    fn walk(expr: &Expr, found: &mut Vec<&'static Predicate>) {
        if let ExprKind::Holds { predicate, .. } = expr.kind
            && !found.contains(&predicate)
        {
            found.push(predicate);
        }
        parts(expr).into_iter().flatten().for_each(|part| walk(part, found));
    }
    let mut found = Vec::new();
    walk(clause, &mut found);
    let mut next = 0;
    while let Some(predicate) = found.get(next).copied() {
        walk(predicate.clause(), &mut found);
        next += 1;
    }
    found
}

/// An error about a clause, whose help says what its predicates mean.
pub fn explained(error: Diagnostic, predicates: &[&'static Predicate]) -> Diagnostic {
    let meanings = predicates.iter().map(|predicate| {
        let params: Vec<&str> = predicate.params().iter().map(|param| param.name.as_str()).collect();
        format!("`{}({})` means `{}`", predicate.name, params.join(", "), text(predicate.clause()))
    });
    let help: Vec<String> = error.help.iter().cloned().chain(meanings).collect();
    match help.is_empty() {
        true => error,
        false => error.with_help(help.join("; ")),
    }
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
        ExprKind::Slice { list, start, end } => {
            format!("{}[{}..{}]", text(list), text(start), text(end))
        }
        ExprKind::List { items, .. } => format!("[{}]", texts(items)),
        ExprKind::Map { pairs, .. } if pairs.is_empty() => "[:]".to_string(),
        ExprKind::Map { pairs, .. } => {
            let pairs: Vec<String> = pairs
                .iter()
                .map(|(key, value)| format!("{}: {}", text(key), text(value)))
                .collect();
            format!("[{}]", pairs.join(", "))
        }
        ExprKind::Call { name, args } => format!("{}({})", name, texts(args)),
        ExprKind::Holds { predicate, args } => format!("{}({})", predicate.name, texts(args)),
        ExprKind::Field { value, field } => format!("{}.{}", text(value), field.name),
        ExprKind::New { ty, fields } => {
            let fields: Vec<String> = fields
                .iter()
                .map(|(field, value)| format!("{}: {}", field.name, text(value)))
                .collect();
            format!("{}({})", ty.name, fields.join(", "))
        }
        ExprKind::SortBy { list, field } => format!("sort({}, {})", text(list), field.name),
        ExprKind::Quantifier { all, header, body } => {
            let keyword = if *all { "forall" } else { "exists" };
            format!("{} {}: {}", keyword, header_text(header), text(body))
        }
        ExprKind::Sum { value, header, condition } => {
            let condition = condition.as_ref().map_or(String::new(), |condition| format!(" if {}", text(condition)));
            format!("sum({} for {}{})", text(value), header_text(header), condition)
        }
        // The checker rejects anything else (E401).
        _ => "...".to_string(),
    }
}

/// `i, x in xs` or `i in a..b`.
fn header_text(header: &Header) -> String {
    let second = header.second.as_ref().map_or(String::new(), |name| format!(", {}", name));
    let end = header.end.as_ref().map_or(String::new(), |end| format!("..{}", text(end)));
    format!("{}{} in {}{}", header.first, second, text(&header.over), end)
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

    /// The same as an ordinary value, unless it is an `Int` too large.
    fn stored(&self) -> Option<Value> {
        match self {
            Term::Int(n) => i64::try_from(*n).ok().map(Value::Int),
            Term::Other(value) => Some(value.clone()),
        }
    }

    fn text(&self) -> String {
        match self {
            Term::Int(n) => n.to_string(),
            Term::Other(value) => literal(value),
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
            if let (BinaryOp::In, Term::Other(Value::Map(_, _, pairs))) = (op, &right) {
                // A number that doesn't fit in an Int is no key.
                let found = left.stored().is_some_and(|key| pairs.iter().any(|(k, _)| *k == key));
                return Ok(Term::Other(Value::Bool(found)));
            }
            if let (Term::Int(a), Term::Int(b)) = (&left, &right)
                && !matches!(op, BinaryOp::Div)
            {
                return integers(*a, *op, *b, span);
            }
            if let (Term::Other(left @ (Value::List(..) | Value::Map(..) | Value::Struct(..))), Term::Other(right)) = (&left, &right)
            {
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
                values.push(stored(part, lookup)?);
            }
            let item = item.get().copied().unwrap_or(Type::Nil);
            Value::List(item, Rc::new(values))
        }
        ExprKind::Map { pairs, types } => {
            let mut values = Vec::new();
            for (key, value) in pairs {
                let key = stored(key, lookup)?;
                *put(&mut values, key) = stored(value, lookup)?;
            }
            let (key, value) = types.get().copied().unwrap_or((Type::Nil, Type::Nil));
            Value::Map(key, value, Rc::new(values))
        }
        ExprKind::Index { list, index } => {
            let list = match term(list, lookup)? {
                Term::Other(Value::Map(_, _, pairs)) => {
                    let key = term(index, lookup)?;
                    let pair = key.stored().and_then(|key| pairs.iter().find(|(k, _)| *k == key));
                    return match pair {
                        Some((_, value)) => Ok(value.clone().into()),
                        None => Err(missing_key(&key.text(), index.span)),
                    };
                }
                list => list,
            };
            let Term::Other(Value::List(_, items)) = list else {
                return Err(internal(span, "Only a list or a map can be indexed"));
            };
            let i = int(index, lookup)?;
            let item = usize::try_from(i).ok().and_then(|i| items.get(i));
            return match item {
                Some(item) => Ok(item.clone().into()),
                None => Err(out_of_range(i, items.len(), index.span)),
            };
        }
        ExprKind::Field { value, field } => {
            let Term::Other(Value::Struct(ty, values)) = term(value, lookup)? else {
                return Err(internal(span, "Only a struct has fields"));
            };
            return match ty.field(&field.name) {
                Some((at, _)) => Ok(values[at].clone().into()),
                None => Err(internal(field.span, "This field doesn't exist")),
            };
        }
        ExprKind::New { ty, fields } => {
            let mut values = vec![Value::Nil; ty.fields().len()];
            for (field, value) in fields {
                let value = stored(value, lookup)?;
                match ty.field(&field.name) {
                    Some((at, _)) => values[at] = value,
                    None => return Err(internal(field.span, "This field doesn't exist")),
                }
            }
            Value::Struct(ty, Rc::new(values))
        }
        ExprKind::SortBy { list, field } => match sorted_by(&stored(list, lookup)?, field) {
            Some(sorted) => sorted?,
            None => return Err(internal(span, "This can't be sorted")),
        },
        ExprKind::Slice { list, start, end } => {
            let Term::Other(Value::List(item, items)) = term(list, lookup)? else {
                return Err(internal(span, "Only a list has slices"));
            };
            let (from, to) = (int(start, lookup)?, int(end, lookup)?);
            match slice(from, to, items.len()) {
                Some(range) => Value::List(item, Rc::new(items[range].to_vec())),
                None => return Err(bad_slice(from, to, items.len(), start.span.to(end.span))),
            }
        }
        ExprKind::Call { name, args } if name == "len" && args.len() == 1 => {
            return match term(&args[0], lookup)? {
                Term::Other(Value::List(_, items)) => Ok(Term::Int(items.len() as i128)),
                Term::Other(Value::Map(_, _, pairs)) => Ok(Term::Int(pairs.len() as i128)),
                _ => Err(internal(span, "`len` takes a list or a map")),
            };
        }
        ExprKind::Call { name, args } if name == "keys" && args.len() == 1 => {
            match term(&args[0], lookup)? {
                Term::Other(map @ Value::Map(..)) => map.keys(),
                _ => return Err(internal(span, "`keys` takes a map")),
            }
        }
        ExprKind::Call { name, args } if !args.is_empty() => {
            let mut values = Vec::new();
            for arg in args {
                values.push(stored(arg, lookup)?);
            }
            match builtin::call(name, &values, args[args.len() - 1].span) {
                Some(result) => return Ok(result?.into()),
                None => return Err(internal(span, "This can't be part of a contract")),
            }
        }
        ExprKind::Quantifier { all, header, body } => {
            let mut answer = *all;
            for_each(header, lookup, &mut |lookup| {
                let holds = truth(body, lookup)?;
                answer = if *all { answer && holds } else { answer || holds };
                Ok(())
            })?;
            Value::Bool(answer)
        }
        ExprKind::Sum { value, header, condition } => {
            let mut total = 0i128;
            for_each(header, lookup, &mut |lookup| {
                if let Some(condition) = condition
                    && !truth(condition, lookup)?
                {
                    return Ok(());
                }
                total = total.checked_add(int(value, lookup)?).ok_or_else(|| too_large(span))?;
                Ok(())
            })?;
            return Ok(Term::Int(total));
        }
        ExprKind::Holds { predicate, args } => {
            let mut values = Vec::new();
            for (param, arg) in predicate.params().iter().zip(args) {
                values.push((param.name.as_str(), term(arg, lookup)?));
            }
            let own = |name: &str| values.iter().find(|(other, _)| *other == name).map(|(_, value)| value.clone());
            // What can't be worked out is an error where it is used.
            let answer = truth(predicate.clause(), &own);
            Value::Bool(answer.map_err(|error| explained(Diagnostic { span, ..error }, &[*predicate]))?)
        }
        _ => return Err(internal(span, "This can't be part of a contract")),
    };
    Ok(Term::Other(value))
}

/// A value to put in a list or a map, where an `Int` has its limits.
fn stored(part: &Expr, lookup: Names) -> Result<Value, Diagnostic> {
    term(part, lookup)?.stored().ok_or_else(|| too_large(part.span))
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

/// Goes through what a `forall`, an `exists` or a `sum` does. It goes on even once the answer is
/// known, so an error in any of them counts, as it does for the verifier.
fn for_each(
    header: &Header,
    lookup: Names,
    each: &mut dyn FnMut(Names) -> Result<(), Diagnostic>,
) -> Result<(), Diagnostic> {
    let (list, start, end) = match &header.end {
        Some(end) => (None, int(&header.over, lookup)?, int(end, lookup)?),
        None => {
            let list = items(&header.over, lookup)?;
            let end = list.len() as i128;
            (Some(list), 0, end)
        }
    };
    let mut i = start;
    while i < end {
        let item = list.as_ref().map(|list| Term::from(list[i as usize].clone()));
        each(&|name| {
            if header.index_name() == Some(name) {
                Some(Term::Int(i))
            } else if header.item_name() == Some(name) {
                item.clone()
            } else {
                lookup(name)
            }
        })?;
        i += 1;
    }
    Ok(())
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
        Mod if b == 0 => return Err(Diagnostic::new(Code::E302, span, "Division by zero")),
        Mod => Some(remainder(a, b)),
        Div => unreachable!("`/` always works on Floats"),
        Equal => return Ok(Term::Other(Value::Bool(a == b))),
        NotEqual => return Ok(Term::Other(Value::Bool(a != b))),
        Less => return Ok(Term::Other(Value::Bool(a < b))),
        LessEqual => return Ok(Term::Other(Value::Bool(a <= b))),
        Greater => return Ok(Term::Other(Value::Bool(a > b))),
        GreaterEqual => return Ok(Term::Other(Value::Bool(a >= b))),
        In => return Err(internal(span, "`in` takes a map")),
    };
    number.map(Term::Int).ok_or_else(|| too_large(span))
}

/// `a % b`, with the sign of `b` (D30). It can't overflow.
fn remainder(a: i128, b: i128) -> i128 {
    let r = a.wrapping_rem(b);
    if r != 0 && (r < 0) != (b < 0) { r + b } else { r }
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

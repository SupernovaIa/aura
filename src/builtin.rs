//! The functions that Aura brings (D23, D24, D26): what they are called, and
//! what those about text do. The tree-walker, the contracts, the VM and the
//! verifier all share this, so they can't disagree on what a number looks like.

use std::rc::Rc;

use crate::ast::Type;
use crate::contract::literal;
use crate::diagnostic::{Code, Diagnostic, Span};
use crate::interpreter::Value;

const NAMES: [&str; 10] = [
    "len", "keys", "str", "int", "float", "is_int", "is_float", "split", "join", "input",
];

pub fn is_built_in(name: &str) -> bool {
    NAMES.contains(&name)
}

/// The `Int` in a string: digits, maybe after a `-`.
pub fn int_in(text: &str) -> Option<i64> {
    let digits = text.strip_prefix('-').unwrap_or(text);
    let all = !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit());
    // What is left to fail is a number that doesn't fit.
    if all { text.parse().ok() } else { None }
}

/// The `Float` in a string, written as in Aura or as an `Int`.
pub fn float_in(text: &str) -> Option<f64> {
    let digits = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    let number = text.strip_prefix('-').unwrap_or(text);
    let (number, exponent) = match number.split_once(['e', 'E']) {
        Some((number, exponent)) => (number, exponent.strip_prefix(['+', '-']).unwrap_or(exponent)),
        None => (number, "0"),
    };
    let (whole, decimals) = number.split_once('.').unwrap_or((number, "0"));
    if !digits(whole) || !digits(decimals) || !digits(exponent) {
        return None;
    }
    text.parse().ok().filter(|x: &f64| x.is_finite())
}

/// A `Float` without its decimals, if it fits in an `Int`.
pub fn truncated(x: f64) -> Option<i64> {
    // The limits are exact as Floats, and one past the highest `Int`.
    const LIMIT: f64 = 9_223_372_036_854_775_808.0;
    (-LIMIT..LIMIT).contains(&x).then_some(x as i64)
}

/// The parts of a string, or its characters when the separator is empty.
pub fn split<T: for<'a> From<&'a str>>(text: &str, separator: &str) -> Vec<T> {
    match separator {
        "" => text.chars().map(|c| T::from(c.encode_utf8(&mut [0; 4]))).collect(),
        _ => text.split(separator).map(T::from).collect(),
    }
}

/// The input as `input()` gives it, one string per line.
pub fn lines<T: for<'a> From<&'a str>>(input: &str) -> Vec<T> {
    input.lines().map(T::from).collect()
}

/// `shown` is the value as written in source, and `ty` what it should be.
pub fn not_a_number(shown: &str, ty: &str, span: Span) -> Diagnostic {
    let check = format!("is_{}", ty.to_lowercase());
    Diagnostic::new(Code::E308, span, format!("{} isn't {}", shown, article(ty)))
        .with_help(format!("check it first: `if {}(s) {{ ... }}`", check))
}

fn article(ty: &str) -> String {
    format!("{} {}", if ty.starts_with('I') { "an" } else { "a" }, ty)
}

pub fn too_big(x: f64, span: Span) -> Diagnostic {
    // `1e300`, not 300 digits.
    let message = format!("{:e} doesn't fit in an Int", x);
    Diagnostic::new(Code::E308, span, message)
        .with_help("an Int goes from -9223372036854775808 to 9223372036854775807")
}

pub fn no_input(reason: &str, span: Span) -> Diagnostic {
    Diagnostic::new(Code::E309, span, format!("Could not read the input: {}", reason))
}

/// Call one of the functions about text, `None` if these aren't its arguments.
/// `span` is where the first one is.
pub fn call(name: &str, args: &[Value], span: Span) -> Option<Result<Value, Diagnostic>> {
    Some(Ok(match (name, args) {
        ("str", [value]) => Value::Str(value.to_string()),
        ("int", [Value::Float(x)]) => match truncated(*x) {
            Some(n) => Value::Int(n),
            None => return Some(Err(too_big(*x, span))),
        },
        ("int", [value @ Value::Str(s)]) => match int_in(s) {
            Some(n) => Value::Int(n),
            None => return Some(Err(not_a_number(&literal(value), "Int", span))),
        },
        ("float", [Value::Int(n)]) => Value::Float(*n as f64),
        ("float", [value @ Value::Str(s)]) => match float_in(s) {
            Some(x) => Value::Float(x),
            None => return Some(Err(not_a_number(&literal(value), "Float", span))),
        },
        ("is_int", [Value::Str(s)]) => Value::Bool(int_in(s).is_some()),
        ("is_float", [Value::Str(s)]) => Value::Bool(float_in(s).is_some()),
        ("split", [Value::Str(text), Value::Str(separator)]) => {
            texts(split(text, separator))
        }
        ("join", [Value::List(_, parts), Value::Str(separator)]) => {
            let parts: Vec<String> = parts.iter().map(Value::to_string).collect();
            Value::Str(parts.join(separator))
        }
        _ => return None,
    }))
}

/// A list of strings.
pub fn texts(parts: Vec<String>) -> Value {
    Value::List(Type::String, Rc::new(parts.into_iter().map(Value::Str).collect()))
}

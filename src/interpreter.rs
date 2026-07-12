//! Tree-walking interpreter: evaluates the AST directly.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;

use crate::ast::{BinaryOp, Expr, Stmt, UnaryOp};

#[derive(Debug, Clone)]
pub enum Value {
    Int(i64),
    Float(f64),
    Str(String),
    Bool(bool),
    Nil,
}

/// Equality promotes across the numeric types (`1 == 1.0` is true), matching
/// the promotion used by ordering comparisons. Values of unrelated types are
/// simply unequal rather than an error. (Provisional until Q8 is decided.)
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) => a == b,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Nil, Value::Nil) => true,
            // Any pair involving a Float (or an Int/Float mix) compares as f64.
            _ => match (self.as_f64(), other.as_f64()) {
                (Some(a), Some(b)) => a == b,
                _ => false,
            },
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Int(n) => write!(f, "{}", n),
            // Print an integral float with a trailing ".0" so it stays visibly
            // distinct from an Int (e.g. `5.0`, not `5`).
            Value::Float(x) if x.is_finite() && x.fract() == 0.0 => write!(f, "{:.1}", x),
            Value::Float(x) => write!(f, "{}", x),
            Value::Str(s) => write!(f, "{}", s),
            Value::Bool(b) => write!(f, "{}", b),
            Value::Nil => write!(f, "nil"),
        }
    }
}

impl Value {
    /// Truthiness rules: `nil` and `false` are falsy; everything else is truthy.
    fn is_truthy(&self) -> bool {
        !matches!(self, Value::Nil | Value::Bool(false))
    }

    /// A numeric view as `f64`, used for promotion in mixed arithmetic and for
    /// comparisons. Non-numeric values return `None`.
    fn as_f64(&self) -> Option<f64> {
        match self {
            Value::Int(n) => Some(*n as f64),
            Value::Float(x) => Some(*x),
            _ => None,
        }
    }

    fn type_name(&self) -> &'static str {
        match self {
            Value::Int(_) => "Int",
            Value::Float(_) => "Float",
            Value::Str(_) => "String",
            Value::Bool(_) => "Bool",
            Value::Nil => "nil",
        }
    }
}

#[derive(Default)]
pub struct Interpreter {
    env: HashMap<String, Value>,
}

impl Interpreter {
    pub fn new() -> Self {
        Interpreter::default()
    }

    pub fn run(&mut self, statements: &[Stmt]) -> Result<(), String> {
        for stmt in statements {
            self.execute(stmt)?;
        }
        Ok(())
    }

    fn execute(&mut self, stmt: &Stmt) -> Result<(), String> {
        match stmt {
            Stmt::Print(expr) => {
                let value = self.evaluate(expr)?;
                println!("{}", value);
            }
            Stmt::Assign { name, value } => {
                let value = self.evaluate(value)?;
                self.env.insert(name.clone(), value);
            }
            Stmt::Expression(expr) => {
                self.evaluate(expr)?;
            }
        }
        Ok(())
    }

    /// Evaluate an expression and return its runtime value.
    pub fn evaluate(&mut self, expr: &Expr) -> Result<Value, String> {
        match expr {
            Expr::Int(n) => Ok(Value::Int(*n)),
            Expr::Float(x) => Ok(Value::Float(*x)),
            Expr::Str(s) => Ok(Value::Str(s.clone())),
            Expr::Bool(b) => Ok(Value::Bool(*b)),
            Expr::Nil => Ok(Value::Nil),
            Expr::Variable(name) => self
                .env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("Undefined variable '{}'", name)),
            Expr::Grouping(inner) => self.evaluate(inner),
            Expr::Unary { op, right } => {
                let right = self.evaluate(right)?;
                match op {
                    UnaryOp::Negate => match right {
                        Value::Int(n) => n
                            .checked_neg()
                            .map(Value::Int)
                            .ok_or_else(|| "integer overflow".to_string()),
                        Value::Float(x) => Ok(Value::Float(-x)),
                        other => Err(format!("Cannot negate {}", other.type_name())),
                    },
                    UnaryOp::Not => Ok(Value::Bool(!right.is_truthy())),
                }
            }
            Expr::Binary { left, op, right } => {
                let left = self.evaluate(left)?;
                let right = self.evaluate(right)?;
                Self::binary(&left, *op, &right)
            }
        }
    }

    fn binary(left: &Value, op: BinaryOp, right: &Value) -> Result<Value, String> {
        use BinaryOp::*;
        match op {
            Add => Self::add(left, right),
            Sub => Self::arithmetic(left, right, i64::checked_sub, |a, b| a - b, "subtract"),
            Mul => Self::arithmetic(left, right, i64::checked_mul, |a, b| a * b, "multiply"),
            Div => Self::true_div(left, right),
            FloorDiv => Self::floor_div(left, right),
            Equal => Ok(Value::Bool(left == right)),
            NotEqual => Ok(Value::Bool(left != right)),
            Less => Self::compare(left, right, |o| o == Ordering::Less),
            LessEqual => Self::compare(left, right, |o| o != Ordering::Greater),
            Greater => Self::compare(left, right, |o| o == Ordering::Greater),
            GreaterEqual => Self::compare(left, right, |o| o != Ordering::Less),
        }
    }

    /// `+`: numeric addition (with Int→Float promotion) or string concatenation.
    fn add(left: &Value, right: &Value) -> Result<Value, String> {
        match (left, right) {
            (Value::Str(a), Value::Str(b)) => Ok(Value::Str(format!("{}{}", a, b))),
            (Value::Str(_), _) | (_, Value::Str(_)) => Err(format!(
                "Cannot add {} and {}",
                left.type_name(),
                right.type_name()
            )),
            _ => Self::arithmetic(left, right, i64::checked_add, |a, b| a + b, "add"),
        }
    }

    /// Shared arithmetic for `+ - *`: Int op Int stays Int (overflow is an
    /// error); any Float operand promotes both to Float.
    fn arithmetic(
        left: &Value,
        right: &Value,
        int_op: fn(i64, i64) -> Option<i64>,
        float_op: impl Fn(f64, f64) -> f64,
        verb: &str,
    ) -> Result<Value, String> {
        match (left, right) {
            (Value::Int(a), Value::Int(b)) => int_op(*a, *b)
                .map(Value::Int)
                .ok_or_else(|| "integer overflow".to_string()),
            _ => match (left.as_f64(), right.as_f64()) {
                (Some(a), Some(b)) => Ok(Value::Float(float_op(a, b))),
                _ => Err(format!(
                    "Cannot {} {} and {}",
                    verb,
                    left.type_name(),
                    right.type_name()
                )),
            },
        }
    }

    /// `/`: always true division, always yields a Float (Python model).
    fn true_div(left: &Value, right: &Value) -> Result<Value, String> {
        match (left.as_f64(), right.as_f64()) {
            (Some(_), Some(b)) if b == 0.0 => Err("Division by zero".to_string()),
            (Some(a), Some(b)) => Ok(Value::Float(a / b)),
            _ => Err(format!(
                "Cannot divide {} and {}",
                left.type_name(),
                right.type_name()
            )),
        }
    }

    /// `//`: floor division. Int // Int → Int; any Float operand → floored Float.
    fn floor_div(left: &Value, right: &Value) -> Result<Value, String> {
        match (left, right) {
            (Value::Int(a), Value::Int(b)) => {
                if *b == 0 {
                    return Err("Division by zero".to_string());
                }
                // checked_div rejects i64::MIN / -1; after it succeeds, `%` is safe.
                let q = a
                    .checked_div(*b)
                    .ok_or_else(|| "integer overflow".to_string())?;
                let r = a % b;
                // Adjust toward negative infinity when the remainder's sign
                // differs from the divisor's (that's what "floor" requires).
                let q = if r != 0 && (r < 0) != (*b < 0) {
                    q - 1
                } else {
                    q
                };
                Ok(Value::Int(q))
            }
            _ => match (left.as_f64(), right.as_f64()) {
                (Some(_), Some(b)) if b == 0.0 => Err("Division by zero".to_string()),
                (Some(a), Some(b)) => Ok(Value::Float((a / b).floor())),
                _ => Err(format!(
                    "Cannot floor-divide {} and {}",
                    left.type_name(),
                    right.type_name()
                )),
            },
        }
    }

    /// Ordering comparisons (`< <= > >=`) are numeric only, with promotion.
    fn compare(
        left: &Value,
        right: &Value,
        pred: impl Fn(Ordering) -> bool,
    ) -> Result<Value, String> {
        match (left.as_f64(), right.as_f64()) {
            (Some(a), Some(b)) => match a.partial_cmp(&b) {
                Some(ord) => Ok(Value::Bool(pred(ord))),
                None => Err("Cannot compare NaN".to_string()),
            },
            _ => Err(format!(
                "Cannot compare {} and {}",
                left.type_name(),
                right.type_name()
            )),
        }
    }
}

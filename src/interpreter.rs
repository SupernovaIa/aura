//! Tree-walking interpreter: evaluates the AST directly.

use std::collections::HashMap;
use std::fmt;

use crate::ast::{BinaryOp, Expr, Stmt, UnaryOp};

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Number(f64),
    Str(String),
    Bool(bool),
    Nil,
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Number(n) => write!(f, "{}", n),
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
    /// Used by the REPL to echo the result of a bare expression.
    pub fn evaluate(&mut self, expr: &Expr) -> Result<Value, String> {
        match expr {
            Expr::Number(n) => Ok(Value::Number(*n)),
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
                        Value::Number(n) => Ok(Value::Number(-n)),
                        other => Err(format!("Cannot negate {:?}", other)),
                    },
                    UnaryOp::Not => Ok(Value::Bool(!right.is_truthy())),
                }
            }
            Expr::Binary { left, op, right } => {
                let left = self.evaluate(left)?;
                let right = self.evaluate(right)?;
                self.binary(&left, *op, &right)
            }
        }
    }

    fn binary(&self, left: &Value, op: BinaryOp, right: &Value) -> Result<Value, String> {
        use BinaryOp::*;
        match op {
            Add => match (left, right) {
                (Value::Number(a), Value::Number(b)) => Ok(Value::Number(a + b)),
                // `+` also concatenates strings.
                (Value::Str(a), Value::Str(b)) => Ok(Value::Str(format!("{}{}", a, b))),
                _ => Err(format!("Cannot add {} and {}", left, right)),
            },
            Sub => Self::arithmetic(left, right, |a, b| a - b),
            Mul => Self::arithmetic(left, right, |a, b| a * b),
            Div => match (left, right) {
                (Value::Number(_), Value::Number(b)) if *b == 0.0 => {
                    Err("Division by zero".to_string())
                }
                _ => Self::arithmetic(left, right, |a, b| a / b),
            },
            Equal => Ok(Value::Bool(left == right)),
            NotEqual => Ok(Value::Bool(left != right)),
            Less => Self::compare(left, right, |a, b| a < b),
            LessEqual => Self::compare(left, right, |a, b| a <= b),
            Greater => Self::compare(left, right, |a, b| a > b),
            GreaterEqual => Self::compare(left, right, |a, b| a >= b),
        }
    }

    fn arithmetic(
        left: &Value,
        right: &Value,
        f: impl Fn(f64, f64) -> f64,
    ) -> Result<Value, String> {
        match (left, right) {
            (Value::Number(a), Value::Number(b)) => Ok(Value::Number(f(*a, *b))),
            _ => Err(format!("Cannot do arithmetic on {} and {}", left, right)),
        }
    }

    fn compare(
        left: &Value,
        right: &Value,
        f: impl Fn(f64, f64) -> bool,
    ) -> Result<Value, String> {
        match (left, right) {
            (Value::Number(a), Value::Number(b)) => Ok(Value::Bool(f(*a, *b))),
            _ => Err(format!("Cannot compare {} and {}", left, right)),
        }
    }
}

//! Tree-walking interpreter: evaluates the AST directly.
//!
//! It stays as Aura's reference implementation once the compiler exists (D10),
//! so it keeps its own runtime type checks even though the checker runs first
//! (D17).

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

use crate::ast::{BinaryOp, Expr, Function, LogicalOp, Type, UnaryOp};
use crate::checker::Global;

/// How deep calls may nest before it is reported as an error instead of
/// overflowing the native stack. `main` runs the interpreter on a thread with
/// a stack big enough for this depth.
pub const MAX_CALL_DEPTH: usize = 10_000;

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
/// simply unequal; the checker rejects comparing them before running (D17).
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
        self.ty().name()
    }

    pub fn ty(&self) -> Type {
        match self {
            Value::Int(_) => Type::Int,
            Value::Float(_) => Type::Float,
            Value::Str(_) => Type::String,
            Value::Bool(_) => Type::Bool,
            Value::Nil => Type::Nil,
        }
    }

    fn has_type(&self, ty: Type) -> bool {
        matches!(
            (self, ty),
            (Value::Int(_), Type::Int)
                | (Value::Float(_), Type::Float)
                | (Value::Str(_), Type::String)
                | (Value::Bool(_), Type::Bool)
                | (Value::Nil, Type::Nil)
        )
    }
}

/// Why evaluation stopped early: a jump or an error. `break` and `continue`
/// travel up through blocks and `if`s until a loop catches them; `return`
/// travels up to the function call.
enum Signal {
    Break,
    Continue,
    Return(Value),
    Error(String),
}

impl From<String> for Signal {
    fn from(message: String) -> Self {
        Signal::Error(message)
    }
}

type Eval = Result<Value, Signal>;

struct Binding {
    value: Value,
    mutable: bool,
}

pub struct Interpreter {
    /// Lexical scopes, innermost last. The first one is the global scope,
    /// which persists across REPL inputs.
    scopes: Vec<HashMap<String, Binding>>,
    /// Declared functions. They live outside the scopes: functions are not
    /// values (D16).
    functions: HashMap<String, Rc<Function>>,
    /// How many calls are in progress.
    depth: usize,
    /// When set, `print` writes here instead of stdout (used by tests).
    captured: Option<String>,
}

impl Default for Interpreter {
    fn default() -> Self {
        Interpreter {
            scopes: vec![HashMap::new()],
            functions: HashMap::new(),
            depth: 0,
            captured: None,
        }
    }
}

impl Interpreter {
    pub fn new() -> Self {
        Interpreter::default()
    }

    /// An interpreter whose `print` output is collected, read with `output`.
    #[cfg(test)]
    pub fn capturing() -> Self {
        Interpreter {
            captured: Some(String::new()),
            ..Interpreter::default()
        }
    }

    #[cfg(test)]
    pub fn output(&self) -> &str {
        self.captured.as_deref().unwrap_or("")
    }

    /// The global bindings, for checking the next REPL input against them.
    pub fn globals(&self) -> Vec<Global> {
        self.scopes[0]
            .iter()
            .map(|(name, binding)| Global {
                name: name.clone(),
                ty: binding.value.ty(),
                mutable: binding.mutable,
            })
            .collect()
    }

    /// The declared functions, for the same reason.
    pub fn functions(&self) -> Vec<Rc<Function>> {
        self.functions.values().cloned().collect()
    }

    /// Run top-level items in the global scope and return the last value.
    /// Functions are registered first, so they can be called before their
    /// declaration (D16).
    pub fn run(&mut self, items: &[Expr]) -> Result<Value, String> {
        for item in items {
            if let Expr::Function(function) = item {
                if self.functions.contains_key(&function.name) {
                    return Err(format!(
                        "Function '{}' is already declared",
                        function.name
                    ));
                }
                self.functions
                    .insert(function.name.clone(), Rc::clone(function));
            }
        }

        let mut last = Value::Nil;
        for item in items {
            last = self.evaluate(item).map_err(|signal| match signal {
                Signal::Error(message) => message,
                // The parser rejects these outside loops; kept for safety.
                Signal::Break => "`break` outside a loop".to_string(),
                Signal::Continue => "`continue` outside a loop".to_string(),
                Signal::Return(_) => "`return` outside a function".to_string(),
            })?;
        }
        Ok(last)
    }

    fn evaluate(&mut self, expr: &Expr) -> Eval {
        match expr {
            Expr::Int(n) => Ok(Value::Int(*n)),
            Expr::Float(x) => Ok(Value::Float(*x)),
            Expr::Str(s) => Ok(Value::Str(s.clone())),
            Expr::Bool(b) => Ok(Value::Bool(*b)),
            Expr::Nil => Ok(Value::Nil),
            Expr::Variable(name) => match self.lookup(name) {
                Ok(binding) => Ok(binding.value.clone()),
                Err(_) if self.functions.contains_key(name) => Err(format!(
                    "'{}' is a function, not a value: call it with {}(...)",
                    name, name
                )
                .into()),
                Err(e) => Err(e.into()),
            },
            Expr::Grouping(inner) => self.evaluate(inner),
            Expr::Unary { op, right } => {
                let right = self.evaluate(right)?;
                match op {
                    UnaryOp::Negate => match right {
                        Value::Int(n) => n
                            .checked_neg()
                            .map(Value::Int)
                            .ok_or_else(|| "integer overflow".to_string().into()),
                        Value::Float(x) => Ok(Value::Float(-x)),
                        other => Err(format!("Cannot negate {}", other.type_name()).into()),
                    },
                    UnaryOp::Not => Ok(Value::Bool(!Self::expect_bool(&right, "`not`")?)),
                }
            }
            Expr::Binary { left, op, right } => {
                let left = self.evaluate(left)?;
                let right = self.evaluate(right)?;
                Ok(Self::binary(&left, *op, &right)?)
            }
            Expr::Logical { left, op, right } => {
                let (name, short_circuit_on) = match op {
                    LogicalOp::And => ("`and`", false),
                    LogicalOp::Or => ("`or`", true),
                };
                let left = Self::expect_bool(&self.evaluate(left)?, name)?;
                if left == short_circuit_on {
                    return Ok(Value::Bool(left));
                }
                let right = Self::expect_bool(&self.evaluate(right)?, name)?;
                Ok(Value::Bool(right))
            }
            Expr::Print(value) => {
                let value = self.evaluate(value)?;
                match &mut self.captured {
                    Some(buffer) => {
                        buffer.push_str(&value.to_string());
                        buffer.push('\n');
                    }
                    None => println!("{}", value),
                }
                Ok(Value::Nil)
            }
            Expr::Declare {
                name,
                mutable,
                value,
            } => {
                let value = self.evaluate(value)?;
                let scope = self.scopes.last_mut().expect("there is always a scope");
                if scope.contains_key(name) {
                    return Err(format!("'{}' is already declared in this block", name).into());
                }
                scope.insert(
                    name.clone(),
                    Binding {
                        value,
                        mutable: *mutable,
                    },
                );
                Ok(Value::Nil)
            }
            Expr::Assign { name, value } => {
                let value = self.evaluate(value)?;
                let binding = self.lookup_mut(name)?;
                if !binding.mutable {
                    return Err(format!(
                        "Cannot assign to '{}': it was declared with `let` (use `var` to make it mutable)",
                        name
                    )
                    .into());
                }
                // A binding keeps its type (D11). The checker enforces it
                // first; this is the reference interpreter's own check.
                if binding.value.type_name() != value.type_name() {
                    return Err(format!(
                        "Cannot assign a {} to '{}', which holds a {}",
                        value.type_name(),
                        name,
                        binding.value.type_name()
                    )
                    .into());
                }
                binding.value = value;
                Ok(Value::Nil)
            }
            Expr::Block(items) => {
                self.scopes.push(HashMap::new());
                let result = self.block_items(items);
                self.scopes.pop();
                result
            }
            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let condition = Self::expect_bool(&self.evaluate(condition)?, "An `if` condition")?;
                match else_branch {
                    Some(else_branch) => {
                        if condition {
                            self.evaluate(then_branch)
                        } else {
                            self.evaluate(else_branch)
                        }
                    }
                    // Without `else` the `if` is always `nil` (D15).
                    None => {
                        if condition {
                            self.evaluate(then_branch)?;
                        }
                        Ok(Value::Nil)
                    }
                }
            }
            Expr::While {
                condition,
                invariant,
                body,
            } => {
                loop {
                    // The invariant must hold every time the loop reaches its
                    // condition: before the first iteration and after each one.
                    if let Some(invariant) = invariant {
                        let holds =
                            Self::expect_bool(&self.evaluate(invariant)?, "A loop invariant")?;
                        if !holds {
                            return Err("Loop invariant violated".to_string().into());
                        }
                    }
                    let keep_going =
                        Self::expect_bool(&self.evaluate(condition)?, "A `while` condition")?;
                    if !keep_going {
                        break;
                    }
                    match self.evaluate(body) {
                        Ok(_) | Err(Signal::Continue) => {}
                        Err(Signal::Break) => break,
                        Err(error) => return Err(error),
                    }
                }
                Ok(Value::Nil)
            }
            Expr::Break => Err(Signal::Break),
            Expr::Continue => Err(Signal::Continue),
            // Registered by `run` before anything executes.
            Expr::Function(_) => Ok(Value::Nil),
            Expr::Return(value) => {
                let value = match value {
                    Some(value) => self.evaluate(value)?,
                    None => Value::Nil,
                };
                Err(Signal::Return(value))
            }
            Expr::Call { name, args } => self.call(name, args),
        }
    }

    fn call(&mut self, name: &str, args: &[Expr]) -> Eval {
        let function = match self.functions.get(name) {
            Some(function) => Rc::clone(function),
            None => return Err(format!("Undefined function '{}'", name).into()),
        };

        if args.len() != function.params.len() {
            return Err(format!(
                "'{}' takes {} argument{}, got {}",
                name,
                function.params.len(),
                if function.params.len() == 1 { "" } else { "s" },
                args.len()
            )
            .into());
        }

        // Arguments are evaluated in the caller's scope, left to right.
        let mut frame = HashMap::new();
        for (param, arg) in function.params.iter().zip(args) {
            let value = self.evaluate(arg)?;
            if !value.has_type(param.ty) {
                return Err(format!(
                    "Argument '{}' of '{}' must be {}, found {}",
                    param.name,
                    name,
                    param.ty.name(),
                    value.type_name()
                )
                .into());
            }
            // Parameters are immutable, like `let` (D16).
            frame.insert(
                param.name.clone(),
                Binding {
                    value,
                    mutable: false,
                },
            );
        }

        if self.depth >= MAX_CALL_DEPTH {
            return Err(format!(
                "Too many nested calls (more than {}) while calling '{}'",
                MAX_CALL_DEPTH, name
            )
            .into());
        }

        // A function sees only its parameters and the other functions (D16):
        // the caller's scopes are set aside while its body runs.
        let caller_scopes = std::mem::replace(&mut self.scopes, vec![frame]);
        self.depth += 1;
        let result = self.evaluate(&function.body);
        self.depth -= 1;
        self.scopes = caller_scopes;

        let value = match result {
            Ok(value) | Err(Signal::Return(value)) => value,
            Err(error) => return Err(error),
        };
        if !value.has_type(function.return_type) {
            return Err(if function.return_type == Type::Nil {
                format!(
                    "'{}' has no return type but returns {}: add `-> {}` to its signature",
                    name,
                    value.type_name(),
                    value.type_name()
                )
            } else {
                format!(
                    "'{}' must return {}, but returned {}",
                    name,
                    function.return_type.name(),
                    value.type_name()
                )
            }
            .into());
        }
        Ok(value)
    }

    /// The value of a block is its last item; an empty block is `nil`.
    fn block_items(&mut self, items: &[Expr]) -> Eval {
        let mut last = Value::Nil;
        for item in items {
            last = self.evaluate(item)?;
        }
        Ok(last)
    }

    fn lookup(&self, name: &str) -> Result<&Binding, String> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .ok_or_else(|| Self::undefined(name))
    }

    fn lookup_mut(&mut self, name: &str) -> Result<&mut Binding, String> {
        self.scopes
            .iter_mut()
            .rev()
            .find_map(|scope| scope.get_mut(name))
            .ok_or_else(|| Self::undefined(name))
    }

    fn undefined(name: &str) -> String {
        format!(
            "Undefined variable '{}' (declare it with `let` or `var`)",
            name
        )
    }

    /// Conditions and logical operators take a `Bool`: there is no
    /// truthiness (D15).
    fn expect_bool(value: &Value, what: &str) -> Result<bool, String> {
        match value {
            Value::Bool(b) => Ok(*b),
            other => Err(format!("{} must be a Bool, found {}", what, other.type_name())),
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

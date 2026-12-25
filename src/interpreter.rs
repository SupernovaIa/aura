//! Tree-walking interpreter: evaluates the AST directly.
//!
//! It runs the REPL, and it is the reference the VM is tested against (D22),
//! so it keeps its own runtime type checks even though the checker runs first
//! (D17).

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

use crate::ast::{
    BinaryOp, Expr, ExprKind, FieldName, Function, Header, Known, LogicalOp, Step, Struct, Type, UnaryOp,
};
use crate::builtin;
use crate::checker::Global;
use crate::contract;
use crate::diagnostic::{Code, Diagnostic, Span};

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
    /// The type of its items and the items. Copying one only copies the
    /// reference: whoever changes it makes its own copy first, if needed.
    List(Type, Rc<Vec<Value>>),
    /// The types of its keys and its values, and the pairs, in the order in
    /// which each key was added. Finding one looks at them all: it is simple,
    /// and the VM is the fast one.
    Map(Type, Type, Rc<Vec<(Value, Value)>>),
    /// The values of the fields, in the order of the declaration.
    Struct(&'static Struct, Rc<Vec<Value>>),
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
            (Value::List(_, a), Value::List(_, b)) => a == b,
            (Value::Struct(_, a), Value::Struct(_, b)) => a == b,
            // The same pairs, in any order.
            (Value::Map(_, _, a), Value::Map(_, _, b)) => {
                a.len() == b.len() && a.iter().all(|pair| b.contains(pair))
            }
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
            Value::List(_, items) => {
                write!(f, "[")?;
                for (i, item) in items.iter().enumerate() {
                    let comma = if i > 0 { ", " } else { "" };
                    write!(f, "{}{}", comma, contract::literal(item))?;
                }
                write!(f, "]")
            }
            Value::Map(_, _, pairs) if pairs.is_empty() => write!(f, "[:]"),
            Value::Map(_, _, pairs) => {
                write!(f, "[")?;
                for (i, (key, value)) in pairs.iter().enumerate() {
                    let comma = if i > 0 { ", " } else { "" };
                    write!(f, "{}{}: {}", comma, contract::literal(key), contract::literal(value))?;
                }
                write!(f, "]")
            }
            Value::Struct(ty, values) => {
                write!(f, "{}(", ty.name)?;
                for (i, (field, value)) in ty.fields().iter().zip(values.iter()).enumerate() {
                    let comma = if i > 0 { ", " } else { "" };
                    write!(f, "{}{}: {}", comma, field.name, contract::literal(value))?;
                }
                write!(f, ")")
            }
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

    fn type_name(&self) -> String {
        self.ty().name()
    }

    pub fn ty(&self) -> Type {
        match self {
            Value::Int(_) => Type::Int,
            Value::Float(_) => Type::Float,
            Value::Str(_) => Type::String,
            Value::Bool(_) => Type::Bool,
            Value::Nil => Type::Nil,
            Value::List(item, _) => Type::list(*item),
            Value::Map(key, value, _) => Type::map(*key, *value),
            Value::Struct(ty, _) => Type::Struct(ty),
        }
    }

    /// The keys of a map, as a list. Nothing for anything else.
    pub fn keys(&self) -> Value {
        match self {
            Value::Map(ty, _, pairs) => {
                let keys = pairs.iter().map(|(key, _)| key.clone()).collect();
                Value::List(*ty, Rc::new(keys))
            }
            _ => Value::Nil,
        }
    }

    fn has_type(&self, ty: Type) -> bool {
        match (self, ty) {
            (Value::Nil, Type::Maybe(_)) => true,
            _ => self.ty() == ty.sure(),
        }
    }
}

/// Why evaluation stopped early: a jump or an error. `break` and `continue`
/// travel up through blocks and `if`s until a loop catches them; `return`
/// travels up to the function call.
enum Signal {
    Break,
    Continue,
    Return(Value),
    Error(Diagnostic),
}

impl From<Diagnostic> for Signal {
    fn from(diagnostic: Diagnostic) -> Self {
        Signal::Error(diagnostic)
    }
}

type Eval = Result<Value, Signal>;

/// What an operator helper reports, before it knows where it is.
pub type Op = Result<Value, (Code, String)>;

/// A type error at runtime. The checker should have caught it first (D17),
/// so reaching one is a bug in Aura.
fn internal(span: Span, message: impl Into<String>) -> Signal {
    Signal::Error(
        Diagnostic::new(Code::E300, span, message)
            .with_help("this is a bug in Aura: the type checker should have caught it"),
    )
}

/// `sort(list, field)`, `None` if this isn't a list of structs with it.
pub fn sorted_by(list: &Value, field: &FieldName) -> Option<Result<Value, Diagnostic>> {
    let Value::List(ty @ Type::Struct(of), items) = list else { return None };
    let (at, _) = of.field(&field.name)?;
    let sorted = builtin::sort(items.to_vec(), Some(at), field.span);
    Some(sorted.map(|items| Value::List(*ty, Rc::new(items))))
}

/// Where the value of a key goes in a map, adding the key at the end if it is
/// new.
pub fn put(pairs: &mut Vec<(Value, Value)>, key: Value) -> &mut Value {
    let i = pairs.iter().position(|(other, _)| *other == key).unwrap_or_else(|| {
        pairs.push((key, Value::Nil));
        pairs.len() - 1
    });
    &mut pairs[i].1
}

/// `key` as it is written in source.
pub fn missing_key(key: &str, span: Span) -> Diagnostic {
    Diagnostic::new(Code::E307, span, format!("The map has no key {}", key))
        .with_help("check it first: `if k in m { ... }`")
}

pub fn out_of_range(index: impl fmt::Display, len: usize, span: Span) -> Diagnostic {
    let message = format!("Index {} is out of range for {}", index, builtin::items(len));
    let diagnostic = Diagnostic::new(Code::E306, span, message);
    match len {
        0 => diagnostic,
        n => diagnostic.with_help(format!("indexes go from 0 to {}", n - 1)),
    }
}

pub fn too_many_calls(name: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::E304,
        span,
        format!(
            "Too many nested calls (more than {}) while calling '{}'",
            MAX_CALL_DEPTH, name
        ),
    )
    .with_help("check that the recursion reaches a case that stops it")
}

struct Binding {
    value: Value,
    ty: Type,
    mutable: bool,
}

pub struct Interpreter {
    /// Lexical scopes, innermost last. The first one is the global scope,
    /// which persists across REPL inputs.
    scopes: Vec<HashMap<String, Binding>>,
    /// Declared functions. They live outside the scopes: functions are not
    /// values (D16).
    functions: HashMap<String, Rc<Function>>,
    /// Declared structs and predicates, for the parser of the next REPL input.
    pub known: Known,
    /// How many calls are in progress.
    depth: usize,
    /// Skip contracts, as the VM does (used by tests to compare them).
    trusting: bool,
    /// When set, `print` writes here instead of stdout (used by tests).
    captured: Option<String>,
    /// What `input` reads. The REPL has none: its input is the program.
    input: Option<String>,
}

impl Default for Interpreter {
    fn default() -> Self {
        Interpreter {
            scopes: vec![HashMap::new()],
            functions: HashMap::new(),
            known: Known::default(),
            depth: 0,
            trusting: false,
            captured: None,
            input: None,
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
            input: Some(crate::vm_tests::INPUT.to_string()),
            ..Interpreter::default()
        }
    }

    #[cfg(test)]
    pub fn trusting() -> Self {
        Interpreter {
            trusting: true,
            ..Interpreter::capturing()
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
                ty: binding.ty,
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
    pub fn run(&mut self, items: &[Expr]) -> Result<Value, Diagnostic> {
        for item in items {
            if let ExprKind::Function(function) = &item.kind {
                if self.functions.contains_key(&function.name) {
                    return Err(Diagnostic::new(
                        Code::E213,
                        function.name_span,
                        format!("Function '{}' is already declared", function.name),
                    ));
                }
                self.functions
                    .insert(function.name.clone(), Rc::clone(function));
            }
        }

        for item in items {
            match item.kind {
                ExprKind::Struct(ty) => self.known.structs.push(ty),
                ExprKind::Predicate(predicate) => self.known.predicates.push(predicate),
                _ => {}
            }
        }

        let mut last = Value::Nil;
        for item in items {
            last = self.evaluate(item).map_err(|signal| match signal {
                Signal::Error(diagnostic) => diagnostic,
                // The parser rejects these outside loops and functions.
                Signal::Break => Diagnostic::new(Code::E107, item.span, "`break` outside a loop"),
                Signal::Continue => {
                    Diagnostic::new(Code::E107, item.span, "`continue` outside a loop")
                }
                Signal::Return(_) => {
                    Diagnostic::new(Code::E108, item.span, "`return` outside a function")
                }
            })?;
        }
        Ok(last)
    }

    fn evaluate(&mut self, expr: &Expr) -> Eval {
        let span = expr.span;
        match &expr.kind {
            ExprKind::Int(n) => Ok(Value::Int(*n)),
            ExprKind::Float(x) => Ok(Value::Float(*x)),
            ExprKind::Str(s) => Ok(Value::Str(s.clone())),
            ExprKind::Bool(b) => Ok(Value::Bool(*b)),
            ExprKind::Nil => Ok(Value::Nil),
            ExprKind::Variable(name) => match self.lookup(name) {
                Some(binding) => Ok(binding.value.clone()),
                None => Err(internal(span, format!("Undefined variable '{}'", name))),
            },
            ExprKind::Grouping(inner) => self.evaluate(inner),
            ExprKind::Unary { op, right } => {
                let right = self.evaluate(right)?;
                match op {
                    UnaryOp::Negate => match right {
                        Value::Int(n) => n.checked_neg().map(Value::Int).ok_or_else(|| {
                            Diagnostic::new(Code::E301, span, "Integer overflow").into()
                        }),
                        Value::Float(x) => Ok(Value::Float(-x)),
                        other => Err(internal(span, format!("Cannot negate {}", other.type_name()))),
                    },
                    UnaryOp::Not => Ok(Value::Bool(!Self::expect_bool(&right, span, "`not`")?)),
                }
            }
            ExprKind::Binary { left, op, right } => {
                let left = self.evaluate(left)?;
                let right = self.evaluate(right)?;
                Self::binary(&left, *op, &right).map_err(|(code, message)| match code {
                    Code::E300 => internal(span, message),
                    code => Diagnostic::new(code, span, message).into(),
                })
            }
            ExprKind::Logical { left, op, right } => {
                let (name, short_circuit_on) = match op {
                    LogicalOp::And => ("`and`", false),
                    LogicalOp::Or => ("`or`", true),
                };
                let left = Self::expect_bool(&self.evaluate(left)?, span, name)?;
                if left == short_circuit_on {
                    return Ok(Value::Bool(left));
                }
                let right = Self::expect_bool(&self.evaluate(right)?, span, name)?;
                Ok(Value::Bool(right))
            }
            ExprKind::Print(value) => {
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
            ExprKind::Assert(clause) => {
                if !self.holds(clause)? {
                    let message = format!(
                        "This `assert {}` failed{}",
                        contract::text(clause),
                        self.values_in(clause)
                    );
                    let error = Diagnostic::new(Code::E407, clause.span, message);
                    return Err(contract::explained(error, &contract::predicates(clause)).into());
                }
                Ok(Value::Nil)
            }
            ExprKind::Declare {
                name,
                mutable,
                value,
                ty,
                ..
            } => {
                let value = self.evaluate(value)?;
                let ty = ty.get().copied().unwrap_or(Type::Nil);
                let scope = self.scopes.last_mut().expect("there is always a scope");
                if scope.contains_key(name) {
                    return Err(internal(span, format!("'{}' is already declared in this block", name)));
                }
                scope.insert(
                    name.clone(),
                    Binding {
                        value,
                        ty,
                        mutable: *mutable,
                    },
                );
                Ok(Value::Nil)
            }
            ExprKind::Assign { name, value } => {
                let value = self.evaluate(value)?;
                let Some(binding) = self.lookup_mut(name) else {
                    return Err(internal(span, format!("Undefined variable '{}'", name)));
                };
                if !binding.mutable {
                    return Err(internal(span, format!("Cannot assign to '{}': it is immutable", name)));
                }
                // A binding keeps its type (D11). The checker enforces it
                // first; this is the reference interpreter's own check.
                if !value.has_type(binding.ty) {
                    let message = format!(
                        "Cannot assign a {} to '{}', which holds a {}",
                        value.type_name(),
                        name,
                        binding.ty.name()
                    );
                    return Err(internal(span, message));
                }
                binding.value = value;
                Ok(Value::Nil)
            }
            ExprKind::Block(items) => {
                self.scopes.push(HashMap::new());
                let result = self.block_items(items);
                self.scopes.pop();
                result
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let condition =
                    Self::expect_bool(&self.evaluate(condition)?, condition.span, "An `if` condition")?;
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
            ExprKind::While {
                condition,
                invariants,
                body,
            } => {
                loop {
                    // The invariants must hold every time the loop reaches its
                    // condition: before the first iteration and after each one.
                    for invariant in invariants {
                        if !self.holds(invariant)? {
                            let error = Diagnostic::new(Code::E303, invariant.span, "Loop invariant violated");
                            return Err(contract::explained(error, &contract::predicates(invariant)).into());
                        }
                    }
                    let keep_going = Self::expect_bool(
                        &self.evaluate(condition)?,
                        condition.span,
                        "A `while` condition",
                    )?;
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
            ExprKind::AssignItem { name, path, value } => self.assign_item(name, path, value, span),
            ExprKind::Field { value, field } => match self.evaluate(value)? {
                Value::Struct(ty, values) => match ty.field(&field.name) {
                    Some((at, _)) => Ok(values[at].clone()),
                    None => Err(internal(field.span, "This field doesn't exist")),
                },
                _ => Err(internal(span, "Only a struct has fields")),
            },
            ExprKind::New { ty, fields } => {
                let mut values = vec![Value::Nil; ty.fields().len()];
                for (field, value) in fields {
                    let value = self.evaluate(value)?;
                    match ty.field(&field.name) {
                        Some((at, wanted)) if value.has_type(wanted) => values[at] = value,
                        _ => return Err(internal(field.span, "This field doesn't exist, or has another type")),
                    }
                }
                Ok(Value::Struct(ty, Rc::new(values)))
            }
            ExprKind::SortBy { list, field } => {
                let list = self.evaluate(list)?;
                Ok(sorted_by(&list, field).ok_or_else(|| internal(span, "This can't be sorted"))??)
            }
            ExprKind::List { items, item } => {
                let mut values = Vec::with_capacity(items.len());
                for item in items {
                    values.push(self.evaluate(item)?);
                }
                match item.get() {
                    Some(item) => Ok(Value::List(*item, Rc::new(values))),
                    None => Err(internal(span, "The type of this list isn't known")),
                }
            }
            ExprKind::Map { pairs, types } => {
                let mut values = Vec::new();
                for (key, value) in pairs {
                    let key = self.evaluate(key)?;
                    let value = self.evaluate(value)?;
                    *put(&mut values, key) = value;
                }
                match types.get() {
                    Some((key, value)) => Ok(Value::Map(*key, *value, Rc::new(values))),
                    None => Err(internal(span, "The type of this map isn't known")),
                }
            }
            ExprKind::Index { list, index } => {
                let items = match self.evaluate(list)? {
                    Value::Map(_, _, pairs) => {
                        let key = self.evaluate(index)?;
                        return match pairs.iter().find(|(other, _)| *other == key) {
                            Some((_, value)) => Ok(value.clone()),
                            None => Err(missing_key(&contract::literal(&key), index.span).into()),
                        };
                    }
                    Value::List(_, items) => items,
                    _ => return Err(internal(span, "Only a list or a map can be indexed")),
                };
                let i = self.int(index)?;
                match usize::try_from(i).ok().and_then(|i| items.get(i)) {
                    Some(item) => Ok(item.clone()),
                    None => Err(out_of_range(i, items.len(), index.span).into()),
                }
            }
            ExprKind::Slice { list, start, end } => {
                let list = self.evaluate(list)?;
                let (from, to) = (self.int(start)?, self.int(end)?);
                let Value::List(item, items) = list else {
                    return Err(internal(span, "Only a list has slices"));
                };
                match builtin::slice(from, to, items.len()) {
                    Some(range) => Ok(Value::List(item, Rc::new(items[range].to_vec()))),
                    None => {
                        let span = start.span.to(end.span);
                        Err(builtin::bad_slice(from, to, items.len(), span).into())
                    }
                }
            }
            ExprKind::Quantifier { .. } | ExprKind::Sum { .. } | ExprKind::Holds { .. } => {
                Err(internal(span, "This only works in a contract"))
            }
            ExprKind::For {
                header,
                invariants,
                body,
            } => self.for_each(header, invariants, body),
            ExprKind::Break => Err(Signal::Break),
            ExprKind::Continue => Err(Signal::Continue),
            // Registered by `run` before anything executes.
            ExprKind::Function(_) | ExprKind::Struct(_) | ExprKind::Predicate(_) => Ok(Value::Nil),
            ExprKind::Return(value) => {
                let value = match value {
                    Some(value) => self.evaluate(value)?,
                    None => Value::Nil,
                };
                Err(Signal::Return(value))
            }
            ExprKind::Call { name, args } => self.call(name, args, span),
        }
    }

    fn items(&mut self, list: &Expr) -> Result<(Type, Rc<Vec<Value>>), Signal> {
        match self.evaluate(list)? {
            Value::List(item, items) => Ok((item, items)),
            other => Err(internal(list.span, format!("Expected a list, found {}", other.type_name()))),
        }
    }

    fn int(&mut self, expr: &Expr) -> Result<i64, Signal> {
        match self.evaluate(expr)? {
            Value::Int(n) => Ok(n),
            other => Err(internal(expr.span, format!("Expected an Int, found {}", other.type_name()))),
        }
    }

    /// The indexes are evaluated first, then the value, and then the item is
    /// written in whatever the variable holds by then.
    fn assign_item(&mut self, name: &str, path: &[Step], value: &Expr, span: Span) -> Eval {
        let mut positions = Vec::new();
        for step in path {
            positions.push(match step {
                Step::Index(index) => (Ok(self.evaluate(index)?), index.span),
                Step::Field(field) => (Err(&field.name), field.span),
            });
        }
        let value = self.evaluate(value)?;
        let Some(Binding { value: place, mutable: true, ty }) = self.lookup_mut(name) else {
            return Err(internal(span, format!("Cannot assign to '{}'", name)));
        };
        let mut place = place;
        let mut ty = *ty;
        let count = positions.len();
        for (n, (index, index_span)) in positions.into_iter().enumerate() {
            place = match (place, index) {
                (Value::Struct(of, values), Err(field)) => match of.field(field) {
                    Some((at, field)) => {
                        ty = field;
                        &mut Rc::make_mut(values)[at]
                    }
                    None => return Err(internal(index_span, "This field doesn't exist")),
                },
                (Value::List(item, items), Ok(Value::Int(i))) => {
                    ty = *item;
                    let len = items.len();
                    match usize::try_from(i).ok().filter(|i| *i < len) {
                        Some(i) => &mut Rc::make_mut(items)[i],
                        None => return Err(out_of_range(i, len, index_span).into()),
                    }
                }
                (Value::Map(_, value, pairs), Ok(key)) => {
                    ty = *value;
                    // Only the last index can add a key: `m[new][0] = 1` has
                    // nothing to change.
                    let known = pairs.iter().any(|(other, _)| *other == key);
                    if !known && n + 1 < count {
                        return Err(missing_key(&contract::literal(&key), index_span).into());
                    }
                    put(Rc::make_mut(pairs), key)
                }
                _ => return Err(internal(span, "Only a list or a map can be indexed")),
            };
        }
        if !value.has_type(ty) {
            return Err(internal(span, format!("Cannot put {} here", value.type_name())));
        }
        *place = value;
        Ok(Value::Nil)
    }

    fn for_each(&mut self, header: &Header, invariants: &[Expr], body: &Expr) -> Eval {
        let (list, item, start, end) = match &header.end {
            Some(end) => (None, Type::Int, self.int(&header.over)?, self.int(end)?),
            None => {
                let (item, list) = self.items(&header.over)?;
                let end = list.len() as i64;
                (Some(list), item, 0, end)
            }
        };
        let constant = |value: Value, ty: Type| Binding {
            value,
            ty,
            mutable: false,
        };
        let mut i = start;
        loop {
            // The names of this turn. An invariant sees only the position.
            let mut scope = HashMap::new();
            if let Some(name) = header.index_name() {
                scope.insert(name.to_string(), constant(Value::Int(i), Type::Int));
            }
            self.scopes.push(scope);
            let mut result = Ok(Value::Nil);
            for invariant in invariants {
                match self.holds(invariant) {
                    Ok(true) => {}
                    Ok(false) => {
                        let error = Diagnostic::new(Code::E303, invariant.span, "Loop invariant violated");
                        result = Err(contract::explained(error, &contract::predicates(invariant)).into());
                        break;
                    }
                    Err(error) => {
                        result = Err(error.into());
                        break;
                    }
                }
            }
            if result.is_ok() && i < end {
                if let (Some(name), Some(list), Some(scope)) =
                    (header.item_name(), &list, self.scopes.last_mut())
                {
                    scope.insert(name.to_string(), constant(list[i as usize].clone(), item));
                }
                result = self.evaluate(body);
            }
            self.scopes.pop();
            match result {
                Err(Signal::Break) => break,
                Err(Signal::Continue) | Ok(_) => {}
                Err(signal) => return Err(signal),
            }
            if i >= end {
                break;
            }
            i += 1;
        }
        Ok(Value::Nil)
    }

    fn call(&mut self, name: &str, args: &[Expr], span: Span) -> Eval {
        if let ("len", [list]) = (name, args) {
            return match self.evaluate(list)? {
                Value::List(_, items) => Ok(Value::Int(items.len() as i64)),
                Value::Map(_, _, pairs) => Ok(Value::Int(pairs.len() as i64)),
                _ => Err(internal(span, "`len` takes a list or a map")),
            };
        }
        if let ("keys", [map]) = (name, args) {
            return Ok(self.evaluate(map)?.keys());
        }
        if name == "input" {
            return match &self.input {
                Some(input) => Ok(builtin::texts(builtin::lines(input))),
                None => Err(builtin::no_input("in the REPL it is what you type", span)
                    .with_help("put the program in a file: `aura run prog.aura < data.txt`")
                    .into()),
            };
        }
        if builtin::is_built_in(name) {
            let mut values = Vec::new();
            for arg in args {
                values.push(self.evaluate(arg)?);
            }
            let result = args.last().and_then(|arg| builtin::call(name, &values, arg.span));
            return match result {
                Some(result) => Ok(result?),
                None => Err(internal(span, format!("Wrong arguments for `{}`", name))),
            };
        }
        let function = match self.functions.get(name) {
            Some(function) => Rc::clone(function),
            None => return Err(internal(span, format!("Undefined function '{}'", name))),
        };

        if args.len() != function.params.len() {
            let message = format!(
                "'{}' takes {} arguments, got {}",
                name,
                function.params.len(),
                args.len()
            );
            return Err(internal(span, message));
        }

        // Arguments are evaluated in the caller's scope, left to right.
        let mut frame = HashMap::new();
        for (param, arg) in function.params.iter().zip(args) {
            let value = self.evaluate(arg)?;
            if !value.has_type(param.ty) {
                let message = format!(
                    "Argument '{}' of '{}' must be {}, found {}",
                    param.name,
                    name,
                    param.ty.name(),
                    value.type_name()
                );
                return Err(internal(arg.span, message));
            }
            // Parameters are immutable, like `let` (D16).
            frame.insert(
                param.name.clone(),
                Binding {
                    value,
                    ty: param.ty,
                    mutable: false,
                },
            );
        }

        if self.depth >= MAX_CALL_DEPTH {
            return Err(too_many_calls(name, span).into());
        }

        // A function sees only its parameters and the other functions (D16):
        // the caller's scopes are set aside while its body runs.
        let caller_scopes = std::mem::replace(&mut self.scopes, vec![frame]);
        self.depth += 1;
        let result = self.enter(&function, span);
        self.depth -= 1;
        self.scopes = caller_scopes;
        result
    }

    /// Run a function whose parameters are the only scope: what it requires,
    /// its body, and what it ensures on whichever way out it took (D19).
    fn enter(&mut self, function: &Function, call: Span) -> Eval {
        for clause in &function.requires {
            if !self.holds(clause)? {
                // The caller broke it, so the error points at the call.
                let error = Diagnostic::new(
                    Code::E403,
                    call,
                    format!(
                        "This call breaks `requires {}` of '{}'{}",
                        contract::text(clause),
                        function.name,
                        self.values_in(clause)
                    ),
                )
                .with_help("check it before calling, or require it in the caller too");
                return Err(contract::explained(error, &contract::predicates(clause)).into());
            }
        }

        let value = match self.evaluate(&function.body) {
            Ok(value) | Err(Signal::Return(value)) => value,
            Err(error) => return Err(error),
        };
        if !value.has_type(function.return_type) {
            let message = format!(
                "'{}' must return {}, but returned {}",
                function.name,
                function.return_type.name(),
                value.type_name()
            );
            return Err(internal(call, message));
        }

        if !function.ensures.is_empty() {
            let binding = Binding {
                value: value.clone(),
                ty: function.return_type,
                mutable: false,
            };
            self.scopes
                .push(HashMap::from([("result".to_string(), binding)]));
            for clause in &function.ensures {
                if !self.holds(clause)? {
                    let error = Diagnostic::new(
                        Code::E404,
                        clause.span,
                        format!(
                            "'{}' breaks its `ensures {}`{}",
                            function.name,
                            contract::text(clause),
                            self.values_in(clause)
                        ),
                    )
                    .with_help("fix the body: it doesn't do what the contract promises");
                    return Err(contract::explained(error, &contract::predicates(clause)).into());
                }
            }
        }
        Ok(value)
    }

    /// Whether a contract clause or an invariant holds in the current scope.
    fn holds(&self, clause: &Expr) -> Result<bool, Diagnostic> {
        if self.trusting {
            return Ok(true);
        }
        contract::holds(clause, &|name| {
            self.lookup(name).map(|binding| binding.value.clone())
        })
    }

    /// The values a clause failed with: ` (lo = 5, hi = 3)`.
    fn values_in(&self, clause: &Expr) -> String {
        let values: Vec<String> = contract::names(clause)
            .into_iter()
            .filter_map(|name| {
                let binding = self.lookup(name)?;
                Some(format!("{} = {}", name, contract::literal(&binding.value)))
            })
            .collect();
        if values.is_empty() {
            String::new()
        } else {
            format!(" ({})", values.join(", "))
        }
    }

    /// The value of a block is its last item; an empty block is `nil`.
    fn block_items(&mut self, items: &[Expr]) -> Eval {
        let mut last = Value::Nil;
        for item in items {
            last = self.evaluate(item)?;
        }
        Ok(last)
    }

    fn lookup(&self, name: &str) -> Option<&Binding> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name))
    }

    fn lookup_mut(&mut self, name: &str) -> Option<&mut Binding> {
        self.scopes
            .iter_mut()
            .rev()
            .find_map(|scope| scope.get_mut(name))
    }

    /// Conditions and logical operators take a `Bool`: there is no
    /// truthiness (D15).
    fn expect_bool(value: &Value, span: Span, what: &str) -> Result<bool, Signal> {
        match value {
            Value::Bool(b) => Ok(*b),
            other => Err(internal(
                span,
                format!("{} must be a Bool, found {}", what, other.type_name()),
            )),
        }
    }

    pub fn binary(left: &Value, op: BinaryOp, right: &Value) -> Op {
        use BinaryOp::*;
        match op {
            Add => Self::add(left, right),
            Sub => Self::arithmetic(left, right, i64::checked_sub, |a, b| a - b, "subtract"),
            Mul => Self::arithmetic(left, right, i64::checked_mul, |a, b| a * b, "multiply"),
            Div => Self::true_div(left, right),
            FloorDiv => Self::floor_div(left, right),
            Mod => match (left, right) {
                (Value::Int(a), Value::Int(b)) => {
                    builtin::remainder(*a, *b).map(Value::Int).ok_or_else(Self::division_by_zero)
                }
                _ => Err(Self::mismatch("take the remainder of", left, right)),
            },
            Equal => Ok(Value::Bool(left == right)),
            NotEqual => Ok(Value::Bool(left != right)),
            Less => Self::compare(left, right, |o| o == Ordering::Less),
            LessEqual => Self::compare(left, right, |o| o != Ordering::Greater),
            Greater => Self::compare(left, right, |o| o == Ordering::Greater),
            GreaterEqual => Self::compare(left, right, |o| o != Ordering::Less),
            In => match right {
                Value::Map(_, _, pairs) => {
                    Ok(Value::Bool(pairs.iter().any(|(key, _)| key == left)))
                }
                _ => Err(Self::mismatch("look for a key in", left, right)),
            },
        }
    }

    fn overflow() -> (Code, String) {
        (Code::E301, "Integer overflow".to_string())
    }

    fn division_by_zero() -> (Code, String) {
        (Code::E302, "Division by zero".to_string())
    }

    fn mismatch(verb: &str, left: &Value, right: &Value) -> (Code, String) {
        (
            Code::E300,
            format!("Cannot {} {} and {}", verb, left.type_name(), right.type_name()),
        )
    }

    /// `+`: numeric addition (with Int→Float promotion) or string concatenation.
    fn add(left: &Value, right: &Value) -> Op {
        match (left, right) {
            (Value::Str(a), Value::Str(b)) => Ok(Value::Str(format!("{}{}", a, b))),
            (Value::List(item, a), Value::List(_, b)) => {
                let items = a.iter().chain(b.iter()).cloned().collect();
                Ok(Value::List(*item, Rc::new(items)))
            }
            (Value::Str(_), _) | (_, Value::Str(_)) => Err(Self::mismatch("add", left, right)),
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
    ) -> Op {
        match (left, right) {
            (Value::Int(a), Value::Int(b)) => {
                int_op(*a, *b).map(Value::Int).ok_or_else(Self::overflow)
            }
            _ => match (left.as_f64(), right.as_f64()) {
                (Some(a), Some(b)) => Ok(Value::Float(float_op(a, b))),
                _ => Err(Self::mismatch(verb, left, right)),
            },
        }
    }

    /// `/`: always true division, always yields a Float (Python model).
    fn true_div(left: &Value, right: &Value) -> Op {
        match (left.as_f64(), right.as_f64()) {
            (Some(_), Some(0.0)) => Err(Self::division_by_zero()),
            (Some(a), Some(b)) => Ok(Value::Float(a / b)),
            _ => Err(Self::mismatch("divide", left, right)),
        }
    }

    /// `//`: floor division. Int // Int → Int; any Float operand → floored Float.
    fn floor_div(left: &Value, right: &Value) -> Op {
        match (left, right) {
            (Value::Int(a), Value::Int(b)) => {
                if *b == 0 {
                    return Err(Self::division_by_zero());
                }
                // checked_div rejects i64::MIN / -1; after it succeeds, `%` is safe.
                let q = a.checked_div(*b).ok_or_else(Self::overflow)?;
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
                (Some(_), Some(0.0)) => Err(Self::division_by_zero()),
                (Some(a), Some(b)) => Ok(Value::Float((a / b).floor())),
                _ => Err(Self::mismatch("floor-divide", left, right)),
            },
        }
    }

    /// Ordering comparisons (`< <= > >=`), of two strings or two numbers. Two
    /// strings go by the Unicode number of each character, which is the order of
    /// their bytes. Two `Int`s compare exactly; any `Float` operand promotes both, which rounds large `Int`s.
    fn compare(left: &Value, right: &Value, pred: impl Fn(Ordering) -> bool) -> Op {
        if let (Value::Int(a), Value::Int(b)) = (left, right) {
            return Ok(Value::Bool(pred(a.cmp(b))));
        }
        if let (Value::Str(a), Value::Str(b)) = (left, right) {
            return Ok(Value::Bool(pred(a.cmp(b))));
        }
        match (left.as_f64(), right.as_f64()) {
            (Some(a), Some(b)) => match a.partial_cmp(&b) {
                Some(ord) => Ok(Value::Bool(pred(ord))),
                None => Err((Code::E305, "Cannot compare NaN".to_string())),
            },
            _ => Err(Self::mismatch("compare", left, right)),
        }
    }
}

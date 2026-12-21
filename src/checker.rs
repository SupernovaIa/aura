//! Static type checker (D11, D17): a pass between the parser and the backend.
//!
//! It walks the whole program before anything runs and collects every type
//! error it finds, in source order. After an error it carries on with an
//! `Unknown` type, so one mistake isn't reported again at each later use.

use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{BinaryOp, Expr, Function, LogicalOp, Type, UnaryOp};

/// A type as the checker sees it: the types a program can write, plus two
/// that only exist inside the checker.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Ty {
    Int,
    Float,
    Bool,
    String,
    Nil,
    /// `return`, `break` and `continue`: nothing comes out of them, so they
    /// fit wherever a value is expected (D17).
    Never,
    /// The type of something that already failed to check. Accepted
    /// everywhere, so the error isn't reported again.
    Unknown,
}

impl From<Type> for Ty {
    fn from(ty: Type) -> Self {
        match ty {
            Type::Int => Ty::Int,
            Type::Float => Ty::Float,
            Type::Bool => Ty::Bool,
            Type::String => Ty::String,
            Type::Nil => Ty::Nil,
        }
    }
}

impl Ty {
    fn name(self) -> &'static str {
        match self {
            Ty::Int => "Int",
            Ty::Float => "Float",
            Ty::Bool => "Bool",
            Ty::String => "String",
            Ty::Nil => "Nil",
            Ty::Never => "Never",
            Ty::Unknown => "Unknown",
        }
    }

    /// The name with an article, for messages: "an Int", "a String".
    fn a(self) -> String {
        let article = if self == Ty::Int { "an" } else { "a" };
        format!("{} {}", article, self.name())
    }

    /// Whether a mismatch involving this type should stay silent.
    fn is_open(self) -> bool {
        matches!(self, Ty::Never | Ty::Unknown)
    }

    fn is_number(self) -> bool {
        matches!(self, Ty::Int | Ty::Float)
    }

    /// Whether a value of type `self` fits where `expected` is required.
    fn fits(self, expected: Ty) -> bool {
        self == expected || self.is_open() || expected.is_open()
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Let,
    Var,
    Param,
}

#[derive(Clone, Copy)]
struct Binding {
    ty: Ty,
    kind: Kind,
}

/// A global binding that already exists, from earlier REPL inputs.
pub struct Global {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
}

/// Check a program. `globals` and `functions` are what earlier REPL inputs
/// declared (empty when running a file). Returns every type error found.
pub fn check(
    items: &[Expr],
    globals: Vec<Global>,
    functions: Vec<Rc<Function>>,
) -> Result<(), Vec<String>> {
    let global_scope = globals
        .into_iter()
        .map(|global| {
            let kind = if global.mutable { Kind::Var } else { Kind::Let };
            (global.name, Binding { ty: global.ty.into(), kind })
        })
        .collect();
    let mut checker = Checker {
        scopes: vec![global_scope],
        functions: functions
            .into_iter()
            .map(|function| (function.name.clone(), function))
            .collect(),
        current: None,
        errors: Vec::new(),
    };
    checker.program(items);
    if checker.errors.is_empty() {
        Ok(())
    } else {
        Err(checker.errors)
    }
}

struct Checker {
    /// Lexical scopes, innermost last, mirroring the interpreter's.
    scopes: Vec<HashMap<String, Binding>>,
    functions: HashMap<String, Rc<Function>>,
    /// The function whose body is being checked, for `return`.
    current: Option<Rc<Function>>,
    errors: Vec<String>,
}

impl Checker {
    fn program(&mut self, items: &[Expr]) {
        // Functions first, so they can be called before their declaration.
        for item in items {
            if let Expr::Function(function) = item {
                if self.functions.contains_key(&function.name) {
                    self.error(format!("Function '{}' is already declared", function.name));
                } else {
                    self.functions
                        .insert(function.name.clone(), Rc::clone(function));
                }
            }
        }
        for item in items {
            match item {
                Expr::Function(function) => self.function(function),
                // A top-level item's value is never used (the REPL only
                // echoes it).
                other => {
                    self.expr(other, false);
                }
            }
        }
    }

    fn function(&mut self, function: &Rc<Function>) {
        let frame = function
            .params
            .iter()
            .map(|param| {
                let binding = Binding {
                    ty: param.ty.into(),
                    kind: Kind::Param,
                };
                (param.name.clone(), binding)
            })
            .collect();
        // A function sees only its parameters and the other functions (D16).
        let outer_scopes = std::mem::replace(&mut self.scopes, vec![frame]);
        let outer_function = self.current.replace(Rc::clone(function));

        let expected = Ty::from(function.return_type);
        let body = self.expr(&function.body, expected != Ty::Nil);
        if !body.fits(expected) {
            let message = self.wrong_result(function, body);
            self.error(message);
        }

        self.current = outer_function;
        self.scopes = outer_scopes;
    }

    fn wrong_result(&self, function: &Function, found: Ty) -> String {
        if function.return_type == Type::Nil {
            format!(
                "'{}' has no return type but returns {}: add `-> {}` to its signature",
                function.name,
                found.a(),
                found.name()
            )
        } else {
            format!(
                "'{}' must return {}, but returns {}",
                function.name,
                Ty::from(function.return_type).a(),
                found.a()
            )
        }
    }

    /// The type of an expression. `used` says whether its value is needed,
    /// which matters for an `if` without `else` (D15).
    fn expr(&mut self, expr: &Expr, used: bool) -> Ty {
        match expr {
            Expr::Int(_) => Ty::Int,
            Expr::Float(_) => Ty::Float,
            Expr::Str(_) => Ty::String,
            Expr::Bool(_) => Ty::Bool,
            Expr::Nil => Ty::Nil,
            Expr::Variable(name) => match self.lookup(name) {
                Some(binding) => binding.ty,
                None => {
                    if self.functions.contains_key(name) {
                        self.error(format!(
                            "'{}' is a function, not a value: call it with {}(...)",
                            name, name
                        ));
                    } else {
                        self.error(Self::undefined(name));
                    }
                    Ty::Unknown
                }
            },
            Expr::Grouping(inner) => self.expr(inner, used),
            Expr::Unary { op, right } => {
                let right = self.expr(right, true);
                if right.is_open() {
                    return right;
                }
                match op {
                    UnaryOp::Negate if right.is_number() => right,
                    UnaryOp::Negate => {
                        self.error(format!("Cannot negate {}", right.a()));
                        Ty::Unknown
                    }
                    UnaryOp::Not => {
                        self.expect_bool(right, "The operand of `not`");
                        Ty::Bool
                    }
                }
            }
            Expr::Binary { left, op, right } => {
                let left = self.expr(left, true);
                let right = self.expr(right, true);
                self.binary(left, *op, right)
            }
            Expr::Logical { left, op, right } => {
                let what = match op {
                    LogicalOp::And => "Each side of `and`",
                    LogicalOp::Or => "Each side of `or`",
                };
                let left = self.expr(left, true);
                self.expect_bool(left, what);
                let right = self.expr(right, true);
                self.expect_bool(right, what);
                Ty::Bool
            }
            Expr::Print(value) => {
                self.expr(value, true);
                Ty::Nil
            }
            Expr::Declare {
                name,
                mutable,
                value,
            } => {
                let ty = match self.expr(value, true) {
                    // The rest of the block never runs; don't pin a type.
                    Ty::Never => Ty::Unknown,
                    ty => ty,
                };
                let scope = self.scopes.last_mut().expect("there is always a scope");
                if scope.contains_key(name) {
                    self.error(format!("'{}' is already declared in this block", name));
                } else {
                    let kind = if *mutable { Kind::Var } else { Kind::Let };
                    scope.insert(name.clone(), Binding { ty, kind });
                }
                Ty::Nil
            }
            Expr::Assign { name, value } => {
                let value = self.expr(value, true);
                match self.lookup(name) {
                    None => self.error(Self::undefined(name)),
                    Some(Binding { kind: Kind::Let, .. }) => self.error(format!(
                        "Cannot assign to '{}': it was declared with `let` (use `var` to make it mutable)",
                        name
                    )),
                    Some(Binding { kind: Kind::Param, .. }) => self.error(format!(
                        "Cannot assign to '{}': parameters are immutable (copy it with `var`)",
                        name
                    )),
                    Some(Binding { ty, .. }) if !value.fits(ty) => self.error(format!(
                        "Cannot assign {} to '{}', which holds {}",
                        value.a(),
                        name,
                        ty.a()
                    )),
                    Some(_) => {}
                }
                Ty::Nil
            }
            Expr::Block(items) => {
                self.scopes.push(HashMap::new());
                let ty = self.block(items, used);
                self.scopes.pop();
                ty
            }
            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let condition = self.expr(condition, true);
                self.expect_bool(condition, "An `if` condition");
                match else_branch {
                    Some(else_branch) => {
                        let then_ty = self.expr(then_branch, used);
                        let else_ty = self.expr(else_branch, used);
                        self.join(then_ty, else_ty)
                    }
                    None => {
                        self.expr(then_branch, false);
                        if used {
                            self.error(
                                "This `if` has no `else`, so it has no value: add an `else` branch"
                                    .to_string(),
                            );
                            return Ty::Unknown;
                        }
                        Ty::Nil
                    }
                }
            }
            Expr::While {
                condition,
                invariant,
                body,
            } => {
                let condition = self.expr(condition, true);
                self.expect_bool(condition, "A `while` condition");
                if let Some(invariant) = invariant {
                    let invariant = self.expr(invariant, true);
                    self.expect_bool(invariant, "A loop invariant");
                }
                self.expr(body, false);
                Ty::Nil
            }
            Expr::Break | Expr::Continue => Ty::Never,
            // Checked by `program`; the parser keeps them at the top level.
            Expr::Function(_) => Ty::Nil,
            Expr::Return(value) => {
                let found = match value {
                    Some(value) => self.expr(value, true),
                    None => Ty::Nil,
                };
                if let Some(function) = self.current.clone() {
                    let expected = Ty::from(function.return_type);
                    if !found.fits(expected) {
                        let message = if value.is_none() {
                            format!(
                                "'{}' must return {}, but this `return` has no value",
                                function.name,
                                expected.a()
                            )
                        } else {
                            self.wrong_result(&function, found)
                        };
                        self.error(message);
                    }
                }
                Ty::Never
            }
            Expr::Call { name, args } => self.call(name, args),
        }
    }

    /// A block's type is its last item's, or `Never` if some item always
    /// jumps away, since then the block never finishes normally.
    fn block(&mut self, items: &[Expr], used: bool) -> Ty {
        let mut ty = Ty::Nil;
        let mut jumps = false;
        for (i, item) in items.iter().enumerate() {
            let is_last = i + 1 == items.len();
            ty = self.expr(item, used && is_last);
            jumps |= ty == Ty::Never;
        }
        if jumps { Ty::Never } else { ty }
    }

    fn call(&mut self, name: &str, args: &[Expr]) -> Ty {
        let arg_types: Vec<Ty> = args.iter().map(|arg| self.expr(arg, true)).collect();
        let function = match self.functions.get(name) {
            Some(function) => Rc::clone(function),
            None => {
                self.error(format!("Undefined function '{}'", name));
                return Ty::Unknown;
            }
        };
        if args.len() != function.params.len() {
            self.error(format!(
                "'{}' takes {} argument{}, got {}",
                name,
                function.params.len(),
                if function.params.len() == 1 { "" } else { "s" },
                args.len()
            ));
        } else {
            for (param, found) in function.params.iter().zip(arg_types) {
                if !found.fits(param.ty.into()) {
                    self.error(format!(
                        "Argument '{}' of '{}' must be {}, found {}",
                        param.name,
                        name,
                        Ty::from(param.ty).a(),
                        found.a()
                    ));
                }
            }
        }
        function.return_type.into()
    }

    /// The type of an `if` with both branches: they must agree (D17).
    fn join(&mut self, a: Ty, b: Ty) -> Ty {
        match (a, b) {
            (Ty::Never, other) | (other, Ty::Never) => other,
            (Ty::Unknown, _) | (_, Ty::Unknown) => Ty::Unknown,
            _ if a == b => a,
            _ => {
                self.error(format!(
                    "The branches of this `if` have different types: {} and {}",
                    a.name(),
                    b.name()
                ));
                Ty::Unknown
            }
        }
    }

    fn binary(&mut self, left: Ty, op: BinaryOp, right: Ty) -> Ty {
        use BinaryOp::*;
        if left == Ty::Never || right == Ty::Never {
            return Ty::Never;
        }
        if left == Ty::Unknown || right == Ty::Unknown {
            return Ty::Unknown;
        }
        let numbers = left.is_number() && right.is_number();
        // Int op Int stays Int; any Float makes it Float (D9).
        let promoted = if left == Ty::Int && right == Ty::Int {
            Ty::Int
        } else {
            Ty::Float
        };
        let fail = |checker: &mut Self, message: String| {
            checker.error(message);
            Ty::Unknown
        };
        match op {
            Add if left == Ty::String && right == Ty::String => Ty::String,
            Add | Sub | Mul | FloorDiv if numbers => promoted,
            Div if numbers => Ty::Float,
            Add | Sub | Mul | Div | FloorDiv => {
                let verb = match op {
                    Add => "add",
                    Sub => "subtract",
                    Mul => "multiply",
                    Div => "divide",
                    _ => "floor-divide",
                };
                fail(
                    self,
                    format!("Cannot {} {} and {}", verb, left.name(), right.name()),
                )
            }
            Equal | NotEqual if left == right || numbers => Ty::Bool,
            Less | LessEqual | Greater | GreaterEqual if numbers => Ty::Bool,
            Equal | NotEqual | Less | LessEqual | Greater | GreaterEqual => {
                let symbol = match op {
                    Equal => "==",
                    NotEqual => "!=",
                    Less => "<",
                    LessEqual => "<=",
                    Greater => ">",
                    _ => ">=",
                };
                let hint = if matches!(op, Equal | NotEqual) {
                    " (values of different types are never equal)"
                } else {
                    " (only numbers can be ordered)"
                };
                fail(
                    self,
                    format!(
                        "Cannot compare {} and {} with `{}`{}",
                        left.name(),
                        right.name(),
                        symbol,
                        hint
                    ),
                )
            }
        }
    }

    /// Conditions and logical operators take a `Bool`: no truthiness (D15).
    fn expect_bool(&mut self, ty: Ty, what: &str) {
        if !ty.fits(Ty::Bool) {
            self.error(format!("{} must be a Bool, found {}", what, ty.a()));
        }
    }

    fn lookup(&self, name: &str) -> Option<Binding> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .copied()
    }

    fn undefined(name: &str) -> String {
        format!(
            "Undefined variable '{}' (declare it with `let` or `var`)",
            name
        )
    }

    fn error(&mut self, message: String) {
        self.errors.push(message);
    }
}

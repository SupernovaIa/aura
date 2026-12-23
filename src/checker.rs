//! Static type checker (D11, D17): a pass between the parser and the backend.
//!
//! It walks the whole program before anything runs and collects every type
//! error it finds, in source order. After an error it carries on with an
//! `Unknown` type, so one mistake isn't reported again at each later use.

use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{BinaryOp, Expr, ExprKind, Function, LogicalOp, Type, UnaryOp};
use crate::contract;
use crate::diagnostic::{Code, Diagnostic, Span};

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
) -> Result<(), Vec<Diagnostic>> {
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
        in_contract: false,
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
    /// Whether a function's contract is being checked, for the hint about
    /// which names it sees.
    in_contract: bool,
    errors: Vec<Diagnostic>,
}

impl Checker {
    fn program(&mut self, items: &[Expr]) {
        // Functions first, so they can be called before their declaration.
        for item in items {
            if let ExprKind::Function(function) = &item.kind {
                if self.functions.contains_key(&function.name) {
                    self.error(Diagnostic::new(
                        Code::E213,
                        function.name_span,
                        format!("Function '{}' is already declared", function.name),
                    ));
                } else {
                    self.functions
                        .insert(function.name.clone(), Rc::clone(function));
                }
            }
        }
        for item in items {
            match &item.kind {
                ExprKind::Function(function) => self.function(function),
                // A top-level item's value is never used (the REPL only
                // echoes it).
                _ => {
                    self.expr(item, false);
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

        self.contract(function);

        let expected = Ty::from(function.return_type);
        let body = self.expr(&function.body, expected != Ty::Nil);
        if !body.fits(expected) {
            let error = Self::wrong_result(function, body, function.body.value_span());
            self.error(error);
        }

        self.current = outer_function;
        self.scopes = outer_scopes;
    }

    /// The clauses of a function's contract, which see its parameters and,
    /// in an `ensures`, `result` (D19).
    fn contract(&mut self, function: &Function) {
        self.in_contract = true;
        for clause in &function.requires {
            self.clause(clause, "A `requires`");
        }
        if !function.ensures.is_empty() {
            if let Some(param) = function.params.iter().find(|p| p.name == "result") {
                self.error(
                    Diagnostic::new(
                        Code::E402,
                        param.span,
                        format!(
                            "'{}' has an `ensures`, so no parameter can be called 'result'",
                            function.name
                        ),
                    )
                    .with_help("in an `ensures`, `result` is what the function returns"),
                );
            } else {
                let result = Binding {
                    ty: function.return_type.into(),
                    kind: Kind::Let,
                };
                self.scopes
                    .push(HashMap::from([("result".to_string(), result)]));
                for clause in &function.ensures {
                    self.clause(clause, "An `ensures`");
                }
                self.scopes.pop();
            }
        }
        self.in_contract = false;
    }

    /// A clause of a contract, a loop invariant or an `assert`: a `Bool` made only of
    /// what a contract can contain.
    fn clause(&mut self, clause: &Expr, what: &str) {
        let violations = contract::violations(clause);
        if violations.is_empty() {
            let ty = self.expr(clause, true);
            self.expect_bool(ty, clause.span, what);
        } else {
            self.errors.extend(violations);
        }
    }

    fn wrong_result(function: &Function, found: Ty, span: Span) -> Diagnostic {
        if function.return_type == Type::Nil {
            Diagnostic::new(
                Code::E216,
                span,
                format!(
                    "'{}' has no return type but returns {}",
                    function.name,
                    found.a()
                ),
            )
            .with_help(format!("add `-> {}` to its signature", found.name()))
        } else {
            Diagnostic::new(
                Code::E216,
                span,
                format!(
                    "'{}' must return {}, but returns {}",
                    function.name,
                    Ty::from(function.return_type).a(),
                    found.a()
                ),
            )
        }
    }

    /// The type of an expression. `used` says whether its value is needed,
    /// which matters for an `if` without `else` (D15).
    fn expr(&mut self, expr: &Expr, used: bool) -> Ty {
        let span = expr.span;
        match &expr.kind {
            ExprKind::Int(_) => Ty::Int,
            ExprKind::Float(_) => Ty::Float,
            ExprKind::Str(_) => Ty::String,
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Nil => Ty::Nil,
            ExprKind::Variable(name) => match self.lookup(name) {
                Some(binding) => binding.ty,
                None => {
                    let error = if self.functions.contains_key(name) {
                        Diagnostic::new(
                            Code::E202,
                            span,
                            format!("'{}' is a function, not a value", name),
                        )
                        .with_help(format!("call it with {}(...)", name))
                    } else {
                        self.undefined(name, span)
                    };
                    self.error(error);
                    Ty::Unknown
                }
            },
            ExprKind::Grouping(inner) => self.expr(inner, used),
            ExprKind::Unary { op, right } => {
                let right_ty = self.expr(right, true);
                if right_ty.is_open() {
                    return right_ty;
                }
                match op {
                    UnaryOp::Negate if right_ty.is_number() => right_ty,
                    UnaryOp::Negate => {
                        self.error(Diagnostic::new(
                            Code::E203,
                            span,
                            format!("Cannot negate {}", right_ty.a()),
                        ));
                        Ty::Unknown
                    }
                    UnaryOp::Not => {
                        self.expect_bool(right_ty, right.span, "The operand of `not`");
                        Ty::Bool
                    }
                }
            }
            ExprKind::Binary { left, op, right } => {
                let left = self.expr(left, true);
                let right = self.expr(right, true);
                self.binary(left, *op, right, span)
            }
            ExprKind::Logical { left, op, right } => {
                let what = match op {
                    LogicalOp::And => "Each side of `and`",
                    LogicalOp::Or => "Each side of `or`",
                };
                let left_ty = self.expr(left, true);
                self.expect_bool(left_ty, left.span, what);
                let right_ty = self.expr(right, true);
                self.expect_bool(right_ty, right.span, what);
                Ty::Bool
            }
            ExprKind::Print(value) => {
                self.expr(value, true);
                Ty::Nil
            }
            ExprKind::Assert(clause) => {
                self.clause(clause, "An `assert`");
                Ty::Nil
            }
            ExprKind::Declare {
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
                    self.error(Diagnostic::new(
                        Code::E206,
                        span,
                        format!("'{}' is already declared in this block", name),
                    ));
                } else {
                    let kind = if *mutable { Kind::Var } else { Kind::Let };
                    scope.insert(name.clone(), Binding { ty, kind });
                }
                Ty::Nil
            }
            ExprKind::Assign { name, value } => {
                let value_ty = self.expr(value, true);
                let error = match self.lookup(name) {
                    None => Some(self.undefined(name, span)),
                    Some(Binding { kind: Kind::Let, .. }) => Some(
                        Diagnostic::new(
                            Code::E207,
                            span,
                            format!("Cannot assign to '{}': it was declared with `let`", name),
                        )
                        .with_help("declare it with `var` to make it mutable"),
                    ),
                    Some(Binding {
                        kind: Kind::Param, ..
                    }) => Some(
                        Diagnostic::new(
                            Code::E208,
                            span,
                            format!("Cannot assign to '{}': parameters are immutable", name),
                        )
                        .with_help(format!("copy it into a `var` first: `var copy = {}`", name)),
                    ),
                    Some(Binding { ty, .. }) if !value_ty.fits(ty) => Some(Diagnostic::new(
                        Code::E209,
                        value.span,
                        format!(
                            "Cannot assign {} to '{}', which holds {}",
                            value_ty.a(),
                            name,
                            ty.a()
                        ),
                    )),
                    Some(_) => None,
                };
                if let Some(error) = error {
                    self.error(error);
                }
                Ty::Nil
            }
            ExprKind::Block(items) => {
                self.scopes.push(HashMap::new());
                let ty = self.block(items, used);
                self.scopes.pop();
                ty
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let condition_ty = self.expr(condition, true);
                self.expect_bool(condition_ty, condition.span, "An `if` condition");
                match else_branch {
                    Some(else_branch) => {
                        let then_ty = self.expr(then_branch, used);
                        let else_ty = self.expr(else_branch, used);
                        self.join(then_ty, else_ty, else_branch.value_span())
                    }
                    None => {
                        self.expr(then_branch, false);
                        if used {
                            self.error(
                                Diagnostic::new(
                                    Code::E211,
                                    span,
                                    "This `if` has no `else`, so it has no value",
                                )
                                .with_help("add an `else` branch"),
                            );
                            return Ty::Unknown;
                        }
                        Ty::Nil
                    }
                }
            }
            ExprKind::While {
                condition,
                invariant,
                body,
            } => {
                let condition_ty = self.expr(condition, true);
                self.expect_bool(condition_ty, condition.span, "A `while` condition");
                if let Some(invariant) = invariant {
                    self.clause(invariant, "A loop invariant");
                }
                self.expr(body, false);
                Ty::Nil
            }
            ExprKind::Break | ExprKind::Continue => Ty::Never,
            // Checked by `program`; the parser keeps them at the top level.
            ExprKind::Function(_) => Ty::Nil,
            ExprKind::Return(value) => {
                let found = match value {
                    Some(value) => self.expr(value, true),
                    None => Ty::Nil,
                };
                if let Some(function) = self.current.clone() {
                    let expected = Ty::from(function.return_type);
                    if !found.fits(expected) {
                        let error = match value {
                            None => Diagnostic::new(
                                Code::E216,
                                span,
                                format!(
                                    "'{}' must return {}, but this `return` has no value",
                                    function.name,
                                    expected.a()
                                ),
                            ),
                            Some(value) => Self::wrong_result(&function, found, value.span),
                        };
                        self.error(error);
                    }
                }
                Ty::Never
            }
            ExprKind::Call { name, args } => self.call(name, args, span),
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

    fn call(&mut self, name: &str, args: &[Expr], span: Span) -> Ty {
        let arg_types: Vec<Ty> = args.iter().map(|arg| self.expr(arg, true)).collect();
        let function = match self.functions.get(name) {
            Some(function) => Rc::clone(function),
            None => {
                self.error(Diagnostic::new(
                    Code::E212,
                    span,
                    format!("Undefined function '{}'", name),
                ));
                return Ty::Unknown;
            }
        };
        if args.len() != function.params.len() {
            self.error(Diagnostic::new(
                Code::E214,
                span,
                format!(
                    "'{}' takes {} argument{}, got {}",
                    name,
                    function.params.len(),
                    if function.params.len() == 1 { "" } else { "s" },
                    args.len()
                ),
            ));
        } else {
            for ((param, found), arg) in function.params.iter().zip(arg_types).zip(args) {
                if !found.fits(param.ty.into()) {
                    self.error(Diagnostic::new(
                        Code::E215,
                        arg.span,
                        format!(
                            "Argument '{}' of '{}' must be {}, found {}",
                            param.name,
                            name,
                            Ty::from(param.ty).a(),
                            found.a()
                        ),
                    ));
                }
            }
        }
        function.return_type.into()
    }

    /// The type of an `if` with both branches: they must agree (D17).
    fn join(&mut self, a: Ty, b: Ty, else_span: Span) -> Ty {
        match (a, b) {
            (Ty::Never, other) | (other, Ty::Never) => other,
            (Ty::Unknown, _) | (_, Ty::Unknown) => Ty::Unknown,
            _ if a == b => a,
            _ => {
                self.error(Diagnostic::new(
                    Code::E210,
                    else_span,
                    format!(
                        "The branches of this `if` have different types: {} and {}",
                        a.name(),
                        b.name()
                    ),
                ));
                Ty::Unknown
            }
        }
    }

    fn binary(&mut self, left: Ty, op: BinaryOp, right: Ty, span: Span) -> Ty {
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
                self.error(Diagnostic::new(
                    Code::E203,
                    span,
                    format!("Cannot {} {} and {}", verb, left.name(), right.name()),
                ));
                Ty::Unknown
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
                let help = if matches!(op, Equal | NotEqual) {
                    "values of different types are never equal"
                } else {
                    "only numbers can be ordered"
                };
                self.error(
                    Diagnostic::new(
                        Code::E204,
                        span,
                        format!(
                            "Cannot compare {} and {} with `{}`",
                            left.name(),
                            right.name(),
                            symbol
                        ),
                    )
                    .with_help(help),
                );
                Ty::Unknown
            }
        }
    }

    /// Conditions and logical operators take a `Bool`: no truthiness (D15).
    fn expect_bool(&mut self, ty: Ty, span: Span, what: &str) {
        if !ty.fits(Ty::Bool) {
            self.error(Diagnostic::new(
                Code::E205,
                span,
                format!("{} must be a Bool, found {}", what, ty.a()),
            ));
        }
    }

    fn lookup(&self, name: &str) -> Option<Binding> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .copied()
    }

    fn undefined(&self, name: &str, span: Span) -> Diagnostic {
        let help = if self.in_contract {
            "a contract sees only the parameters and, in an `ensures`, `result`"
        } else {
            "declare it with `let` or `var`"
        };
        Diagnostic::new(Code::E201, span, format!("Undefined variable '{}'", name)).with_help(help)
    }

    fn error(&mut self, diagnostic: Diagnostic) {
        self.errors.push(diagnostic);
    }
}

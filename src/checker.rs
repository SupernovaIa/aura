//! Static type checker (D11, D17): a pass between the parser and the backend.
//!
//! It walks the whole program before anything runs and collects every type
//! error it finds, in source order. After an error it carries on with an
//! `Unknown` type, so one mistake isn't reported again at each later use.

use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{
    BinaryOp, Expr, ExprKind, FieldName, Function, Header, LogicalOp, Param, Predicate, Step, Struct, Type, UnaryOp,
};
use crate::contract;
use crate::builtin;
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
    List(&'static Type),
    Map(&'static (Type, Type)),
    Struct(&'static Struct),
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
            Type::List(item) => Ty::List(item),
            Type::Map(pair) => Ty::Map(pair),
            Type::Struct(ty) => Ty::Struct(ty),
        }
    }
}

impl Ty {
    /// The type as a program writes it, if it can.
    fn written(self) -> Option<Type> {
        match self {
            Ty::Int => Some(Type::Int),
            Ty::Float => Some(Type::Float),
            Ty::Bool => Some(Type::Bool),
            Ty::String => Some(Type::String),
            Ty::Nil => Some(Type::Nil),
            Ty::List(item) => Some(Type::List(item)),
            Ty::Map(pair) => Some(Type::Map(pair)),
            Ty::Struct(ty) => Some(Type::Struct(ty)),
            Ty::Never | Ty::Unknown => None,
        }
    }

    fn name(self) -> String {
        let name = match self {
            Ty::List(item) => return Type::List(item).name(),
            Ty::Map(pair) => return Type::Map(pair).name(),
            Ty::Struct(ty) => &ty.name,
            Ty::Int => "Int",
            Ty::Float => "Float",
            Ty::Bool => "Bool",
            Ty::String => "String",
            Ty::Nil => "Nil",
            Ty::Never => "Never",
            Ty::Unknown => "Unknown",
        };
        name.to_string()
    }

    /// The name with an article, for messages: "an Int", "a String".
    fn a(self) -> String {
        match self {
            Ty::List(_) => format!("a list {}", self.name()),
            Ty::Map(_) => format!("a map {}", self.name()),
            _ => {
                let name = self.name();
                let article = if name.starts_with(['A', 'E', 'I', 'O', 'U']) { "an" } else { "a" };
                format!("{} {}", article, name)
            }
        }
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
    /// A name that a `for` or a quantifier gives values to.
    Each,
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
        structs: Vec::new(),
        predicates: Vec::new(),
        current: None,
        sees: OUTSIDE,
        in_clause: false,
        errors: Vec::new(),
    };
    checker.program(items);
    if checker.errors.is_empty() {
        Ok(())
    } else {
        Err(checker.errors)
    }
}

const OUTSIDE: &str = "declare it with `let` or `var`";

struct Checker {
    /// Lexical scopes, innermost last, mirroring the interpreter's.
    scopes: Vec<HashMap<String, Binding>>,
    functions: HashMap<String, Rc<Function>>,
    /// The structs and predicates of these items, for a hint.
    structs: Vec<&'static Struct>,
    predicates: Vec<&'static Predicate>,
    /// The function whose body is being checked, for `return`.
    current: Option<Rc<Function>>,
    /// What to say of a name that doesn't exist: it depends on what is being
    /// checked.
    sees: &'static str,
    /// Whether a clause is being checked, where `forall` can be used.
    in_clause: bool,
    errors: Vec<Diagnostic>,
}

impl Checker {
    fn program(&mut self, items: &[Expr]) {
        // Functions first, so they can be called before their declaration.
        for item in items {
            if let ExprKind::Function(function) = &item.kind {
                if builtin::is_built_in(&function.name) {
                    self.error(Diagnostic::new(
                        Code::E213,
                        function.name_span,
                        format!("'{}' is a function that Aura already has", function.name),
                    ));
                } else if self.functions.contains_key(&function.name) {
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
            if let ExprKind::Struct(ty) = item.kind {
                self.structs.push(ty);
                self.declared(ty, item.span);
            }
            if let ExprKind::Predicate(predicate) = item.kind {
                self.predicates.push(predicate);
            }
        }
        for item in items {
            match &item.kind {
                ExprKind::Function(function) => self.function(function),
                ExprKind::Predicate(predicate) => self.predicate(predicate, item.span),
                // A top-level item's value is never used (the REPL only
                // echoes it).
                _ => {
                    self.expr(item, false);
                }
            }
        }
    }

    fn declared(&mut self, ty: &'static Struct, span: Span) {
        if self.functions.contains_key(&ty.name) {
            let message = format!("There is already a function called '{}'", ty.name);
            self.error(Diagnostic::new(Code::E213, span, message));
        }
        for field in ty.fields() {
            if holds(field.ty, ty, &mut Vec::new()) {
                let message = format!("'{}' can't contain itself", ty.name);
                self.error(
                    Diagnostic::new(Code::E226, field.span, message)
                        .with_help("keep them all in a list, and here the position of the other one"),
                );
            }
        }
    }

    /// The condition of a predicate, which sees only its parameters (D32).
    fn predicate(&mut self, predicate: &'static Predicate, span: Span) {
        if self.functions.contains_key(&predicate.name) {
            let message = format!("There is already a function called '{}'", predicate.name);
            self.error(Diagnostic::new(Code::E213, span, message));
        }
        if contract::predicates(predicate.clause()).contains(&predicate) {
            let message = format!("'{}' can't use itself", predicate.name);
            self.error(Diagnostic::new(Code::E410, predicate.clause().span, message).with_help(
                "say it about every item with a `forall`, or about each one and the next",
            ));
        }
        let outer_scopes = std::mem::replace(&mut self.scopes, vec![frame(predicate.params())]);
        self.sees = "a predicate sees only its parameters";
        self.clause(predicate.clause(), "A predicate");
        self.sees = OUTSIDE;
        self.scopes = outer_scopes;
    }

    fn function(&mut self, function: &Rc<Function>) {
        // A function sees only its parameters and the other functions (D16).
        let outer_scopes = std::mem::replace(&mut self.scopes, vec![frame(&function.params)]);
        let outer_function = self.current.replace(Rc::clone(function));

        self.contract(function);

        let expected = Ty::from(function.return_type);
        let body = self.typed(&function.body, expected != Ty::Nil, Some(function.return_type));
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
        self.sees = "a contract sees only the parameters and, in an `ensures`, `result`";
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
        self.sees = OUTSIDE;
    }

    /// A clause of a contract, a loop invariant or an `assert`: a `Bool` made only of
    /// what a contract can contain.
    fn clause(&mut self, clause: &Expr, what: &str) {
        let known = |name: &str| self.functions.contains_key(name);
        let violations = contract::violations(clause, &known);
        if violations.is_empty() {
            self.in_clause = true;
            let ty = self.expr(clause, true);
            self.in_clause = false;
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
        self.typed(expr, used, None)
    }

    /// `expr`, when the place it goes in already has a type. Only an empty
    /// list needs to know: everything else has a type of its own.
    fn typed(&mut self, expr: &Expr, used: bool, wanted: Option<Type>) -> Ty {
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
            ExprKind::Grouping(inner) => self.typed(inner, used, wanted),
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
                // `[] + xs`, `xs == []`: each side can tell the other's type.
                let (left, right) = if is_bare(left) && !is_bare(right) {
                    let right = self.typed(right, true, wanted);
                    (self.typed(left, true, right.written()), right)
                } else {
                    let left = self.typed(left, true, wanted);
                    (left, self.typed(right, true, left.written()))
                };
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
                annotation,
                value,
            } => {
                let mut ty = match self.typed(value, true, *annotation) {
                    // The rest of the block never runs; don't pin a type.
                    Ty::Never => Ty::Unknown,
                    ty => ty,
                };
                if let Some(annotation) = annotation {
                    let annotation = Ty::from(*annotation);
                    if !ty.fits(annotation) {
                        self.error(Diagnostic::new(
                            Code::E209,
                            value.value_span(),
                            format!(
                                "'{}' is declared as {}, but this is {}",
                                name,
                                annotation.a(),
                                ty.a()
                            ),
                        ));
                    }
                    ty = annotation;
                }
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
                let variable = self.lookup(name);
                let value_ty = self.typed(value, true, variable.and_then(|v| v.ty.written()));
                let error = match variable {
                    Some(Binding { ty, kind: Kind::Var }) if !value_ty.fits(ty) => Some(Diagnostic::new(
                        Code::E209,
                        value.span,
                        format!(
                            "Cannot assign {} to '{}', which holds {}",
                            value_ty.a(),
                            name,
                            ty.a()
                        ),
                    )),
                    variable => self.immutable(name, variable, span),
                };
                if let Some(error) = error {
                    self.error(error);
                }
                Ty::Nil
            }
            ExprKind::AssignItem { name, path, value } => self.assign_item(name, path, value, span),
            ExprKind::Field { value, field } => {
                let ty = self.expr(value, true);
                self.field(ty, field)
            }
            ExprKind::New { ty, fields } => self.new_struct(ty, fields, span),
            ExprKind::SortBy { list, field } => {
                let ty = self.expr(list, true);
                self.sort_by(ty, field, list.span);
                ty
            }
            ExprKind::List { items, item } => {
                let ty = self.list(items, wanted, span);
                if let Ty::List(ty) = ty {
                    let _ = item.set(*ty);
                }
                ty
            }
            ExprKind::Map { pairs, types } => {
                let ty = self.map(pairs, wanted, span);
                if let Ty::Map(pair) = ty {
                    let _ = types.set(*pair);
                }
                ty
            }
            ExprKind::Index { list, index } => {
                let list_ty = self.expr(list, true);
                self.place(list_ty, index, list.span)
            }
            ExprKind::Slice { list, start, end } => {
                let list_ty = self.typed(list, true, wanted);
                self.expect_int(start, "Where a slice starts");
                self.expect_int(end, "Where a slice ends");
                match list_ty {
                    Ty::List(_) => list_ty,
                    ty if ty.is_open() => ty,
                    ty => {
                        let message = format!("Only a list has slices, and this is {}", ty.a());
                        let mut error = Diagnostic::new(Code::E218, list.span, message);
                        if ty == Ty::String {
                            error = error.with_help("split it first: `split(s, \"\")` gives its characters");
                        }
                        self.error(error);
                        Ty::Unknown
                    }
                }
            }
            ExprKind::Quantifier { all, header, body } => {
                let keyword = if *all { "forall" } else { "exists" };
                self.only_in_clauses(&format!("`{}`", keyword), span, "use a `for` loop");
                self.header(header, span);
                let ty = self.expr(body, true);
                self.expect_bool(ty, body.span, "What a `forall` or `exists` says");
                self.scopes.pop();
                Ty::Bool
            }
            ExprKind::For {
                header,
                invariants,
                body,
            } => {
                self.header(header, span);
                // An invariant is about the position, not about one item.
                let item = header
                    .item_name()
                    .and_then(|name| self.scopes.last_mut()?.remove_entry(name));
                for invariant in invariants {
                    self.clause(invariant, "A loop invariant");
                }
                if let (Some((name, binding)), Some(scope)) = (item, self.scopes.last_mut()) {
                    scope.insert(name, binding);
                }
                self.expr(body, false);
                self.scopes.pop();
                Ty::Nil
            }
            ExprKind::Block(items) => {
                self.scopes.push(HashMap::new());
                let ty = self.block(items, used, wanted);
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
                        // An empty list in one takes its type from the other.
                        let (then_ty, else_ty) = if is_bare(then_branch) {
                            let ty = self.typed(else_branch, used, wanted);
                            (self.typed(then_branch, used, wanted.or(ty.written())), ty)
                        } else {
                            let ty = self.typed(then_branch, used, wanted);
                            (ty, self.typed(else_branch, used, wanted.or(ty.written())))
                        };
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
                invariants,
                body,
            } => {
                let condition_ty = self.expr(condition, true);
                self.expect_bool(condition_ty, condition.span, "A `while` condition");
                for invariant in invariants {
                    self.clause(invariant, "A loop invariant");
                }
                self.expr(body, false);
                Ty::Nil
            }
            ExprKind::Break | ExprKind::Continue => Ty::Never,
            // Checked by `program`; the parser keeps them at the top level.
            ExprKind::Function(_) | ExprKind::Struct(_) | ExprKind::Predicate(_) => Ty::Nil,
            ExprKind::Holds { predicate, args } => {
                let what = format!("The predicate '{}'", predicate.name);
                self.only_in_clauses(&what, span, "write a function that returns a Bool, with the predicate in its `ensures`");
                self.arguments(&predicate.name, Some(predicate.params()), args, span);
                Ty::Bool
            }
            ExprKind::Return(value) => {
                let found = match value {
                    Some(value) => {
                        let wanted = self.current.as_ref().map(|function| function.return_type);
                        self.typed(value, true, wanted)
                    }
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
    fn block(&mut self, items: &[Expr], used: bool, wanted: Option<Type>) -> Ty {
        let mut ty = Ty::Nil;
        let mut jumps = false;
        for (i, item) in items.iter().enumerate() {
            let is_last = i + 1 == items.len();
            ty = self.typed(item, used && is_last, if is_last { wanted } else { None });
            jumps |= ty == Ty::Never;
        }
        if jumps { Ty::Never } else { ty }
    }

    fn call(&mut self, name: &str, args: &[Expr], span: Span) -> Ty {
        if builtin::is_built_in(name) {
            return self.built_in(name, args, span);
        }
        let function = self.functions.get(name).map(Rc::clone);
        self.arguments(name, function.as_ref().map(|function| function.params.as_slice()), args, span);
        match function {
            Some(function) => function.return_type.into(),
            None => {
                self.error(Diagnostic::new(
                    Code::E212,
                    span,
                    format!("Undefined function '{}'", name),
                ));
                Ty::Unknown
            }
        }
    }

    /// What is given to a function or a predicate. `params` is `None` if it
    /// doesn't exist.
    fn arguments(&mut self, name: &str, params: Option<&[Param]>, args: &[Expr], span: Span) {
        let types: Vec<Ty> = args
            .iter()
            .enumerate()
            .map(|(i, arg)| {
                let param = params.and_then(|params| params.get(i));
                self.typed(arg, true, param.map(|param| param.ty))
            })
            .collect();
        let Some(params) = params else { return };
        if args.len() != params.len() {
            let s = if params.len() == 1 { "" } else { "s" };
            let message = format!("'{}' takes {} argument{}, got {}", name, params.len(), s, args.len());
            return self.error(Diagnostic::new(Code::E214, span, message));
        }
        for ((param, found), arg) in params.iter().zip(types).zip(args) {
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

    /// Something that nobody runs, so it can't be in ordinary code.
    fn only_in_clauses(&mut self, what: &str, span: Span, instead: &str) {
        if !self.in_clause {
            let message = format!("{} only works in a contract, an invariant or an `assert`", what);
            self.error(Diagnostic::new(Code::E409, span, message).with_help(instead));
        }
    }

    /// The functions Aura brings. Some take more than one type.
    fn built_in(&mut self, name: &str, args: &[Expr], span: Span) -> Ty {
        let texts = Type::list(Type::String);
        let (count, result) = match name {
            "len" | "int" => (1, Ty::Int),
            "keys" | "sort" => (1, Ty::Unknown),
            "remove" => (2, Ty::Unknown),
            "str" => (1, Ty::String),
            "float" => (1, Ty::Float),
            "is_int" | "is_float" => (1, Ty::Bool),
            "split" => (2, texts.into()),
            "join" => (2, Ty::String),
            _ => (0, texts.into()),
        };
        let types: Vec<Ty> = args
            .iter()
            .enumerate()
            .map(|(i, arg)| self.typed(arg, true, (name == "join" && i == 0).then_some(texts)))
            .collect();
        if types.len() != count {
            let s = if count == 1 { "" } else { "s" };
            let message = format!("'{}' takes {} argument{}, got {}", name, count, s, args.len());
            let error = Diagnostic::new(Code::E214, span, message);
            self.error(match (name, types.len()) {
                ("sort", 2) => error.with_help(
                    "to sort structs by a field, write its name, with nothing else: `sort(people, age)`",
                ),
                _ => error,
            });
            return result;
        }
        if let ("remove", [from, what]) = (name, types.as_slice()) {
            return self.remove(*from, *what, args);
        }
        for (i, (ty, arg)) in types.into_iter().zip(args).enumerate() {
            if ty.is_open() {
                continue;
            }
            match (name, i, ty) {
                ("len", _, Ty::Map(_)) => {}
                ("len", _, Ty::String) => self.error(
                    Diagnostic::new(
                        Code::E218,
                        arg.span,
                        "`len` takes a list or a map, and this is a String",
                    )
                    .with_help("for how many characters it has, split it: `len(split(s, \"\"))`"),
                ),
                ("len", ..) => {
                    self.item_of(ty, arg.span, "`len` takes a list or a map");
                }
                ("keys", _, Ty::Map((key, _))) => return Type::list(*key).into(),
                ("keys", ..) => self.error(Diagnostic::new(
                    Code::E218,
                    arg.span,
                    format!("`keys` takes a map, and this is {}", ty.a()),
                )),
                ("sort", _, Ty::List(item)) if item.has_order() => return ty,
                ("sort", _, Ty::List(Type::Struct(of))) => {
                    let names: Vec<String> = of
                        .fields()
                        .iter()
                        .filter(|field| field.ty.has_order())
                        .map(|field| format!("`sort(..., {})`", field.name))
                        .collect();
                    let message = format!("Structs like '{}' have no order of their own", of.name);
                    let error = Diagnostic::new(Code::E215, arg.span, message);
                    self.error(match names.is_empty() {
                        true => error,
                        false => error.with_help(format!("sort by one of its fields: {}", names.join(" or "))),
                    });
                }
                ("sort", ..) => self.takes(name, "a list of Int, Float or String", ty, arg.span),
                ("str", _, Ty::Nil) => self.takes(name, "a value", ty, arg.span),
                ("str", ..)
                | ("int", _, Ty::String | Ty::Float)
                | ("float", _, Ty::String | Ty::Int)
                | ("is_int" | "is_float" | "split", _, Ty::String)
                | ("join", 1, Ty::String) => {}
                ("join", 0, ty) if ty == texts.into() => {}
                ("join", 0, _) => self.takes(name, "a list of Strings", ty, arg.span),
                ("int", ..) => self.takes(name, "a String or a Float", ty, arg.span),
                ("float", ..) => self.takes(name, "a String or an Int", ty, arg.span),
                _ => self.takes(name, "a String", ty, arg.span),
            }
        }
        result
    }

    /// `remove(map, key)` or `remove(list, index)`.
    fn remove(&mut self, from: Ty, what: Ty, args: &[Expr]) -> Ty {
        match from {
            Ty::Map((key, _)) => self.expect_key(what, *key, args[1].span),
            Ty::List(_) if what.fits(Ty::Int) => {}
            Ty::List(_) => self.error(
                Diagnostic::new(
                    Code::E219,
                    args[1].span,
                    format!("An index must be an Int, found {}", what.a()),
                )
                .with_help("`remove` takes the position of the item, not the item"),
            ),
            ty if ty.is_open() => {}
            ty => {
                self.takes("remove", "a list or a map", ty, args[0].span);
                return Ty::Unknown;
            }
        }
        from
    }

    fn takes(&mut self, name: &str, what: &str, found: Ty, span: Span) {
        let message = format!("`{}` takes {}, and this is {}", name, what, found.a());
        self.error(Diagnostic::new(Code::E215, span, message));
    }

    /// The type of what `.field` gives.
    fn field(&mut self, ty: Ty, field: &FieldName) -> Ty {
        let Ty::Struct(of) = ty else {
            if !ty.is_open() {
                let message = format!("Only a struct has fields, and this is {}", ty.a());
                let error = Diagnostic::new(Code::E224, field.span, message);
                self.error(match (ty, field.name.as_str()) {
                    (Ty::List(_) | Ty::Map(_), "len" | "length" | "size" | "count") => {
                        error.with_help("how many it has is `len(...)`")
                    }
                    _ => error,
                });
            }
            return Ty::Unknown;
        };
        match of.field(&field.name) {
            Some((_, ty)) => ty.into(),
            None => {
                self.no_field(of, field);
                Ty::Unknown
            }
        }
    }

    fn no_field(&mut self, of: &Struct, field: &FieldName) {
        let names: Vec<&str> = of.fields().iter().map(|field| field.name.as_str()).collect();
        let message = format!("'{}' has no field '{}'", of.name, field.name);
        self.error(
            Diagnostic::new(Code::E224, field.span, message)
                .with_help(format!("it has: {}", names.join(", "))),
        );
    }

    /// `Name(field: value, ...)`: every field, once each.
    fn new_struct(&mut self, ty: &'static Struct, fields: &[(FieldName, Expr)], span: Span) -> Ty {
        for (i, (field, value)) in fields.iter().enumerate() {
            let wanted = ty.field(&field.name).map(|(_, ty)| ty);
            let found = self.typed(value, true, wanted);
            let Some(wanted) = wanted.map(Ty::from) else {
                self.no_field(ty, field);
                continue;
            };
            if fields[..i].iter().any(|(other, _)| other.name == field.name) {
                let message = format!("Field '{}' is given twice", field.name);
                self.error(Diagnostic::new(Code::E225, field.span, message));
            }
            if !found.fits(wanted) {
                let message = format!(
                    "Field '{}' of '{}' must be {}, found {}",
                    field.name,
                    ty.name,
                    wanted.a(),
                    found.a()
                );
                self.error(Diagnostic::new(Code::E215, value.value_span(), message));
            }
        }
        let missing: Vec<String> = ty
            .fields()
            .iter()
            .filter(|field| fields.iter().all(|(given, _)| given.name != field.name))
            .map(|field| format!("`{}: ...`", field.name))
            .collect();
        if !missing.is_empty() {
            let message = format!("This '{}' doesn't have all its fields", ty.name);
            self.error(
                Diagnostic::new(Code::E225, span, message)
                    .with_help(format!("add {}", missing.join(" and "))),
            );
        }
        Ty::Struct(ty)
    }

    fn sort_by(&mut self, list: Ty, field: &FieldName, span: Span) {
        let of = match list {
            Ty::List(Type::Struct(of)) => of,
            ty if ty.is_open() => return,
            ty => {
                self.takes("sort", "a list of structs when it has the name of a field", ty, span);
                return;
            }
        };
        match self.field(Ty::Struct(of), field).written() {
            Some(ty) if !ty.has_order() => {
                let message = format!("'{}' can't be sorted by '{}', which is {}", of.name, field.name, Ty::from(ty).a());
                self.error(
                    Diagnostic::new(Code::E215, field.span, message)
                        .with_help("it has to be an Int, a Float or a String"),
                );
            }
            _ => {}
        }
    }

    /// The type of what `[index]` gives, and whether it is the right index.
    fn place(&mut self, ty: Ty, index: &Expr, span: Span) -> Ty {
        match ty {
            Ty::Map((key, value)) => {
                let found = self.expr(index, true);
                self.expect_key(found, *key, index.span);
                (*value).into()
            }
            ty if ty.is_open() => {
                self.expr(index, true);
                ty
            }
            ty => {
                self.expect_int(index, "An index");
                self.item_of(ty, span, "Only a list or a map can be indexed")
            }
        }
    }

    fn expect_key(&mut self, found: Ty, key: Type, span: Span) {
        if !found.fits(key.into()) {
            self.error(Diagnostic::new(
                Code::E222,
                span,
                format!("This map has {} keys, and this is {}", key.name(), found.a()),
            ));
        }
    }

    /// `[k: v, ...]`: all the keys have one type, and so do all the values.
    fn map(&mut self, pairs: &[(Expr, Expr)], wanted: Option<Type>, span: Span) -> Ty {
        let (mut key_ty, mut value_ty) = match wanted {
            Some(Type::Map((key, value))) => (Some(*key), Some(*value)),
            _ => (None, None),
        };
        if pairs.is_empty() && key_ty.is_none() {
            let help = match wanted {
                Some(Type::List(_)) => "an empty list is `[]`",
                _ => "write it where the map is declared: `var m: [String: Int] = [:]`",
            };
            self.error(
                Diagnostic::new(Code::E217, span, "The type of this empty map isn't known")
                    .with_help(help),
            );
            return Ty::Unknown;
        }
        let mut open = false;
        for (key, value) in pairs {
            let found = self.expr(key, true);
            match found.written() {
                None => open = true,
                Some(ty) if !ty.is_key() => {
                    self.error(
                        Diagnostic::new(
                            Code::E223,
                            key.span,
                            format!("{} can't be the key of a map", ty.name()),
                        )
                        .with_help("a key is an Int, a String or a Bool"),
                    );
                    open = true;
                }
                Some(ty) => self.expect_key(found, *key_ty.get_or_insert(ty), key.span),
            }
            let found = self.typed(value, true, value_ty);
            match found.written() {
                None => open = true,
                Some(Type::Nil) => {
                    self.error(Diagnostic::new(Code::E220, value.span, "A map can't hold `nil`"));
                    open = true;
                }
                Some(ty) if ty != *value_ty.get_or_insert(ty) => {
                    let expected = value_ty.unwrap_or(ty).name();
                    self.error(Diagnostic::new(
                        Code::E220,
                        value.value_span(),
                        format!("This map holds {} values, and this is {}", expected, found.a()),
                    ));
                }
                Some(_) => {}
            }
        }
        match (key_ty, value_ty) {
            (Some(key), Some(value)) if !open => Type::map(key, value).into(),
            _ => Ty::Unknown,
        }
    }

    /// The type of a list's items, or an error if it isn't a list.
    fn item_of(&mut self, ty: Ty, span: Span, what: &str) -> Ty {
        match ty {
            Ty::List(item) => (*item).into(),
            ty if ty.is_open() => ty,
            ty => {
                self.error(Diagnostic::new(
                    Code::E218,
                    span,
                    format!("{}, and this is {}", what, ty.a()),
                ));
                Ty::Unknown
            }
        }
    }

    fn expect_int(&mut self, expr: &Expr, what: &str) {
        let ty = self.expr(expr, true);
        if !ty.fits(Ty::Int) {
            self.error(Diagnostic::new(
                Code::E219,
                expr.span,
                format!("{} must be an Int, found {}", what, ty.a()),
            ));
        }
    }

    /// `[a, b, c]`: every item has the type of the first one, or the one the
    /// place wants.
    fn list(&mut self, items: &[Expr], wanted: Option<Type>, span: Span) -> Ty {
        let mut item_ty = match wanted {
            Some(Type::List(item)) => Some(*item),
            _ => None,
        };
        if items.is_empty() && item_ty.is_none() {
            let help = match wanted {
                Some(Type::Map(_)) => "an empty map is `[:]`",
                _ => "write it where the list is declared: `var xs: [Int] = []`",
            };
            self.error(
                Diagnostic::new(Code::E217, span, "The type of this empty list isn't known")
                    .with_help(help),
            );
            return Ty::Unknown;
        }
        let mut open = false;
        for item in items {
            let found = self.typed(item, true, item_ty);
            let Some(ty) = found.written() else {
                open = true;
                continue;
            };
            if ty == Type::Nil {
                self.error(Diagnostic::new(
                    Code::E220,
                    item.span,
                    "A list can't hold `nil`",
                ));
                open = true;
            } else if ty != *item_ty.get_or_insert(ty) {
                let expected = Ty::from(item_ty.unwrap_or(ty));
                self.error(Diagnostic::new(
                    Code::E220,
                    item.value_span(),
                    format!("This list holds {} items, and this is {}", expected.name(), found.a()),
                ));
            }
        }
        match item_ty {
            Some(ty) if !open => Type::list(ty).into(),
            _ => Ty::Unknown,
        }
    }

    /// What a `for` or a quantifier goes through. Opens a scope with its
    /// names, which the caller closes.
    fn header(&mut self, header: &Header, span: Span) {
        let item = match &header.end {
            Some(end) => {
                self.expect_int(&header.over, "The start of a range");
                self.expect_int(end, "The end of a range");
                Ty::Unknown
            }
            None => {
                let list = self.expr(&header.over, true);
                let help = match list {
                    Ty::Map(_) => "go through its keys: `for k in keys(m)`",
                    _ => "to count, use a range: `for i in 0..n`",
                };
                let errors = self.errors.len();
                let item = self.item_of(list, header.over.span, "It can only go through a list or a range");
                if let Some(error) = self.errors.get_mut(errors) {
                    error.help = Some(help.to_string());
                }
                match item {
                    Ty::Never => Ty::Unknown,
                    item => item,
                }
            }
        };
        if header.second.as_ref() == Some(&header.first) {
            self.error(Diagnostic::new(
                Code::E206,
                span,
                format!("'{}' is used for both the position and the item", header.first),
            ));
        }
        let mut scope = HashMap::new();
        for (name, ty) in [(header.item_name(), item), (header.index_name(), Ty::Int)] {
            if let Some(name) = name {
                scope.insert(name.to_string(), Binding { ty, kind: Kind::Each });
            }
        }
        self.scopes.push(scope);
    }

    fn assign_item(&mut self, name: &str, path: &[Step], value: &Expr, span: Span) -> Ty {
        let variable = self.lookup(name);
        let mut ty = variable.map_or(Ty::Unknown, |variable| variable.ty);
        for step in path {
            ty = match step {
                Step::Index(index) => self.place(ty, index, span),
                Step::Field(field) => self.field(ty, field),
            };
        }
        let found = self.typed(value, true, ty.written());
        if let Some(error) = self.immutable(name, variable, span) {
            self.error(error);
        } else if !found.fits(ty) {
            self.error(Diagnostic::new(
                Code::E209,
                value.value_span(),
                format!("Cannot put {} in '{}' here: it must be {}", found.a(), name, ty.a()),
            ));
        }
        Ty::Nil
    }

    /// Why a name can't be assigned, unless it is a `var`.
    fn immutable(&self, name: &str, variable: Option<Binding>, span: Span) -> Option<Diagnostic> {
        let copy = format!("copy it into a `var` first: `var copy = {}`", name);
        let (code, why, help) = match variable.map(|variable| variable.kind) {
            None => return Some(self.undefined(name, span)),
            Some(Kind::Var) => return None,
            Some(Kind::Let) => (
                Code::E207,
                "it was declared with `let`",
                "declare it with `var` to make it mutable".to_string(),
            ),
            Some(Kind::Param) => (Code::E208, "parameters are immutable", copy),
            Some(Kind::Each) => (Code::E221, "the loop gives it its value", copy),
        };
        let message = format!("Cannot assign to '{}': {}", name, why);
        Some(Diagnostic::new(code, span, message).with_help(help))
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
            In => {
                match right {
                    Ty::Map((key, _)) => self.expect_key(left, *key, span),
                    _ => self.error(
                        Diagnostic::new(
                            Code::E218,
                            span,
                            format!("`in` looks for a key in a map, and this is {}", right.a()),
                        )
                        .with_help("for a list, use a `for` or, in a contract, `exists y in xs: y == x`"),
                    ),
                }
                Ty::Bool
            }
            Add if left == Ty::String && right == Ty::String => Ty::String,
            Add if matches!(left, Ty::List(_)) && left == right => left,
            Add | Sub | Mul | FloorDiv if numbers => promoted,
            Div if numbers => Ty::Float,
            Mod if left == Ty::Int && right == Ty::Int => Ty::Int,
            Add | Sub | Mul | Div | FloorDiv | Mod => {
                let verb = match op {
                    Add => "add",
                    Sub => "subtract",
                    Mul => "multiply",
                    Div => "divide",
                    Mod => "take the remainder of",
                    _ => "floor-divide",
                };
                let mut error = Diagnostic::new(
                    Code::E203,
                    span,
                    format!("Cannot {} {} and {}", verb, left.name(), right.name()),
                );
                if let (Add, Ty::List(item)) = (op, left)
                    && right == Ty::from(*item)
                {
                    error = error.with_help("to add one item, put it in a list: `xs + [item]`");
                } else if matches!(op, Add) && (left == Ty::String || right == Ty::String) {
                    error = error.with_help("to join it to a String, convert it: `str(x)`");
                } else if matches!(op, Mod) && numbers {
                    error = error.with_help("`%` works between two Ints");
                }
                self.error(error);
                Ty::Unknown
            }
            Equal | NotEqual if left == right || numbers => Ty::Bool,
            Less | LessEqual | Greater | GreaterEqual if numbers || left == Ty::String && right == left => {
                Ty::Bool
            }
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
                    "only two numbers or two Strings can be ordered"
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
        let known = self.structs.iter().find(|known| known.name == name);
        if let Some(ty) = known {
            let message = format!("'{}' is a struct, not a value", name);
            let help = format!("make one: `{}`", ty.example());
            return Diagnostic::new(Code::E201, span, message).with_help(help);
        }
        if self.predicates.iter().any(|known| known.name == name) {
            let message = format!("'{}' is a predicate, not a value", name);
            return Diagnostic::new(Code::E201, span, message)
                .with_help(format!("say what it is about: `{}(...)`", name));
        }
        Diagnostic::new(Code::E201, span, format!("Undefined variable '{}'", name)).with_help(self.sees)
    }

    fn error(&mut self, diagnostic: Diagnostic) {
        self.errors.push(diagnostic);
    }
}

/// The names that the parameters give.
fn frame(params: &[Param]) -> HashMap<String, Binding> {
    let binding = |param: &Param| Binding { ty: param.ty.into(), kind: Kind::Param };
    params.iter().map(|param| (param.name.clone(), binding(param))).collect()
}

/// Whether an expression is an empty list or map, or holds only those: nothing
/// in it tells its type.
fn is_bare(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Grouping(inner) => is_bare(inner),
        ExprKind::List { items, .. } => items.iter().all(is_bare),
        ExprKind::Map { pairs, .. } => pairs.iter().all(|(_, value)| is_bare(value)),
        ExprKind::Block(items) => items.last().is_some_and(is_bare),
        _ => false,
    }
}

/// Whether values of type `ty` have a `wanted` somewhere inside.
fn holds(ty: Type, wanted: &'static Struct, seen: &mut Vec<&'static Struct>) -> bool {
    match ty {
        Type::List(item) => holds(*item, wanted, seen),
        Type::Map((_, value)) => holds(*value, wanted, seen),
        Type::Struct(ty) if ty == wanted => true,
        Type::Struct(ty) => {
            let new = !seen.contains(&ty);
            seen.push(ty);
            new && ty.fields().iter().any(|field| holds(field.ty, wanted, seen))
        }
        _ => false,
    }
}

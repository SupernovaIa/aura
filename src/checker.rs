//! Static type checker (D11, D17): a pass between the parser and the backend.
//!
//! It walks the whole program before anything runs and collects every type
//! error it finds, in source order. After an error it carries on with an
//! `Unknown` type, so one mistake isn't reported again at each later use.

use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{
    BinaryOp, Change, Expr, ExprKind, FieldName, Function, Header, LogicalOp, Param, Predicate, Step, Struct, Type, UnaryOp,
};
use crate::contract;
use crate::builtin;
use crate::diagnostic::{Code, Diagnostic, Span};
use crate::verifier::changes;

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
    Maybe(&'static Type),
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
            Type::Maybe(ty) => Ty::Maybe(ty),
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
            Ty::Maybe(ty) => Some(Type::Maybe(ty)),
            Ty::Never | Ty::Unknown => None,
        }
    }

    fn name(self) -> String {
        let name = match self {
            Ty::List(item) => return Type::List(item).name(),
            Ty::Map(pair) => return Type::Map(pair).name(),
            Ty::Maybe(ty) => return Type::Maybe(ty).name(),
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
            Ty::List(_) | Ty::Maybe(Type::List(_)) => format!("a list {}", self.name()),
            Ty::Map(_) | Ty::Maybe(Type::Map(_)) => format!("a map {}", self.name()),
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
    /// Its number. Another name spelled the same has another one.
    id: usize,
}

/// A variable, or something inside it: `answer.steps`.
type Place = (usize, Vec<Part>);

#[derive(Clone, PartialEq)]
enum Part {
    Field(String),
    /// `[index]`, only in clauses: how it is written, and the names in it. The same index
    /// is the same item until one of them changes.
    Item(String, Vec<usize>),
}

/// Whether what happens to `changed` also happens to `place`.
fn is_inside(place: &Place, changed: &Place) -> bool {
    let index = |part: &Part| matches!(part, Part::Item(_, names) if names.contains(&changed.0));
    place.0 == changed.0 && place.1.starts_with(&changed.1) || place.1.iter().any(index)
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
    let mut checker = Checker {
        scopes: vec![HashMap::new()],
        functions: functions
            .into_iter()
            .map(|function| (function.name.clone(), function))
            .collect(),
        structs: Vec::new(),
        predicates: Vec::new(),
        current: None,
        sees: OUTSIDE,
        in_clause: false,
        bindings: 0,
        sure: Vec::new(),
        changed: Vec::new(),
        breaks: false,
        errors: Vec::new(),
    };
    for Global { name, ty, mutable } in globals {
        let kind = if mutable { Kind::Var } else { Kind::Let };
        checker.bind(name, ty.into(), kind);
    }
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
    /// How many names there have been.
    bindings: usize,
    /// What can be `nil`, by its type, and isn't here (D35).
    sure: Vec<Place>,
    /// Everything assigned so far, in order.
    changed: Vec<Place>,
    /// Whether the loop being checked has a `break`.
    breaks: bool,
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
        let outer_scopes = self.enter(predicate.params());
        self.sees = "a predicate sees only its parameters";
        self.clause(predicate.clause(), "A predicate");
        self.sees = OUTSIDE;
        (self.scopes, self.sure) = outer_scopes;
    }

    /// Start a function or a predicate, which sees only its parameters. Gives what
    /// there was, to put it back.
    fn enter(&mut self, params: &[Param]) -> (Vec<HashMap<String, Binding>>, Vec<Place>) {
        let outer = std::mem::replace(&mut self.scopes, vec![HashMap::new()]);
        for param in params {
            self.bind(param.name.clone(), param.ty.into(), Kind::Param);
        }
        (outer, std::mem::take(&mut self.sure))
    }

    /// A new name in the innermost scope.
    fn bind(&mut self, name: String, ty: Ty, kind: Kind) {
        let binding = Binding { ty, kind, id: self.bindings };
        self.bindings += 1;
        self.scopes.last_mut().expect("there is always a scope").insert(name, binding);
    }

    fn function(&mut self, function: &Rc<Function>) {
        // A function sees only its parameters and the other functions (D16).
        let outer_scopes = self.enter(&function.params);
        let outer_function = self.current.replace(Rc::clone(function));

        self.contract(function);

        let expected = Ty::from(function.return_type);
        let body = self.typed(&function.body, expected != Ty::Nil, Some(function.return_type));
        if !self.fits(body, expected, &function.body) {
            let error = Self::wrong_result(function, body, function.body.value_span());
            self.error(error);
        }

        self.current = outer_function;
        (self.scopes, self.sure) = outer_scopes;
    }

    /// The clauses of a function's contract, which see its parameters and,
    /// in an `ensures`, `result` (D19).
    fn contract(&mut self, function: &Function) {
        self.sees = "a contract sees only the parameters and, in an `ensures`, `result`";
        for clause in &function.requires {
            self.fact(clause, "A `requires`");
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
                self.scopes.push(HashMap::new());
                self.bind("result".to_string(), function.return_type.into(), Kind::Let);
                let before = self.sure.clone();
                for clause in &function.ensures {
                    self.fact(clause, "An `ensures`");
                }
                // The body can't count on what it has to do.
                self.sure = before;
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

    /// A clause that holds from here on.
    fn fact(&mut self, clause: &Expr, what: &str) {
        self.clause(clause, what);
        self.in_clause = true;
        let sure = self.says(clause, true);
        self.in_clause = false;
        self.sure.extend(sure);
    }

    // --- What isn't `nil` (D35) ---

    /// The variable or field that an expression is, if it is only that. In a clause, where
    /// nothing changes, an item too.
    fn place_of(&self, expr: &Expr) -> Option<Place> {
        match &expr.bare().kind {
            ExprKind::Variable(name) => Some((self.lookup(name)?.id, Vec::new())),
            ExprKind::Field { value, field } => {
                let (id, mut fields) = self.place_of(value)?;
                fields.push(Part::Field(field.name.clone()));
                Some((id, fields))
            }
            ExprKind::Index { list, index } if self.in_clause => {
                let (id, mut parts) = self.place_of(list)?;
                let names = contract::names(index).into_iter();
                let names: Option<Vec<usize>> = names.map(|name| Some(self.lookup(name)?.id)).collect();
                parts.push(Part::Item(contract::text(index), names?));
                Some((id, parts))
            }
            _ => None,
        }
    }

    /// The type of a variable or a field where it is read: without its `?` if
    /// it isn't `nil` here.
    fn read(&self, expr: &Expr, ty: Ty) -> Ty {
        let Ty::Maybe(sure) = ty else { return ty };
        if !self.place_of(expr).is_some_and(|place| self.sure.contains(&place)) {
            return ty;
        }
        expr.change.set(Change::Sure(*sure));
        (*sure).into()
    }

    /// What surely isn't `nil` when this condition, already checked, is `truth`.
    fn says(&self, condition: &Expr, truth: bool) -> Vec<Place> {
        match &condition.kind {
            ExprKind::Grouping(inner) => self.says(inner, truth),
            ExprKind::Unary { op: UnaryOp::Not, right } => self.says(right, !truth),
            ExprKind::Logical { left, op, right } => {
                let mut left = self.says(left, truth);
                let right = self.says(right, truth);
                if truth == (*op == LogicalOp::And) {
                    left.extend(right);
                } else {
                    left.retain(|place| right.contains(place));
                }
                left
            }
            ExprKind::Binary { left, op, right } => {
                let other = match (left.is_nil(), right.is_nil()) {
                    (true, false) => right,
                    (false, true) => left,
                    _ => return Vec::new(),
                };
                match op {
                    BinaryOp::Equal if !truth => self.place_of(other).into_iter().collect(),
                    BinaryOp::NotEqual if truth => self.place_of(other).into_iter().collect(),
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        }
    }

    /// The same, without what has been assigned since `changed` had this length:
    /// a condition can have a block inside.
    fn says_since(&self, condition: &Expr, truth: bool, since: usize) -> Vec<Place> {
        let mut places = self.says(condition, truth);
        places.retain(|place| !self.changed[since..].iter().any(|changed| is_inside(place, changed)));
        places
    }

    /// Something is assigned, or may be: what was known of it is gone.
    fn forget(&mut self, changed: Place) {
        self.sure.retain(|place| !is_inside(place, &changed));
        self.changed.push(changed);
    }

    /// Forget what a loop changes on any of its turns.
    fn forget_changes(&mut self, parts: &[&Expr]) {
        let mut found = Vec::new();
        parts.iter().for_each(|part| changes(part, &mut found));
        for (name, fields) in found {
            if let Some(binding) = self.lookup(name) {
                self.forget((binding.id, fields.iter().map(|field| Part::Field(field.name.clone())).collect()));
            }
        }
    }

    /// `value` goes to `place`. It has to be asked with what is known before.
    fn is_sure(&self, value: &Expr) -> bool {
        let value = value.bare();
        match value.change.get() {
            Change::Maybe(_) => !gives_nil(value),
            Change::Sure(_) => true,
            Change::Same => self.place_of(value).is_some_and(|place| self.sure.contains(&place)),
        }
    }

    /// An assignment to a place whose type is `ty`.
    fn assign(&mut self, place: Place, ty: Ty, value: &Expr) {
        let sure = matches!(ty, Ty::Maybe(_)) && self.is_sure(value);
        self.forget(place.clone());
        if sure {
            self.sure.push(place);
        }
    }

    /// Something that can be `nil` is where it can't.
    fn may_be_nil(&mut self, expr: &Expr, needed: Type) {
        let mut value = expr.bare();
        while let ExprKind::Block(items) = &value.kind
            && let Some(last) = items.last()
        {
            value = last.bare();
        }
        let needed = Ty::from(needed).a();
        let (message, help) = match self.place_of(value) {
            Some(_) => {
                let name = contract::text(value);
                (
                    format!("'{}' can be `nil`, and here it has to be {}", name, needed),
                    match self.in_clause {
                        true => format!("say in the clause what happens then: `{name} == nil or ...`, or `{name} != nil and ...`"),
                        false => format!("check it first: `if {} != nil {{ ... }}`", name),
                    },
                )
            }
            None if self.in_clause => (
                format!("This can be `nil`, and here it has to be {}", needed),
                "give it a name with a `predicate`: `predicate good(x: Int?) { x == nil or x > 0 }`".to_string(),
            ),
            None => (
                format!("This can be `nil`, and here it has to be {}", needed),
                "give it a name and check it: `let x = ...`, and then `if x != nil { ... }`".to_string(),
            ),
        };
        self.error(Diagnostic::new(Code::E227, value.span, message).with_help(help));
    }

    /// The type of an expression whose value can't be `nil` where it is.
    fn sure(&mut self, expr: &Expr) -> Ty {
        let ty = self.expr(expr, true);
        self.without_nil(ty, expr)
    }

    fn without_nil(&mut self, ty: Ty, expr: &Expr) -> Ty {
        match ty {
            Ty::Maybe(sure) => {
                self.may_be_nil(expr, *sure);
                (*sure).into()
            }
            ty => ty,
        }
    }

    /// Whether a value fits where it goes. If all that is wrong is that it can
    /// be `nil`, that is already reported.
    fn fits(&mut self, found: Ty, expected: Ty, expr: &Expr) -> bool {
        if let Ty::Maybe(sure) = found
            && expected == Ty::from(*sure)
        {
            self.may_be_nil(expr, *sure);
            return true;
        }
        found.fits(expected)
    }

    /// Both sides of a binary operation.
    fn sides(&mut self, left: &Expr, op: BinaryOp, right: &Expr, wanted: Option<Type>) -> (Ty, Ty) {
        // `[] + xs`, `xs == []`, `x == nil`: each side can tell the other's type.
        let swap = is_blank(left) && !is_blank(right);
        let (first, second) = if swap { (right, left) } else { (left, right) };
        let mut ty = self.typed(first, true, wanted);
        let equality = matches!(op, BinaryOp::Equal | BinaryOp::NotEqual);
        let other = if equality {
            let mut other = self.typed(second, true, ty.written());
            // Compared with `nil`, it is as it was declared, even where it was checked.
            let declared = |ty: &mut Ty, expr: &Expr| {
                if let Change::Sure(sure) = expr.bare().change.get() {
                    expr.bare().change.set(Change::Same);
                    *ty = Type::maybe(sure).into();
                }
            };
            if other == Ty::Nil {
                declared(&mut ty, first);
            } else if ty == Ty::Nil {
                declared(&mut other, second);
            }
            // A side that is always there, or never, next to one that can be missing.
            let lift = |ty: &mut Ty, expr: &Expr, other: Ty| {
                if let Ty::Maybe(sure) = other
                    && (*ty == Ty::Nil || *ty == Ty::from(*sure))
                {
                    become_maybe(expr, Type::Maybe(sure));
                    *ty = other;
                }
            };
            lift(&mut ty, first, other);
            lift(&mut other, second, ty);
            other
        } else {
            ty = self.without_nil(ty, first);
            let other = self.typed(second, true, ty.written());
            self.without_nil(other, second)
        };
        if swap { (other, ty) } else { (ty, other) }
    }

    /// One of the ways an `if` can go, when `says` is what isn't `nil` there.
    /// Gives what isn't `nil` at its end too.
    fn way(&mut self, branch: &Expr, used: bool, wanted: Option<Type>, says: Vec<Place>) -> (Ty, Vec<Place>) {
        let before = self.sure.clone();
        self.sure.extend(says);
        let ty = self.as_it_comes(branch, used, wanted);
        (ty, std::mem::replace(&mut self.sure, before))
    }

    /// The body of a loop, whose condition and invariants say this. After it, all that
    /// is sure is `before`, unless the only way out is through its condition.
    fn turn(&mut self, body: &Expr, before: Vec<Place>, says: Vec<Place>, at_the_end: Vec<Place>) {
        let after: Vec<Place> = self.sure.iter().cloned().chain(at_the_end).collect();
        self.sure.extend(says);
        let outer = std::mem::replace(&mut self.breaks, false);
        self.expr(body, false);
        let breaks = std::mem::replace(&mut self.breaks, outer);
        self.sure = if breaks { before } else { after };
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
            .with_optional_help(match (function.return_type, found) {
                (Type::Maybe(_), Ty::Nil) => Some("end it with `nil`, for when there is nothing to return"),
                _ => None,
            })
        }
    }

    /// The type of an expression. `used` says whether its value is needed,
    /// which matters for an `if` without `else` (D15).
    fn expr(&mut self, expr: &Expr, used: bool) -> Ty {
        self.typed(expr, used, None)
    }

    /// `expr`, when the place it goes in already has a type. Only an empty list
    /// and `nil` need to know: everything else has a type of its own. Where a `T?` is
    /// wanted, a `T` becomes one.
    fn typed(&mut self, expr: &Expr, used: bool, wanted: Option<Type>) -> Ty {
        let ty = self.as_it_comes(expr, used, wanted);
        match wanted {
            Some(wanted @ Type::Maybe(sure))
                if ty == Ty::from(*sure) || ty == Ty::Nil && gives_nil(expr) =>
            {
                become_maybe(expr, wanted);
                wanted.into()
            }
            _ => ty,
        }
    }

    /// The same, but a `T` is still a `T` where a `T?` is wanted: it's what tells that
    /// a block or an `if` is never `nil`.
    fn as_it_comes(&mut self, expr: &Expr, used: bool, wanted: Option<Type>) -> Ty {
        expr.change.set(Change::Same);
        self.own_type(expr, used, wanted)
    }

    fn own_type(&mut self, expr: &Expr, used: bool, wanted: Option<Type>) -> Ty {
        let span = expr.span;
        // What a `T` inside a `T?` would want.
        let inside = wanted.map(Type::sure);
        match &expr.kind {
            ExprKind::Int(_) => Ty::Int,
            ExprKind::Float(_) => Ty::Float,
            ExprKind::Str(_) => Ty::String,
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Nil => Ty::Nil,
            ExprKind::Variable(name) => match self.lookup(name) {
                Some(binding) => self.read(expr, binding.ty),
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
                let right_ty = self.sure(right);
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
                let (left, right) = self.sides(left, *op, right, inside);
                self.binary(left, *op, right, span)
            }
            ExprKind::Logical { left, op, right } => {
                let what = match op {
                    LogicalOp::And => "Each side of `and`",
                    LogicalOp::Or => "Each side of `or`",
                };
                let since = self.changed.len();
                let left_ty = self.sure(left);
                self.expect_bool(left_ty, left.span, what);
                // The right side only runs if the left one doesn't decide.
                let says = self.says_since(left, *op == LogicalOp::And, since);
                let before = self.sure.clone();
                self.sure.extend(says);
                let right_ty = self.sure(right);
                self.expect_bool(right_ty, right.span, what);
                self.sure.retain(|place| before.contains(place));
                Ty::Bool
            }
            ExprKind::Print(value) => {
                self.expr(value, true);
                Ty::Nil
            }
            ExprKind::Assert(clause) => {
                self.fact(clause, "An `assert`");
                Ty::Nil
            }
            ExprKind::Declare {
                name,
                mutable,
                annotation,
                value,
                ty: written,
            } => {
                let mut ty = match self.typed(value, true, *annotation) {
                    // The rest of the block never runs; don't pin a type.
                    Ty::Never => Ty::Unknown,
                    ty => ty,
                };
                if let Some(annotation) = annotation {
                    let annotation = Ty::from(*annotation);
                    if !self.fits(ty, annotation, value) {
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
                if let Some(ty) = ty.written() {
                    let _ = written.set(ty);
                }
                if self.scopes.last().is_some_and(|scope| scope.contains_key(name)) {
                    self.error(Diagnostic::new(
                        Code::E206,
                        span,
                        format!("'{}' is already declared in this block", name),
                    ));
                } else {
                    let kind = if *mutable { Kind::Var } else { Kind::Let };
                    let place = (self.bindings, Vec::new());
                    self.assign(place, ty, value);
                    self.bind(name.clone(), ty, kind);
                }
                Ty::Nil
            }
            ExprKind::Assign { name, value } => {
                let variable = self.lookup(name);
                let value_ty = self.typed(value, true, variable.and_then(|v| v.ty.written()));
                let error = match variable {
                    Some(Binding { ty, kind: Kind::Var, .. }) if !self.fits(value_ty, ty, value) => Some(
                        Diagnostic::new(
                            Code::E209,
                            value.span,
                            format!(
                                "Cannot assign {} to '{}', which holds {}",
                                value_ty.a(),
                                name,
                                ty.a()
                            ),
                        )
                        .with_optional_help((ty == Ty::Nil).then(|| {
                            format!("say what it can hold: `var {}: {}? = nil`", name, value_ty.name())
                        })),
                    ),
                    variable => self.immutable(name, variable, span),
                };
                if let Some(error) = error {
                    self.error(error);
                }
                if let Some(Binding { ty, id, .. }) = variable {
                    self.assign((id, Vec::new()), ty, value);
                }
                Ty::Nil
            }
            ExprKind::AssignItem { name, path, value } => self.assign_item(name, path, value, span),
            ExprKind::Field { value, field } => {
                let ty = self.sure(value);
                let ty = self.field(ty, field);
                self.read(expr, ty)
            }
            ExprKind::New { ty, fields } => self.new_struct(ty, fields, span),
            ExprKind::SortBy { list, field } => {
                let ty = self.sure(list);
                self.sort_by(ty, field, list.span);
                ty
            }
            ExprKind::List { items, item } => {
                let ty = self.list(items, inside, span);
                if let Ty::List(ty) = ty {
                    let _ = item.set(*ty);
                }
                ty
            }
            ExprKind::Map { pairs, types } => {
                let ty = self.map(pairs, inside, span);
                if let Ty::Map(pair) = ty {
                    let _ = types.set(*pair);
                }
                ty
            }
            ExprKind::Index { list, index } => {
                let list_ty = self.sure(list);
                let ty = self.place(list_ty, index, list.span);
                self.read(expr, ty)
            }
            ExprKind::Slice { list, start, end } => {
                let list_ty = self.typed(list, true, inside);
                let list_ty = self.without_nil(list_ty, list);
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
                let ty = self.sure(body);
                self.expect_bool(ty, body.span, "What a `forall` or `exists` says");
                self.scopes.pop();
                Ty::Bool
            }
            ExprKind::Sum { value, header, condition } => {
                self.only_in_clauses("`sum`", span, "add them in a `for` loop, and use the `sum` in the function's `ensures`");
                self.header(header, span);
                let before = self.sure.clone();
                if let Some(condition) = condition {
                    let ty = self.sure(condition);
                    self.expect_bool(ty, condition.span, "The `if` of a sum");
                    let sure = self.says(condition, true);
                    self.sure.extend(sure);
                }
                let ty = self.sure(value);
                if !ty.fits(Ty::Int) {
                    let help = match ty {
                        Ty::Float => "the sum of some Floats depends on the order they are added in: compare each one instead",
                        Ty::Bool => "to count the ones that meet a condition, write `sum(1 for x in xs if x > 0)`",
                        _ => "say what to add of each one: `sum(e.amount for e in es)`",
                    };
                    let message = format!("A sum adds Ints, and this is {}", ty.a());
                    self.error(Diagnostic::new(Code::E203, value.span, message).with_help(help));
                }
                self.sure = before;
                self.scopes.pop();
                Ty::Int
            }
            ExprKind::For {
                header,
                invariants,
                body,
            } => {
                self.header(header, span);
                self.forget_changes(&[body]);
                let before = self.sure.clone();
                // An invariant is about the position, not about one item.
                let item = header
                    .item_name()
                    .and_then(|name| self.scopes.last_mut()?.remove_entry(name));
                for invariant in invariants {
                    self.fact(invariant, "A loop invariant");
                }
                if let (Some((name, binding)), Some(scope)) = (item, self.scopes.last_mut()) {
                    scope.insert(name, binding);
                }
                self.turn(body, before, Vec::new(), Vec::new());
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
                let since = self.changed.len();
                let condition_ty = self.sure(condition);
                self.expect_bool(condition_ty, condition.span, "An `if` condition");
                let yes = self.says_since(condition, true, since);
                let no = self.says_since(condition, false, since);
                match else_branch {
                    Some(else_branch) => {
                        // An empty list in one takes its type from the other.
                        let ((mut then_ty, then_sure), (mut else_ty, else_sure)) = if is_bare(then_branch) {
                            let way = self.way(else_branch, used, wanted, no);
                            (self.way(then_branch, used, wanted.or(way.0.written()), yes), way)
                        } else {
                            let way = self.way(then_branch, used, wanted, yes);
                            let wanted = wanted.or(way.0.written());
                            (way, self.way(else_branch, used, wanted, no))
                        };
                        self.sure = after(then_ty, then_sure, else_ty, else_sure);
                        // Only if one of them can be `nil`: without it, the whole can't.
                        let maybe = match (then_ty, else_ty, wanted) {
                            (Ty::Maybe(_), ..) => then_ty.written(),
                            (_, Ty::Maybe(_), _) => else_ty.written(),
                            (Ty::Nil, ..) | (_, Ty::Nil, _) if then_ty != else_ty => wanted,
                            _ => None,
                        };
                        if let Some(maybe @ Type::Maybe(sure)) = maybe {
                            for (ty, branch) in [(&mut then_ty, then_branch), (&mut else_ty, else_branch)] {
                                if *ty == Ty::from(*sure) || *ty == Ty::Nil && gives_nil(branch) {
                                    become_maybe(branch, maybe);
                                    *ty = maybe.into();
                                }
                            }
                        }
                        self.join(then_ty, else_ty, else_branch.value_span())
                    }
                    None => {
                        let (then_ty, then_sure) = self.way(then_branch, false, None, yes);
                        let else_sure = self.sure.iter().cloned().chain(no).collect();
                        self.sure = after(then_ty, then_sure, Ty::Nil, else_sure);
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
                self.forget_changes(&[condition, body]);
                let before = self.sure.clone();
                let since = self.changed.len();
                let condition_ty = self.sure(condition);
                self.expect_bool(condition_ty, condition.span, "A `while` condition");
                let yes = self.says_since(condition, true, since);
                let no = self.says_since(condition, false, since);
                // The invariants are looked at before the condition.
                let after = std::mem::replace(&mut self.sure, before.clone());
                let mut always = Vec::new();
                for invariant in invariants {
                    self.fact(invariant, "A loop invariant");
                    always.extend(self.says_since(invariant, true, since));
                }
                self.sure = after.into_iter().chain(always).collect();
                self.turn(body, before, yes, no);
                Ty::Nil
            }
            ExprKind::Break => {
                self.breaks = true;
                Ty::Never
            }
            ExprKind::Continue => Ty::Never,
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
                    if !value.as_ref().map_or(found.fits(expected), |value| self.fits(found, expected, value)) {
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
            ty = self.as_it_comes(item, used && is_last, if is_last { wanted } else { None });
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
            if !self.fits(found, param.ty.into(), arg) {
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
            .map(|(i, arg)| {
                let ty = self.typed(arg, true, (name == "join" && i == 0).then_some(texts));
                self.without_nil(ty, arg)
            })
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
            if !self.fits(found, wanted, value) {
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
                let found = self.sure(index);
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
            let found = self.sure(key);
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
                    let name = |ty: Option<Type>, other: &str| ty.map_or(other.to_string(), |ty| ty.name());
                    let (keys, values) = (name(key_ty, "String"), name(value_ty, "Int"));
                    let help = format!("write its type where it goes, with a `?`: `[{keys}: {values}?]`");
                    self.error(Diagnostic::new(Code::E220, value.span, "This map can't hold `nil`").with_help(help));
                    open = true;
                }
                Some(ty) if !self.fits(found, (*value_ty.get_or_insert(ty)).into(), value) => {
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
        let ty = self.sure(expr);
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
                let sure = item_ty.map_or("Int".to_string(), |ty| ty.name());
                let help = format!("write its type where it goes, with a `?`: `[{sure}?]`");
                self.error(Diagnostic::new(Code::E220, item.span, "This list can't hold `nil`").with_help(help));
                open = true;
            } else if !self.fits(found, (*item_ty.get_or_insert(ty)).into(), item) {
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
                let list = self.sure(&header.over);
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
        self.scopes.push(HashMap::new());
        for (name, ty) in [(header.item_name(), item), (header.index_name(), Ty::Int)] {
            if let Some(name) = name {
                self.bind(name.to_string(), ty, Kind::Each);
            }
        }
    }

    fn assign_item(&mut self, name: &str, path: &[Step], value: &Expr, span: Span) -> Ty {
        let variable = self.lookup(name);
        let mut ty = variable.map_or(Ty::Unknown, |variable| variable.ty);
        // The fields before the first index.
        let mut fields = Vec::new();
        let mut in_item = false;
        // What can't be `nil` when the value gets there, and how it is written.
        let mut needed: Vec<(Place, String)> = Vec::new();
        let mut text = name.to_string();
        for step in path {
            if let Ty::Maybe(sure) = ty {
                match variable {
                    Some(variable) if !in_item => needed.push(((variable.id, fields.clone()), text.clone())),
                    _ => {
                        let message = "What is inside an item that can be `nil` can't be changed in place";
                        self.error(Diagnostic::new(Code::E227, span, message).with_help(
                            "copy the item into a `var`, and when it isn't `nil`, change the copy and assign it back",
                        ));
                    }
                }
                ty = (*sure).into();
            }
            if let Step::Field(field) = step {
                text.push_str(&format!(".{}", field.name));
            }
            match step {
                Step::Field(field) if !in_item => fields.push(Part::Field(field.name.clone())),
                _ => in_item = true,
            }
            ty = match step {
                Step::Index(index) => self.place(ty, index, span),
                Step::Field(field) => self.field(ty, field),
            };
        }
        let found = self.typed(value, true, ty.written());
        // After the value, which can have a block that changes it.
        if let Some((_, text)) = needed.iter().find(|(place, _)| !self.sure.contains(place)) {
            let message = format!("'{}' can be `nil`, and then there is nothing to change inside it", text);
            let help = format!("check it first: `if {} != nil {{ ... }}`", text);
            self.error(Diagnostic::new(Code::E227, span, message).with_help(help));
        }
        if let Some(error) = self.immutable(name, variable, span) {
            self.error(error);
        } else if !self.fits(found, ty, value) {
            self.error(Diagnostic::new(
                Code::E209,
                value.value_span(),
                format!("Cannot put {} in '{}' here: it must be {}", found.a(), name, ty.a()),
            ));
        }
        if let Some(variable) = variable {
            // An item isn't a place of its own: nothing is known about it.
            self.assign((variable.id, fields), if in_item { Ty::Unknown } else { ty }, value);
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
                let maybe = match (a, b) {
                    (Ty::Nil, ty) | (ty, Ty::Nil) => ty.written().map(Type::maybe),
                    (Ty::Maybe(_), _) => a.written(),
                    _ => b.written(),
                };
                let error = Diagnostic::new(
                    Code::E210,
                    else_span,
                    format!(
                        "The branches of this `if` have different types: {} and {}",
                        a.name(),
                        b.name()
                    ),
                );
                self.error(error.with_optional_help(match maybe {
                    Some(ty @ Type::Maybe(sure)) if [a, b].iter().all(|side| {
                        [Ty::Nil, ty.into(), (*sure).into()].contains(side)
                    }) => Some(format!("write the type where it goes: `let x: {} = if ...`", ty.name())),
                    _ => None,
                }));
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
                if matches!(op, Equal | NotEqual) && (left == Ty::Nil || right == Ty::Nil) {
                    let other = if left == Ty::Nil { right } else { left };
                    let message = format!("This is {}, which is never `nil`", other.a());
                    self.error(
                        Diagnostic::new(Code::E204, span, message)
                            .with_help(format!("only something of type `{}?` can be", other.name())),
                    );
                    return Ty::Unknown;
                }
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

/// Write down that the value of an expression is read as this `T?`.
fn become_maybe(expr: &Expr, ty: Type) {
    expr.change.set(match expr.change.get() {
        // It already was one before it was read as a `T`.
        Change::Sure(_) => Change::Same,
        _ => Change::Maybe(ty),
    });
}

/// What isn't `nil` after an `if`: what isn't at the end of the ways that get there.
fn after(a: Ty, mut sure_a: Vec<Place>, b: Ty, sure_b: Vec<Place>) -> Vec<Place> {
    if a == Ty::Never {
        return sure_b;
    }
    if b != Ty::Never {
        sure_a.retain(|place| sure_b.contains(place));
    }
    sure_a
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

/// Whether an expression gives a `nil` that is written in it, and not the one of
/// something without a value.
fn gives_nil(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Nil => true,
        ExprKind::Grouping(inner) => gives_nil(inner),
        ExprKind::Block(items) => items.last().is_some_and(gives_nil),
        ExprKind::If { then_branch, else_branch: Some(else_branch), .. } => gives_nil(then_branch) && gives_nil(else_branch),
        _ => false,
    }
}

/// Whether nothing in an expression tells its type, and it does nothing either: it
/// can be checked after what goes behind it, whatever that changes.
fn is_blank(expr: &Expr) -> bool {
    let is_literal = |key: &Expr| matches!(key.kind, ExprKind::Int(_) | ExprKind::Str(_));
    match &expr.kind {
        ExprKind::Nil => true,
        ExprKind::Grouping(inner) => is_blank(inner),
        ExprKind::List { items, .. } => items.iter().all(is_blank),
        ExprKind::Map { pairs, .. } => pairs.iter().all(|(key, value)| is_literal(key) && is_blank(value)),
        ExprKind::Block(items) => matches!(&items[..], [only] if is_blank(only)),
        _ => false,
    }
}

/// Whether values of type `ty` have a `wanted` somewhere inside.
fn holds(ty: Type, wanted: &'static Struct, seen: &mut Vec<&'static Struct>) -> bool {
    match ty {
        Type::List(item) | Type::Maybe(item) => holds(*item, wanted, seen),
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

//! The verifier (D12, D20): proves every contract before the program runs.
//!
//! It runs each function once with symbols instead of values, through every
//! branch at the same time. What it knows at each point is a list of *facts*;
//! each clause that must hold there becomes a question for the solver: is it
//! true whenever those facts are?
//!
//! - A call is seen through its contract, never its body: the caller proves
//!   each `requires` and may then use each `ensures`.
//! - A loop is seen through its invariant: it must hold when the loop starts
//!   and after any one turn, and it is all that is known afterwards about the
//!   variables the loop assigns.
//! - Operations that can stop the program (overflow, division by zero,
//!   ordering a NaN) keep their runtime check, so the code after them may
//!   rely on having passed it.
//!
//! The code at the top level is verified like the body of a function.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ast::{BinaryOp, Expr, ExprKind, Function, LogicalOp, Type, UnaryOp};
use crate::contract;
use crate::diagnostic::{Code, Diagnostic, Span};
use crate::solver::{self, Answer, Question};

pub enum Failure {
    /// Contracts that don't hold, or that the solver can't decide.
    Program(Vec<Diagnostic>),
    /// Something around the program went wrong (Z3 is missing, say), not the
    /// program itself.
    Tool(String),
}

/// Prove every contract of a program that has passed the type checker.
pub fn verify(items: &[Expr]) -> Result<(), Failure> {
    let functions: HashMap<String, Rc<Function>> = items
        .iter()
        .filter_map(|item| match &item.kind {
            ExprKind::Function(function) => Some((function.name.clone(), Rc::clone(function))),
            _ => None,
        })
        .collect();

    let mut claims = Vec::new();
    for item in items {
        if let ExprKind::Function(function) = &item.kind {
            let mut verifier = Verifier::new(&functions, Some(function));
            verifier.function(function);
            claims.append(&mut verifier.claims);
        }
    }
    let mut verifier = Verifier::new(&functions, None);
    let _ = verifier.block(items);
    claims.append(&mut verifier.claims);

    let questions: Vec<Question> = claims.iter_mut().map(Claim::question).collect();
    let answers = solver::ask(&questions).map_err(Failure::Tool)?;

    // The same clause can fail on several ways out: one error is enough.
    let mut seen = HashSet::new();
    let mut errors: Vec<Diagnostic> = Vec::new();
    for (claim, answer) in claims.into_iter().zip(answers) {
        let key = (claim.code.as_str(), claim.span.start, claim.message.clone());
        if let Some(error) = claim.error(answer)
            && seen.insert(key)
        {
            errors.push(error);
        }
    }
    errors.sort_by_key(|error| error.span.start);
    if errors.is_empty() {
        Ok(())
    } else {
        Err(Failure::Program(errors))
    }
}

/// Something that must be proven, and how to report it if it can't be.
struct Claim {
    script: String,
    goal: String,
    code: Code,
    span: Span,
    /// The clause as source text.
    clause: String,
    /// What goes wrong: "This call can break ...".
    message: String,
    help: String,
    /// The names in the clause, and their values as SMT terms.
    names: Vec<(String, String)>,
    /// The enclosing function's parameters that the clause doesn't mention.
    params: Vec<(String, String)>,
    /// Whether the facts leave out something that is true of the real
    /// program, so the counterexample may be impossible.
    loose: bool,
}

impl Claim {
    fn question(&mut self) -> Question {
        Question {
            script: std::mem::take(&mut self.script),
            goal: std::mem::take(&mut self.goal),
            values: self
                .names
                .iter()
                .chain(&self.params)
                .map(|(_, term)| term.clone())
                .collect(),
        }
    }

    fn error(self, answer: Answer) -> Option<Diagnostic> {
        let values = match answer {
            Answer::Proven => return None,
            Answer::Unknown => {
                return Some(
                    Diagnostic::new(
                        Code::E408,
                        self.span,
                        format!(
                            "Can't prove `{}`, or find a case where it fails",
                            self.clause
                        ),
                    )
                    .with_help("the solver gave up: add an `assert` with a simpler step before this point"),
                );
            }
            Answer::Refuted(values) => values,
        };
        let list = |names: &[(String, String)], values: &[String]| -> String {
            let pairs: Vec<String> = names
                .iter()
                .zip(values)
                .map(|((name, _), value)| format!("{} = {}", name, value))
                .collect();
            pairs.join(", ")
        };
        let (own, params) = values.split_at(self.names.len());
        let mut message = self.message;
        if !own.is_empty() {
            message.push_str(&format!(" ({})", list(&self.names, own)));
        }
        if !params.is_empty() {
            message.push_str(&format!(" when {}", list(&self.params, params)));
        }
        let help = if self.loose {
            format!(
                "{}; if these values can't happen, say why in a loop's `invariant` or in the `ensures` of a function it calls",
                self.help
            )
        } else {
            self.help
        };
        Some(Diagnostic::new(self.code, self.span, message).with_help(help))
    }
}

/// A value the verifier only knows as a formula.
#[derive(Clone, PartialEq)]
struct Term {
    smt: String,
    ty: Type,
}

impl Term {
    fn new(smt: impl Into<String>, ty: Type) -> Self {
        Term { smt: smt.into(), ty }
    }

    fn nil() -> Self {
        // All `nil`s are equal, so any constant does.
        Term::new("true", Type::Nil)
    }

    /// The value of an `Int` written as a number.
    fn number(&self) -> Option<i128> {
        let digits = self.smt.strip_prefix("(- ").and_then(|s| s.strip_suffix(')'));
        match digits {
            Some(digits) => digits.parse::<i128>().ok().map(|n| -n),
            None => self.smt.parse().ok(),
        }
    }
}

fn sort(ty: Type) -> &'static str {
    match ty {
        Type::Int => "Int",
        Type::Float => "(_ FloatingPoint 11 53)",
        Type::Bool | Type::Nil => "Bool",
        Type::String => "String",
    }
}

fn float(x: f64) -> Term {
    Term::new(format!("((_ to_fp 11 53) #x{:016x})", x.to_bits()), Type::Float)
}

fn string(text: &str) -> Term {
    const LAST: u32 = 0x2ffff;
    let mut smt = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => smt.push_str("\"\""),
            ' '..='~' if c != '\\' => smt.push(c),
            c if (c as u32) < LAST => smt.push_str(&format!("\\u{{{:x}}}", c as u32)),
            // Z3's characters end here. The rest become three characters, so
            // different strings stay different, also when joined.
            c => smt.push_str(&format!(
                "\\u{{{:x}}}\\u{{{:x}}}\\u{{{:x}}}",
                LAST,
                0x100 + (c as u32 >> 12),
                0x100 + (c as u32 & 0xfff)
            )),
        }
    }
    smt.push('"');
    Term::new(smt, Type::String)
}

fn and(a: &str, b: &str) -> String {
    match (a, b) {
        ("true", other) | (other, "true") => other.to_string(),
        _ => format!("(and {} {})", a, b),
    }
}

fn not(a: &str) -> String {
    format!("(not {})", a)
}

fn in_range(int: &str) -> String {
    format!("(<= (- {}) {} {})", i64::MIN.unsigned_abs(), int, i64::MAX)
}

/// A side of an operation that works on Floats. An `Int` that isn't a plain
/// number goes through `to_float`, which the solver only knows to give equal
/// results for equal values.
fn promote(term: &Term) -> String {
    match (term.ty, term.number()) {
        (Type::Int, Some(n)) => float(n as f64).smt,
        (Type::Int, None) => format!("(to_float {})", term.smt),
        _ => term.smt.clone(),
    }
}

/// An operation: what must be true for it to work at runtime (besides an
/// `Int` result being in range), and its result.
fn binary(left: &Term, op: BinaryOp, right: &Term) -> (String, Term) {
    use BinaryOp::*;
    let (l, r) = (&left.smt, &right.smt);
    let always = || "true".to_string();
    let ints = left.ty == Type::Int && right.ty == Type::Int;

    if ints && !matches!(op, Div) {
        let int = |smt: String| Term::new(smt, Type::Int);
        let bool = |symbol: &str| Term::new(format!("({} {} {})", symbol, l, r), Type::Bool);
        return match op {
            Add => (always(), int(format!("(+ {} {})", l, r))),
            Sub => (always(), int(format!("(- {} {})", l, r))),
            Mul => (always(), int(format!("(* {} {})", l, r))),
            // `div` rounds down for a positive divisor, but up for a negative
            // one; flipping both signs gives the same quotient.
            FloorDiv | Div => match right.number() {
                Some(n) if n > 0 => (always(), int(format!("(div {} {})", l, r))),
                _ => (
                    not(&format!("(= {} 0)", r)),
                    int(format!("(ite (> {r} 0) (div {l} {r}) (div (- {l}) (- {r})))")),
                ),
            },
            Equal => (always(), bool("=")),
            NotEqual => (always(), Term::new(not(&bool("=").smt), Type::Bool)),
            Less => (always(), bool("<")),
            LessEqual => (always(), bool("<=")),
            Greater => (always(), bool(">")),
            GreaterEqual => (always(), bool(">=")),
        };
    }

    let numbers = [left, right]
        .iter()
        .all(|term| matches!(term.ty, Type::Int | Type::Float));
    if numbers {
        let (l, r) = (promote(left), promote(right));
        let float = |smt: String| Term::new(smt, Type::Float);
        let ordered = |symbol: &str| {
            (
                format!("(not (or (fp.isNaN {}) (fp.isNaN {})))", l, r),
                Term::new(format!("({} {} {})", symbol, l, r), Type::Bool),
            )
        };
        let nonzero = not(&format!("(fp.isZero {})", r));
        return match op {
            Add => (always(), float(format!("(fp.add RNE {} {})", l, r))),
            Sub => (always(), float(format!("(fp.sub RNE {} {})", l, r))),
            Mul => (always(), float(format!("(fp.mul RNE {} {})", l, r))),
            Div => (nonzero, float(format!("(fp.div RNE {} {})", l, r))),
            FloorDiv => (
                nonzero,
                float(format!("(fp.roundToIntegral RTN (fp.div RNE {} {}))", l, r)),
            ),
            Equal => (always(), Term::new(format!("(fp.eq {} {})", l, r), Type::Bool)),
            NotEqual => (
                always(),
                Term::new(not(&format!("(fp.eq {} {})", l, r)), Type::Bool),
            ),
            Less => ordered("fp.lt"),
            LessEqual => ordered("fp.leq"),
            Greater => ordered("fp.gt"),
            GreaterEqual => ordered("fp.geq"),
        };
    }

    // What is left is joining strings, and comparing two values of one type.
    match op {
        Add => (always(), Term::new(format!("(str.++ {} {})", l, r), Type::String)),
        NotEqual => (always(), Term::new(format!("(not (= {} {}))", l, r), Type::Bool)),
        _ => (always(), Term::new(format!("(= {} {})", l, r), Type::Bool)),
    }
}

fn negate(right: &Term) -> Term {
    match (right.ty, right.number()) {
        (Type::Float, _) => Term::new(format!("(fp.neg {})", right.smt), Type::Float),
        (_, Some(n)) if n < 0 => Term::new((-n).to_string(), Type::Int),
        _ => Term::new(format!("(- {})", right.smt), Type::Int),
    }
}

/// A contract clause as a formula: whether it can be evaluated without an
/// error, and its value. It holds when both are true, exactly when the
/// runtime check would pass. Integers have no limits here (D19).
fn formula(expr: &Expr, names: &dyn Fn(&str) -> Term) -> (String, Term) {
    let fine = || "true".to_string();
    match &expr.kind {
        ExprKind::Int(n) => (fine(), Term::new(n.to_string(), Type::Int)),
        ExprKind::Float(x) => (fine(), float(*x)),
        ExprKind::Str(s) => (fine(), string(s)),
        ExprKind::Bool(b) => (fine(), Term::new(b.to_string(), Type::Bool)),
        ExprKind::Nil => (fine(), Term::nil()),
        ExprKind::Variable(name) => (fine(), names(name)),
        ExprKind::Grouping(inner) => formula(inner, names),
        ExprKind::Unary { op, right } => {
            let (works, right) = formula(right, names);
            let value = match op {
                UnaryOp::Negate => negate(&right),
                UnaryOp::Not => Term::new(not(&right.smt), Type::Bool),
            };
            (works, value)
        }
        ExprKind::Logical { left, op, right } => {
            let (left_works, left) = formula(left, names);
            let (right_works, right) = formula(right, names);
            // The right side only has to work when it is reached.
            let (symbol, skipped) = match op {
                LogicalOp::And => ("and", not(&left.smt)),
                LogicalOp::Or => ("or", left.smt.clone()),
            };
            let works = match right_works.as_str() {
                "true" => left_works,
                _ => and(&left_works, &format!("(or {} {})", skipped, right_works)),
            };
            let value = format!("({} {} {})", symbol, left.smt, right.smt);
            (works, Term::new(value, Type::Bool))
        }
        ExprKind::Binary { left, op, right } => {
            let (left_works, left) = formula(left, names);
            let (right_works, right) = formula(right, names);
            let (works, value) = binary(&left, *op, &right);
            (and(&and(&left_works, &right_works), &works), value)
        }
        _ => unreachable!("the checker only lets formulas through (E401)"),
    }
}

/// What is known at one point of the program.
#[derive(Clone)]
struct State {
    /// The value of each variable, innermost scope last. In a function, the
    /// first scope holds the parameters.
    scopes: Vec<Vec<(String, Term)>>,
    facts: Vec<String>,
    /// See `Claim::loose`.
    loose: bool,
}

struct Loop<'a> {
    invariants: &'a [Expr],
    /// How many scopes were open when the loop started.
    depth: usize,
    /// The state at each `break`.
    breaks: Vec<State>,
}

/// The value of an expression, or `None` if it never finishes: every path
/// through it ends in `return`, `break` or `continue`. The state means
/// nothing after a `None`.
type Eval = Option<Term>;

struct Verifier<'a> {
    functions: &'a HashMap<String, Rc<Function>>,
    /// `None` for the code at the top level.
    current: Option<&'a Function>,
    /// SMT declarations. They only give names to values, so they are valid
    /// on every path; what depends on the path goes in `State::facts`.
    declarations: String,
    count: usize,
    state: State,
    loops: Vec<Loop<'a>>,
    claims: Vec<Claim>,
}

impl<'a> Verifier<'a> {
    fn new(functions: &'a HashMap<String, Rc<Function>>, current: Option<&'a Function>) -> Self {
        Verifier {
            functions,
            current,
            declarations: format!(
                "(declare-fun to_float (Int) {})\n",
                sort(Type::Float)
            ),
            count: 0,
            state: State {
                scopes: vec![Vec::new()],
                facts: Vec::new(),
                loose: false,
            },
            loops: Vec::new(),
            claims: Vec::new(),
        }
    }

    fn function(&mut self, function: &'a Function) {
        for param in &function.params {
            let value = self.unknown(param.ty);
            self.declare(&param.name, value);
        }
        for clause in &function.requires {
            let holds = self.clause(clause, None);
            self.assume(holds);
        }
        if let Some(result) = self.expr(&function.body) {
            self.leave(result, function.body.value_span());
        }
    }

    /// Every `ensures` must hold wherever the function returns.
    fn leave(&mut self, result: Term, from: Span) {
        let Some(function) = self.current else { return };
        for clause in &function.ensures {
            let mut names: Vec<(String, Term)> = self.state.scopes[0].clone();
            names.push(("result".to_string(), result.clone()));
            self.claim(
                clause,
                names,
                Code::E404,
                clause.span,
                format!(
                    "'{}' can break its `ensures {}`",
                    function.name,
                    contract::text(clause)
                ),
                format!("fix the value it returns on line {}", from.start.line),
            );
        }
    }

    // --- Facts and claims ---

    fn assume(&mut self, fact: String) {
        if fact != "true" {
            self.state.facts.push(fact);
        }
    }

    /// A clause as one formula, with the names in scope and maybe `result`.
    fn clause(&self, clause: &Expr, result: Option<&Term>) -> String {
        let (works, value) = formula(clause, &|name| match result {
            Some(result) if name == "result" => result.clone(),
            _ => self.lookup(name),
        });
        and(&works, &value.smt)
    }

    /// Record that a clause must be proven here, then rely on it: a failure
    /// is reported once, not again by everything that follows from it.
    fn claim(
        &mut self,
        clause: &Expr,
        names: Vec<(String, Term)>,
        code: Code,
        span: Span,
        message: String,
        help: String,
    ) {
        let find = |name: &str| -> Option<Term> {
            names
                .iter()
                .rev()
                .find(|(other, _)| other == name)
                .map(|(_, term)| term.clone())
        };
        let (works, value) = formula(clause, &|name| find(name).expect("checked before"));
        let goal = and(&works, &value.smt);

        let shown: Vec<(String, String)> = contract::names(clause)
            .into_iter()
            .filter_map(|name| Some((name.to_string(), find(name)?)))
            .filter(|(_, term)| term.ty != Type::Nil)
            .map(|(name, term)| (name, term.smt))
            .collect();
        let params: Vec<(String, String)> = match self.current {
            Some(_) => self.state.scopes[0]
                .iter()
                .filter(|(_, term)| term.ty != Type::Nil)
                .map(|(name, term)| (name.clone(), term.smt.clone()))
                .filter(|param| !shown.contains(param))
                .collect(),
            None => Vec::new(),
        };

        let mut script = self.declarations.clone();
        for fact in &self.state.facts {
            script.push_str(&format!("(assert {})\n", fact));
        }
        // With plain numbers there is nothing to doubt: `divide(7, 0)`.
        let fixed = params.is_empty() && shown.iter().all(|(_, term)| !term.starts_with('v'));
        // The solver doesn't know which Float an Int becomes.
        let converts = script.contains("(to_float ") || goal.contains("(to_float ");
        self.claims.push(Claim {
            script,
            goal: goal.clone(),
            code,
            span,
            clause: contract::text(clause),
            message,
            help,
            names: shown,
            params,
            loose: !fixed && (self.state.loose || converts),
        });
        self.assume(goal);
    }

    /// A new value of which only the type is known.
    fn unknown(&mut self, ty: Type) -> Term {
        if ty == Type::Nil {
            return Term::nil();
        }
        self.count += 1;
        let name = format!("v{}", self.count);
        self.declarations
            .push_str(&format!("(declare-const {} {})\n", name, sort(ty)));
        if ty == Type::Int {
            // True of every Int, whatever the path.
            self.declarations
                .push_str(&format!("(assert {})\n", in_range(&name)));
        }
        Term::new(name, ty)
    }

    /// Give a name to a value, so using it twice doesn't repeat its formula.
    fn named(&mut self, term: Term) -> Term {
        if !term.smt.starts_with('(') || term.number().is_some() {
            return term;
        }
        self.count += 1;
        let name = format!("v{}", self.count);
        self.declarations.push_str(&format!(
            "(define-const {} {} {})\n",
            name,
            sort(term.ty),
            term.smt
        ));
        Term::new(name, term.ty)
    }

    // --- Variables ---

    fn lookup(&self, name: &str) -> Term {
        self.state
            .scopes
            .iter()
            .rev()
            .flat_map(|scope| scope.iter().rev())
            .find(|(other, _)| other == name)
            .map(|(_, term)| term.clone())
            .expect("the checker rejects undefined names")
    }

    fn declare(&mut self, name: &str, value: Term) {
        let scope = self.state.scopes.last_mut().expect("there is always a scope");
        scope.push((name.to_string(), value));
    }

    fn assign(&mut self, name: &str, value: Term) {
        let variable = self
            .state
            .scopes
            .iter_mut()
            .rev()
            .flat_map(|scope| scope.iter_mut().rev())
            .find(|(other, _)| other == name);
        if let Some((_, term)) = variable {
            *term = value;
        }
    }

    /// Every name in scope, outermost first.
    fn visible(&self) -> Vec<(String, Term)> {
        self.state.scopes.iter().flatten().cloned().collect()
    }

    // --- Paths ---

    /// One state for two paths that meet. `first` is true on the path of
    /// `a`. Both share their first `base` facts and have the same variables.
    fn join(&mut self, first: &str, base: usize, a: State, b: State) -> State {
        let mut facts = a.facts[..base].to_vec();
        for (path, condition) in [(&a, first.to_string()), (&b, not(first))] {
            for fact in &path.facts[base..] {
                if *fact != condition {
                    facts.push(format!("(=> {} {})", condition, fact));
                }
            }
        }
        let mut scopes = a.scopes;
        for (scope, other) in scopes.iter_mut().zip(b.scopes) {
            for ((_, term), (_, other)) in scope.iter_mut().zip(other) {
                *term = self.choose(first, term.clone(), other);
            }
        }
        State {
            scopes,
            facts,
            loose: a.loose || b.loose,
        }
    }

    fn choose(&mut self, first: &str, a: Term, b: Term) -> Term {
        if a == b {
            return a;
        }
        let ty = a.ty;
        self.named(Term::new(format!("(ite {} {} {})", first, a.smt, b.smt), ty))
    }

    /// Run one of two expressions depending on a condition.
    fn branch(
        &mut self,
        condition: &Term,
        then: impl FnOnce(&mut Self) -> Eval,
        otherwise: impl FnOnce(&mut Self) -> Eval,
    ) -> Eval {
        let condition = self.named(condition.clone()).smt;
        let before = self.state.clone();
        let base = before.facts.len();

        self.assume(condition.clone());
        let then_value = then(self);
        let then_state = std::mem::replace(&mut self.state, before);
        self.assume(not(&condition));
        let else_value = otherwise(self);

        match (then_value, else_value) {
            (Some(a), Some(b)) => {
                let else_state = self.state.clone();
                self.state = self.join(&condition, base, then_state, else_state);
                Some(self.choose(&condition, a, b))
            }
            (Some(value), None) => {
                self.state = then_state;
                Some(value)
            }
            (None, value) => value,
        }
    }

    // --- Expressions ---

    fn block(&mut self, items: &'a [Expr]) -> Eval {
        let mut last = Term::nil();
        for item in items {
            last = self.expr(item)?;
        }
        Some(last)
    }

    fn expr(&mut self, expr: &'a Expr) -> Eval {
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::Nil => Some(formula(expr, &|_| Term::nil()).1),
            ExprKind::Variable(name) => Some(self.lookup(name)),
            ExprKind::Grouping(inner) => self.expr(inner),
            ExprKind::Unary { op, right } => {
                let right = self.expr(right)?;
                match op {
                    UnaryOp::Not => Some(Term::new(not(&right.smt), Type::Bool)),
                    UnaryOp::Negate => Some(self.checked("true".to_string(), negate(&right))),
                }
            }
            ExprKind::Binary { left, op, right } => {
                let left = self.expr(left)?;
                let right = self.expr(right)?;
                let (works, value) = binary(&left, *op, &right);
                Some(self.checked(works, value))
            }
            ExprKind::Logical { left, op, right } => {
                let left = self.expr(left)?;
                let skipped = |value: &'static str| {
                    move |_: &mut Self| -> Eval { Some(Term::new(value, Type::Bool)) }
                };
                match op {
                    LogicalOp::And => self.branch(&left, |v| v.expr(right), skipped("false")),
                    LogicalOp::Or => self.branch(&left, skipped("true"), |v| v.expr(right)),
                }
            }
            ExprKind::Print(value) => {
                self.expr(value)?;
                Some(Term::nil())
            }
            ExprKind::Declare { name, value, .. } => {
                let value = self.expr(value)?;
                let value = self.named(value);
                self.declare(name, value);
                Some(Term::nil())
            }
            ExprKind::Assign { name, value } => {
                let value = self.expr(value)?;
                let value = self.named(value);
                self.assign(name, value);
                Some(Term::nil())
            }
            ExprKind::Assert(clause) => {
                let names = self.visible();
                self.claim(
                    clause,
                    names,
                    Code::E407,
                    clause.span,
                    format!("This `assert {}` can fail", contract::text(clause)),
                    "fix the code before it, or the `assert`".to_string(),
                );
                Some(Term::nil())
            }
            ExprKind::Block(items) => {
                self.state.scopes.push(Vec::new());
                let value = self.block(items)?;
                self.state.scopes.pop();
                Some(value)
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let condition = self.expr(condition)?;
                match else_branch {
                    Some(else_branch) => self.branch(
                        &condition,
                        |v| v.expr(then_branch),
                        |v| v.expr(else_branch),
                    ),
                    None => self.branch(
                        &condition,
                        |v| v.expr(then_branch).map(|_| Term::nil()),
                        |_| Some(Term::nil()),
                    ),
                }
            }
            ExprKind::While {
                condition,
                invariants,
                body,
            } => self.repeat(condition, invariants, body),
            ExprKind::Break => {
                if let Some(current) = self.loops.last_mut() {
                    let mut state = self.state.clone();
                    state.scopes.truncate(current.depth);
                    current.breaks.push(state);
                }
                None
            }
            ExprKind::Continue => {
                self.end_of_turn();
                None
            }
            ExprKind::Function(_) => Some(Term::nil()),
            ExprKind::Return(value) => {
                let result = match value {
                    Some(value) => self.expr(value)?,
                    None => Term::nil(),
                };
                self.leave(result, expr.span);
                None
            }
            ExprKind::Call { name, args } => self.call(name, args, expr.span),
        }
    }

    /// The result of an operation that has passed its runtime checks.
    fn checked(&mut self, works: String, value: Term) -> Term {
        self.assume(works);
        if value.ty == Type::Int && value.number().is_none() {
            let value = self.named(value);
            self.assume(in_range(&value.smt));
            return value;
        }
        value
    }

    fn call(&mut self, name: &str, args: &'a [Expr], span: Span) -> Eval {
        let function = Rc::clone(&self.functions[name]);
        let mut names = Vec::new();
        for (param, arg) in function.params.iter().zip(args) {
            let value = self.expr(arg)?;
            names.push((param.name.clone(), self.named(value)));
        }
        for clause in &function.requires {
            self.claim(
                clause,
                names.clone(),
                Code::E403,
                span,
                format!(
                    "This call can break `requires {}` of '{}'",
                    contract::text(clause),
                    name
                ),
                "check it before calling, or require it in the caller too".to_string(),
            );
        }

        let result = self.unknown(function.return_type);
        if function.return_type != Type::Nil {
            self.state.loose = true;
        }
        if !function.ensures.is_empty() {
            names.push(("result".to_string(), result.clone()));
            for clause in &function.ensures {
                let (works, value) = formula(clause, &|name| {
                    names
                        .iter()
                        .find(|(other, _)| other == name)
                        .map(|(_, term)| term.clone())
                        .expect("a contract sees only parameters and `result`")
                });
                self.assume(and(&works, &value.smt));
            }
        }
        Some(result)
    }

    /// `while`: one turn stands for all of them.
    fn repeat(
        &mut self,
        condition: &'a Expr,
        invariants: &'a [Expr],
        body: &'a Expr,
    ) -> Eval {
        for invariant in invariants {
            let names = self.visible();
            self.claim(
                invariant,
                names,
                Code::E406,
                invariant.span,
                "This invariant can be false when the loop starts".to_string(),
                "fix the values the loop starts with, or the invariant".to_string(),
            );
        }

        // Forget what the loop changes: this is now the start of any turn.
        let mut assigned = Vec::new();
        assignments(condition, &mut assigned);
        assignments(body, &mut assigned);
        for name in assigned {
            // A name declared inside the loop isn't in scope yet.
            let known = self.visible().iter().any(|(other, _)| *other == name);
            if known {
                let value = self.lookup(&name);
                let value = self.unknown(value.ty);
                self.assign(&name, value);
                self.state.loose = true;
            }
        }
        for invariant in invariants {
            let holds = self.clause(invariant, None);
            self.assume(holds);
        }
        let base = self.state.facts.len();

        // The parser doesn't let the condition jump out of this loop.
        let condition = self.expr(condition)?;
        let condition = self.named(condition);
        let mut exit = self.state.clone();

        self.assume(condition.smt.clone());
        self.loops.push(Loop {
            invariants,
            depth: self.state.scopes.len(),
            breaks: Vec::new(),
        });
        if self.expr(body).is_some() {
            self.end_of_turn();
        }
        let finished = self.loops.pop().expect("pushed above");

        exit.facts.push(not(&condition.smt));
        for state in finished.breaks {
            let first = self.unknown(Type::Bool).smt;
            exit = self.join(&first, base, exit, state);
        }
        self.state = exit;
        Some(Term::nil())
    }

    /// Every invariant must hold again before the next turn.
    fn end_of_turn(&mut self) {
        let Some(current) = self.loops.last() else { return };
        let (invariants, depth) = (current.invariants, current.depth);
        let names: Vec<_> = self.state.scopes[..depth].iter().flatten().cloned().collect();
        for invariant in invariants {
            self.claim(
                invariant,
                names.clone(),
                Code::E406,
                invariant.span,
                "This invariant can be false after a turn of the loop".to_string(),
                "fix the loop's body, or the invariant".to_string(),
            );
        }
    }
}

/// The names assigned anywhere inside an expression, once each.
pub fn assignments(expr: &Expr, found: &mut Vec<String>) {
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Nil
        | ExprKind::Variable(_)
        | ExprKind::Break
        | ExprKind::Continue
        | ExprKind::Assert(_)
        | ExprKind::Function(_)
        | ExprKind::Return(None) => {}
        ExprKind::Assign { name, value } => {
            assignments(value, found);
            if !found.contains(name) {
                found.push(name.clone());
            }
        }
        ExprKind::Unary { right: inner, .. }
        | ExprKind::Grouping(inner)
        | ExprKind::Print(inner)
        | ExprKind::Declare { value: inner, .. }
        | ExprKind::Return(Some(inner)) => assignments(inner, found),
        ExprKind::Binary { left, right, .. } | ExprKind::Logical { left, right, .. } => {
            assignments(left, found);
            assignments(right, found);
        }
        ExprKind::Block(items) | ExprKind::Call { args: items, .. } => {
            for item in items {
                assignments(item, found);
            }
        }
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            assignments(condition, found);
            assignments(then_branch, found);
            if let Some(else_branch) = else_branch {
                assignments(else_branch, found);
            }
        }
        ExprKind::While { condition, body, .. } => {
            assignments(condition, found);
            assignments(body, found);
        }
    }
}

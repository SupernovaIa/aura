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
//!   ordering a NaN, an index out of range) keep their runtime check, so the code after them may
//!   rely on having passed it.
//!
//! A list is an array of items, one per integer, and a size (D23). What the
//! array has outside the size means nothing, and nothing can look at it. A map
//! is the list of its keys, where each one is in it, and their values (D24). A
//! struct is a datatype with one constructor (D31).
//!
//! The code at the top level is verified like the body of a function.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::ast::{
    BinaryOp, Change, Expr, ExprKind, FieldName, Function, Header, LogicalOp, Predicate, Step, Struct, Type, UnaryOp,
};
use crate::builtin;
use crate::contract;
use crate::diagnostic::{Code, Diagnostic, Pos, Span};
use crate::interpreter::Value;
use crate::solver::{self, Answer, Question};

mod ends;
mod sums;
mod texts;

pub enum Failure {
    /// Contracts that don't hold, or that the solver can't decide.
    Program(Vec<Diagnostic>),
    /// Something around the program went wrong (Z3 is missing, say), not the
    /// program itself.
    Tool(String),
}

/// Prove every contract of a program that has passed the type checker. With
/// `stops`, also that no operation can stop it (D28).
pub fn verify(items: &[Expr], stops: bool) -> Result<(), Failure> {
    let functions: HashMap<String, Rc<Function>> = items
        .iter()
        .filter_map(|item| match &item.kind {
            ExprKind::Function(function) => Some((function.name.clone(), Rc::clone(function))),
            _ => None,
        })
        .collect();

    let structs: Vec<&'static Struct> = items
        .iter()
        .filter_map(|item| match item.kind {
            ExprKind::Struct(ty) => Some(ty),
            _ => None,
        })
        .collect();

    sums::start();
    let mut claims = Vec::new();
    let mut endings = Vec::new();
    for item in items {
        if let ExprKind::Function(function) = &item.kind {
            let mut verifier = Verifier::new(&functions, &structs, Some(function), stops);
            verifier.function(function);
            claims.append(&mut verifier.claims);
            endings.append(&mut verifier.endings);
        }
    }
    let mut verifier = Verifier::new(&functions, &structs, None, stops);
    let _ = verifier.block(items);
    claims.append(&mut verifier.claims);
    endings.append(&mut verifier.endings);

    let questions: Vec<Question> = claims.iter_mut().map(Claim::question).collect();
    let mut answers = solver::ask(&questions).map_err(Failure::Tool)?;
    let small = smaller(&claims, &questions, &mut answers)?;
    real(&mut claims, &questions, small, &mut answers)?;

    // The same clause can fail on several ways out: one error is enough.
    let mut seen = HashSet::new();
    let mut errors: Vec<Diagnostic> = ends::errors(&endings).map_err(Failure::Tool)?;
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

/// Counterexamples with lists or maps tend to have thousands of items. Ask
/// again for each one with short ones and small numbers, and use it if there
/// is one. Also ask about the claims the solver gave up on: this can't prove
/// them, but a case where one fails is a case. Returns the questions with an answer
/// that is used, by the place of the claim, and the answer that it had before.
fn smaller(
    claims: &[Claim],
    questions: &[Question],
    answers: &mut [Answer],
) -> Result<HashMap<usize, (Question, Answer)>, Failure> {
    let mut used = shorter(claims, questions, answers, FEW)?;
    // Only a short list says something false of a sum (D38), and it may need more items.
    used.extend(shorter(claims, questions, answers, SHOWN)?);
    Ok(used)
}

/// The same, with this many items where the solver gave up.
fn shorter(
    claims: &[Claim],
    questions: &[Question],
    answers: &mut [Answer],
    few: usize,
) -> Result<HashMap<usize, (Question, Answer)>, Failure> {
    let mut again = Vec::new();
    let mut places = Vec::new();
    for (i, (claim, question)) in claims.iter().zip(questions).enumerate() {
        let terms = || claim.shown().map(|(_, term)| term);
        let collections = terms().any(|term| term.ty.is_collection());
        let sums = sums::has(&question.script);
        if few > FEW && !(sums && matches!(answers[i], Answer::Unknown)) {
            continue;
        }
        let unknown = matches!(answers[i], Answer::Unknown) && (sums || !claim.collections.is_empty());
        if !matches!(answers[i], Answer::Proven) && (collections || unknown) {
            // Where the solver gave up, very short ones may be within reach.
            let most = match answers[i] {
                Answer::Unknown => few,
                _ => SHOWN,
            };
            let near = claim.code != Code::E301;
            let mut question = question.clone();
            if let Some(script) = sums::short(&question.script, &question.goal, most) {
                question.script = script;
                question.models = true;
                // With the sums written out it is found soon or not at all.
                question.effort /= 5;
            }
            if let Answer::Unknown = answers[i] {
                // Asked in every way already: this is another question, and a short one.
                question.effort /= 2;
                for (name, term) in &claim.collections {
                    // Written one by one, its items need no `forall`, which is
                    // what the solver gets lost in.
                    if !has_maps(term.ty)
                        && let Some(limits) = limits(name, term.ty)
                    {
                        question.script = question.script.replace(&format!("(assert {})\n", limits), "");
                    }
                    let written = written(name, term.ty, most);
                    question.script.push_str(&format!("(assert (= {} {}))\n", name, written));
                    for limit in small(name, term.ty, most, near) {
                        question.script.push_str(&format!("(assert {})\n", limit));
                    }
                }
            }
            for (nth, term) in terms().enumerate() {
                // Asked by its own name, a Bool comes back as true or false
                // even when it stands for a `forall`.
                if term.ty == Type::Bool
                    && let Some((value, _)) = question.values.iter_mut().find(|(v, _)| *v == term.smt)
                {
                    *value = format!("shown_{}", nth);
                    question.script.push_str(&format!(
                        "(declare-const {value} Bool)\n(assert (= {value} {}))\n",
                        term.smt
                    ));
                }
                for limit in small(&term.smt, term.ty, most, near) {
                    question.script.push_str(&format!("(assert {})\n", limit));
                }
            }
            again.push(question);
            places.push(i);
        }
    }
    let found = solver::ask(&again).map_err(Failure::Tool)?;
    let mut used = HashMap::new();
    for ((place, question), answer) in places.into_iter().zip(again).zip(found) {
        if matches!(answer, Answer::Refuted(_)) {
            used.insert(place, (question, std::mem::replace(&mut answers[place], answer)));
        }
    }
    Ok(used)
}

/// Look for a case with real texts for every claim that fails (D36). The solver doesn't know
/// what `int` or `split` do, so the one it found may be impossible.
fn real(
    claims: &mut [Claim],
    questions: &[Question],
    mut small: HashMap<usize, (Question, Answer)>,
    answers: &mut [Answer],
) -> Result<(), Failure> {
    let mut left: Vec<usize> = (0..claims.len())
        .filter(|&i| matches!(answers[i], Answer::Refuted(_)) && !claims[i].calls.is_empty())
        .collect();
    // First with the small case, if there is one, and then with the other.
    for _ in 0..2 {
        let mut again = Vec::new();
        let mut places = Vec::new();
        for &i in &left {
            let (question, answer) = match small.get(&i) {
                Some((question, _)) => (question, &answers[i]),
                None => (&questions[i], &answers[i]),
            };
            let Answer::Refuted(values) = answer else { continue };
            if let Some(facts) = texts::real(&claims[i].calls, &values[claims[i].size..]) {
                let mut question = question.clone();
                question.script.push_str(&facts);
                // With everything written down it is found soon or not at all.
                question.effort = question.effort.min(solver::EFFORT / 2);
                again.push(question);
                places.push(i);
            }
        }
        left.clear();
        for (i, answer) in places.into_iter().zip(solver::ask(&again).map_err(Failure::Tool)?) {
            match answer {
                Answer::Refuted(_) => {
                    answers[i] = answer;
                    claims[i].loose &= !claims[i].only_texts;
                }
                // There is none with those texts, so the one it found is impossible.
                Answer::Proven | Answer::Impossible => match small.remove(&i) {
                    Some((_, first @ Answer::Refuted(_))) => {
                        answers[i] = first;
                        left.push(i);
                    }
                    _ => answers[i] = Answer::Impossible,
                },
                Answer::Unknown => {}
            }
        }
    }
    Ok(())
}

/// Something that must be proven, and how to report it if it can't be.
struct Claim {
    script: String,
    goal: String,
    code: Code,
    span: Span,
    /// What to say if the solver gives up: "Can't prove ...".
    unknown: String,
    /// What goes wrong: "This call can break ...".
    message: String,
    help: String,
    /// The names in the clause, and their values as SMT terms.
    names: Vec<(String, Term)>,
    /// The enclosing function's parameters that the clause doesn't mention.
    params: Vec<(String, Term)>,
    /// The values before the turn of the loop that breaks an invariant.
    before: Vec<(String, Term)>,
    /// What the clause depends on that is only known by what a contract says.
    origins: Vec<Origin>,
    /// Every list and map it can depend on of which only the type is known.
    collections: Names,
    /// The ones that the clause uses, to say what they mean.
    predicates: Vec<&'static Predicate>,
    /// Whether the facts leave out something that is true of the real
    /// program, so the counterexample may be impossible.
    loose: bool,
    /// Whether that is only because of the functions in `calls`.
    only_texts: bool,
    /// The calls to functions about text that it depends on.
    calls: Vec<texts::Call>,
    /// How many values its counterexample shows. The ones of `calls` come after them.
    size: usize,
    /// Whether it says that there is some item, which is what is hardest to prove.
    exists: bool,
}

impl Claim {
    /// Everything that a counterexample shows, in order.
    fn shown(&self) -> impl Iterator<Item = &(String, Term)> {
        self.names.iter().chain(&self.params).chain(&self.before)
    }

    fn question(&mut self) -> Question {
        let shown: Vec<_> = self.shown().flat_map(|(_, term)| parts(&term.smt, term.ty, SHOWN)).collect();
        self.size = shown.len();
        let (calls, all) = texts::calls(&self.script, &self.goal);
        self.calls = calls;
        self.only_texts &= all;
        Question {
            // There are many questions about what stops a program. Real ones
            // need much less than this, and the rest get no answer with more.
            effort: match self.code {
                Code::E403 | Code::E404 | Code::E406 | Code::E407 => solver::EFFORT,
                Code::E305 => solver::EFFORT / 20,
                _ => solver::EFFORT / 4,
            },
            values: shown
                .into_iter()
                .chain(self.calls.iter().flat_map(texts::Call::parts))
                .map(|(part, ty)| (part, ty == Type::String))
                .collect(),
            models: !sums::has(&self.script),
            script: std::mem::take(&mut self.script),
            goal: std::mem::take(&mut self.goal),
        }
    }

    fn error(self, answer: Answer) -> Option<Diagnostic> {
        let predicates = self.predicates.clone();
        self.says(answer).map(|error| contract::explained(error, &predicates))
    }

    fn says(self, answer: Answer) -> Option<Diagnostic> {
        let contracts = contracts(&self.origins);
        let values = match answer {
            Answer::Proven => return None,
            Answer::Unknown => {
                // An `assert` rarely helps to find the item.
                let step = match self.exists {
                    true => "say where the item is instead of `exists`, such as `xs[i - 1] == x`",
                    false => "add an `assert` with a simpler step before this point",
                };
                let help = match (self.code, contracts) {
                    (Code::E403 | Code::E404 | Code::E406 | Code::E407, None) => format!("the solver gave up: {}", step),
                    (Code::E403 | Code::E404 | Code::E406 | Code::E407, Some(contracts)) => format!(
                        "the solver gave up: if a fact is missing, say it in {}; if not, {}",
                        contracts, step
                    ),
                    (_, contracts) => format!(
                        "the solver gave up, so it may really happen: check the values first, or limit them with a `requires` or {}; if it can't, add an `assert` that says why",
                        contracts.as_deref().unwrap_or("an `invariant`")
                    ),
                };
                return Some(Diagnostic::new(Code::E408, self.span, self.unknown).with_help(help));
            }
            Answer::Impossible => {
                let help = format!(
                    "the solver knows little about what {} can give, and every case it found is impossible: if it always holds, check it in an `if`, and it will be known from there on",
                    texts::names(&self.calls)
                );
                return Some(Diagnostic::new(Code::E408, self.span, self.unknown).with_help(help));
            }
            Answer::Refuted(values) => values,
        };
        let mut values = values.into_iter();
        let mut list = |names: &[(String, Term)]| -> String {
            let pairs: Vec<String> = names
                .iter()
                .map(|(name, term)| format!("{} = {}", name, shown(term.ty, SHOWN, &mut values)))
                .collect();
            pairs.join(", ")
        };
        let mut message = self.message;
        if !self.names.is_empty() {
            message.push_str(&format!(" ({})", list(&self.names)));
        }
        if !self.params.is_empty() {
            message.push_str(&format!(" when {}", list(&self.params)));
        }
        if !self.before.is_empty() {
            message.push_str(&format!("; before that turn, {}", list(&self.before)));
        }
        let help = if self.loose {
            format!(
                "{}; if these values can't happen, say why in {}",
                self.help,
                contracts
                    .as_deref()
                    .unwrap_or("a loop's `invariant` or in the `ensures` of a function it calls")
            )
        } else {
            self.help
        };
        Some(Diagnostic::new(self.code, self.span, message).with_help(help))
    }
}

/// Where a value comes from when all that is known of it is what a contract says.
#[derive(Clone, PartialEq)]
struct Origin {
    from: Contract,
    /// The variable that the loop changes, or `result`.
    name: String,
    /// Whether the contract says anything about it.
    told: bool,
}

#[derive(Clone, PartialEq)]
enum Contract {
    /// A loop, by its line.
    Loop(usize),
    /// A call to a function.
    Call(String),
}

/// The contracts that can say more about some values, first those that say nothing.
fn contracts(origins: &[Origin]) -> Option<String> {
    let mut places: Vec<(&Contract, Vec<String>)> = Vec::new();
    for origin in origins {
        let at = places.iter().position(|(from, _)| **from == origin.from).unwrap_or_else(|| {
            places.push((&origin.from, Vec::new()));
            places.len() - 1
        });
        let name = match origin.from {
            Contract::Loop(_) => format!("`{}`", origin.name),
            Contract::Call(_) => "its result".to_string(),
        };
        if !origin.told && !places[at].1.contains(&name) {
            places[at].1.push(name);
        }
    }
    places.sort_by_key(|(_, untold)| untold.is_empty());
    let mut texts = places.into_iter().map(|(from, untold)| {
        let place = match from {
            Contract::Loop(line) => format!("an `invariant` of the loop on line {}", line),
            Contract::Call(name) => format!("an `ensures` of '{}'", name),
        };
        match untold.is_empty() {
            true => place,
            false => format!("{} (it has none about {})", place, untold.join(" or ")),
        }
    });
    let first = texts.next()?;
    Some(texts.fold(first, |all, text| format!("{}, or {}", all, text)))
}

/// A value the verifier only knows as a formula.
#[derive(Clone, PartialEq)]
struct Term {
    smt: String,
    ty: Type,
    /// The items of a list written as one (`[a, b]`), which make it simpler
    /// to work with than a list of which only the size is known. Of a struct,
    /// its fields, when they are known one by one. Of a `T?`, its value, or nothing
    /// if it is `nil`, when it is known which.
    items: Option<Vec<String>>,
}

impl Term {
    fn new(smt: impl Into<String>, ty: Type) -> Self {
        Term {
            smt: smt.into(),
            ty,
            items: None,
        }
    }

    fn nil() -> Self {
        // All `nil`s are equal, so any constant does.
        Term::new("true", Type::Nil)
    }

    /// The value, when it is one written in the program.
    fn value(&self) -> Option<Value> {
        match self.ty {
            Type::Int => i64::try_from(self.number()?).ok().map(Value::Int),
            Type::Float => {
                let (number, sign) = match self.smt.strip_prefix("(fp.neg ") {
                    Some(rest) => (rest.strip_suffix(')')?, -1.0),
                    None => (self.smt.as_str(), 1.0),
                };
                let bits = number.strip_prefix("((_ to_fp 11 53) #x")?.strip_suffix(')')?;
                let bits = u64::from_str_radix(bits, 16).ok()?;
                Some(Value::Float(sign * f64::from_bits(bits)))
            }
            Type::Bool => self.smt.parse().ok().map(Value::Bool),
            Type::String => {
                let text = self.smt.strip_prefix('"')?.strip_suffix('"')?;
                // More than Z3's characters: see `string`.
                let whole = !text.contains("\\u{2ffff}");
                whole.then(|| Value::Str(solver::unescape(&text.replace("\"\"", "\""))))
            }
            Type::List(ty) => {
                let items = self.items.as_ref()?;
                let values: Option<Vec<Value>> =
                    items.iter().map(|item| Term::new(item.clone(), *ty).value()).collect();
                Some(Value::List(*ty, Rc::new(values?)))
            }
            Type::Struct(of) => {
                self.items.as_ref()?;
                let values: Option<Vec<Value>> = fields(self).iter().map(Term::value).collect();
                Some(Value::Struct(of, Rc::new(values?)))
            }
            Type::Maybe(ty) => match self.items.as_deref()? {
                [value] => Term::new(value.as_str(), *ty).value(),
                _ => Some(Value::Nil),
            },
            _ => None,
        }
    }

    /// The term of a value.
    fn known(value: &Value) -> Term {
        match value {
            Value::Int(n) if *n < 0 => Term::new(format!("(- {})", n.unsigned_abs()), Type::Int),
            Value::Int(n) => Term::new(n.to_string(), Type::Int),
            Value::Float(x) => float(*x),
            Value::Str(s) => string(s),
            Value::Bool(b) => Term::new(b.to_string(), Type::Bool),
            Value::List(ty, items) => {
                let item = |item: &Value| match ty {
                    Type::Maybe(_) if *item == Value::Nil => as_maybe(&Term::nil(), *ty),
                    Type::Maybe(_) => as_maybe(&Term::known(item), *ty),
                    _ => Term::known(item),
                };
                list(items.iter().map(|one| item(one).smt).collect(), *ty)
            }
            _ => unreachable!("no function about text gives this"),
        }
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

fn sort(ty: Type) -> String {
    let name = match ty {
        Type::List(item) => return format!("(Seq_ {})", sort(*item)),
        Type::Map((key, value)) => return format!("(Map_ {} {})", sort(*key), sort(*value)),
        Type::Struct(of) => return format!("s_{}", of.name),
        Type::Maybe(ty) => return format!("(Opt_ {})", sort(*ty)),
        Type::Int => "Int",
        Type::Float => "(_ FloatingPoint 11 53)",
        Type::Bool | Type::Nil => "Bool",
        Type::String => "String",
    };
    name.to_string()
}

// --- Lists ---

/// What a script needs before it can talk about lists.
const LISTS: &str =
    "(declare-datatypes ((Seq_ 1)) ((par (T) ((seq_ (items (Array Int T)) (size Int))))))\n";

/// What it needs besides for maps: the keys in order, the position of each key
/// in that list, and the value of each key. Only the keys in the list count.
const MAPS: &str =
    "(declare-datatypes ((Map_ 2)) ((par (K V) ((map_ (order (Seq_ K)) (place (Array K Int)) (vals (Array K V)))))))\n";

/// The lists of keys of the maps that a question mentions. Nothing uses these names, but a solver
/// that first meets one of those lists inside a map, among other lists, says that its `size` is
/// ambiguous.
fn declare_keys(mentions: impl Fn(&str) -> bool) -> String {
    let keys = [Type::Int, Type::Bool, Type::String].map(sort);
    let keys = keys.iter().filter(|key| mentions(&format!("(Map_ {} ", key)));
    keys.map(|key| format!("(declare-const keys_{} (Seq_ {}))\n", key, key)).collect()
}

fn size(list: &str) -> String {
    format!("(size {})", list)
}

fn item(list: &str, index: &str) -> String {
    format!("(select (items {}) {})", list, index)
}

fn within(low: &str, value: &str, end: &str) -> String {
    format!("(and (<= {} {}) (< {} {}))", low, value, value, end)
}

/// A name for something bound inside a formula, that nothing in `parts` uses.
fn bound(parts: &[&str]) -> String {
    let taken = parts
        .iter()
        .flat_map(|part| part.split(|c: char| !c.is_ascii_alphanumeric()))
        .filter_map(|word| word.strip_prefix('q')?.parse::<u32>().ok())
        .max();
    format!("q{}", taken.map_or(0, |n| n + 1))
}

/// A list from its array and its size. It says its type because the solver
/// can't tell which one it is with lists inside lists.
fn seq(array: &str, size: &str, ty: Type) -> String {
    format!("((as seq_ {}) {} {})", sort(ty), array, size)
}

/// `[a, b]`.
fn list(items: Vec<String>, ty: Type) -> Term {
    let mut array = nothing(ty);
    for (i, item) in items.iter().enumerate() {
        array = format!("(store {} {} {})", array, i, item);
    }
    Term {
        smt: seq(&array, &items.len().to_string(), Type::list(ty)),
        ty: Type::list(ty),
        items: Some(items),
    }
}

/// An array whose items don't matter.
fn nothing(item: Type) -> String {
    constant(Type::Int, item, &filler(item))
}

/// An array with the same value everywhere.
fn constant(index: Type, item: Type, value: &str) -> String {
    format!("((as const (Array {} {})) {})", sort(index), sort(item), value)
}

/// Any value of a type.
fn filler(ty: Type) -> String {
    match ty {
        Type::Int => "0".to_string(),
        Type::Float => float(0.0).smt,
        Type::Bool | Type::Nil => "false".to_string(),
        Type::String => "\"\"".to_string(),
        Type::List(inner) => seq(&nothing(*inner), "0", ty),
        Type::Map((key, value)) => map(
            &seq(&nothing(*key), "0", Type::list(*key)),
            &constant(*key, Type::Int, "0"),
            &constant(*key, *value, &filler(*value)),
            ty,
        ),
        Type::Struct(of) => new(of, of.fields().iter().map(|field| filler(field.ty)).collect()).smt,
        Type::Maybe(_) => as_maybe(&Term::nil(), ty).smt,
    }
}

// --- Values that may be missing (D35) ---

/// What a script needs before it can talk about them.
const MAYBES: &str = "(declare-datatypes ((Opt_ 1)) ((par (T) ((none_) (some_ (val_ T))))))\n";

/// A `T`, or `nil`, as this `T?`.
fn as_maybe(value: &Term, ty: Type) -> Term {
    let (smt, items) = match value.ty {
        Type::Nil => (format!("(as none_ {})", sort(ty)), Vec::new()),
        _ => (format!("((as some_ {}) {})", sort(ty), value.smt), vec![value.smt.clone()]),
    };
    Term { smt, ty, items: Some(items) }
}

/// The value in a `T?` that isn't `nil`.
fn as_sure(value: &Term) -> Term {
    match value.items.as_deref() {
        Some([known]) => Term::new(known.as_str(), value.ty.sure()),
        _ => Term::new(format!("(val_ {})", value.smt), value.ty.sure()),
    }
}

fn is_nil(value: &Term) -> String {
    match &value.items {
        Some(known) => known.is_empty().to_string(),
        None => format!("(= {} (as none_ {}))", value.smt, sort(value.ty)),
    }
}

/// The value of an expression as the place where it is reads it.
fn changed_by(expr: &Expr, value: Term) -> Term {
    match expr.change.get() {
        Change::Same => value,
        Change::Maybe(ty) => as_maybe(&value, ty),
        Change::Sure(_) => as_sure(&value),
    }
}

/// `left == right`, of two `T?`.
fn equal_maybes(left: &Term, right: &Term) -> String {
    let known = |term: &Term| term.items.as_ref().map(|items| !items.is_empty());
    let values = || equal(&as_sure(left), &as_sure(right));
    match (known(left), known(right)) {
        (Some(false), _) => is_nil(right),
        (_, Some(false)) => is_nil(left),
        (Some(true), Some(true)) => values(),
        _ if is_plain(left.ty) => format!("(= {} {})", left.smt, right.smt),
        (Some(true), None) => and(&not(&is_nil(right)), &values()),
        (None, Some(true)) => and(&not(&is_nil(left)), &values()),
        (None, None) => {
            format!("(ite {} {} {})", is_nil(left), is_nil(right), and(&not(&is_nil(right)), &values()))
        }
    }
}

// --- Structs ---

/// A struct from the values of its fields, in the order of the declaration.
fn new(of: &'static Struct, fields: Vec<String>) -> Term {
    Term {
        smt: format!("(new_{} {})", of.name, fields.join(" ")),
        ty: Type::Struct(of),
        items: Some(fields),
    }
}

/// The name of the function that gives a field: by position, so no name in the
/// program can look like another thing here.
fn getter(of: &Struct, at: usize) -> String {
    format!("s_{}${}", of.name, at)
}

/// The values of all the fields.
fn fields(value: &Term) -> Vec<Term> {
    let Type::Struct(of) = value.ty else { unreachable!("the checker made sure") };
    let one = |(at, field): (usize, &crate::ast::Param)| match &value.items {
        Some(items) => Term::new(items[at].as_str(), field.ty),
        None => Term::new(format!("({} {})", getter(of, at), value.smt), field.ty),
    };
    of.fields().iter().enumerate().map(one).collect()
}

fn field(value: &Term, name: &FieldName) -> Term {
    fields(value).swap_remove(place_of(value.ty, name))
}

fn place_of(ty: Type, field: &FieldName) -> usize {
    match ty {
        Type::Struct(of) => of.field(&field.name).expect("the checker made sure").0,
        _ => unreachable!("the checker made sure"),
    }
}

/// Say what each struct that a question mentions is, the ones inside others
/// first.
fn declare_structs(structs: &[&'static Struct], mentions: impl Fn(&str) -> bool) -> String {
    fn declare(ty: Type, done: &mut Vec<&'static Struct>, found: &mut String) {
        match ty {
            Type::List(item) | Type::Maybe(item) => declare(*item, done, found),
            Type::Map((_, value)) => declare(*value, done, found),
            Type::Struct(of) if !done.contains(&of) => {
                done.push(of);
                of.fields().iter().for_each(|field| declare(field.ty, done, found));
                let parts = of.fields().iter().enumerate();
                let parts: Vec<String> = parts
                    .map(|(at, field)| format!("({} {})", getter(of, at), sort(field.ty)))
                    .collect();
                found.push_str(&format!(
                    "(declare-datatypes (({} 0)) (((new_{} {}))))\n",
                    sort(ty),
                    of.name,
                    parts.join(" ")
                ));
            }
            _ => {}
        }
    }
    let mut found = String::new();
    let mut done = Vec::new();
    for of in structs {
        let ty = Type::Struct(of);
        if mentions(&sort(ty)) || mentions(&format!("new_{}", of.name)) {
            declare(ty, &mut done, &mut found);
        }
    }
    found
}

// --- Maps ---

fn map(order: &str, place: &str, vals: &str, ty: Type) -> String {
    format!("((as map_ {}) {} {} {})", sort(ty), order, place, vals)
}

/// The keys of a map, as a list.
fn order(map: &str) -> String {
    format!("(order {})", map)
}

fn value_of(map: &str, key: &str) -> String {
    format!("(select (vals {}) {})", map, key)
}

/// Whether a map has a key: its place is in the list of keys, and that key is
/// the one there.
fn has(map: &str, key: &str) -> String {
    let p = bound(&[map, key]);
    let keys = order(map);
    let there = format!("(= {} {})", item(&keys, &p), key);
    format!(
        "(let (({} (select (place {}) {}))) {})",
        p,
        map,
        key,
        and(&within("0", &p, &size(&keys)), &there)
    )
}

/// `map[key] = value`. The names for its parts keep the formula short: each
/// one appears many times.
fn put(old: &str, ty: Type, key: &str, value: &str) -> String {
    let Type::Map((key_ty, _)) = ty else {
        unreachable!("the checker made sure")
    };
    let m = bound(&[old, key, value]);
    let k = bound(&[&m]);
    let keys = order(&m);
    let count = size(&keys);
    let vals = format!("(store (vals {}) {} {})", m, k, value);
    let place = format!("(place {})", m);
    let longer = seq(
        &format!("(store (items {}) {} {})", keys, count, k),
        &format!("(+ {} 1)", count),
        Type::list(*key_ty),
    );
    let known = map(&keys, &place, &vals, ty);
    let new = map(&longer, &format!("(store {} {} {})", place, k, count), &vals, ty);
    format!("(let (({m} {old}) ({k} {key})) (ite {} {known} {new}))", has(&m, &k))
}

/// The same keys with the same values, in any order.
fn same_pairs(a: &str, b: &str, value: Type) -> String {
    let q = bound(&[a, b]);
    let k = bound(&[&q]);
    let covers = |a: &str, b: &str| {
        let keys = order(a);
        let values = equal(
            &Term::new(value_of(a, &k), value),
            &Term::new(value_of(b, &k), value),
        );
        format!(
            "(forall (({q} Int)) (=> {} (let (({k} {})) {})))",
            within("0", &q, &size(&keys)),
            item(&keys, &q),
            and(&has(b, &k), &values)
        )
    };
    let sizes = format!("(= {} {})", size(&order(a)), size(&order(b)));
    and(&sizes, &and(&covers(a, b), &covers(b, a)))
}

/// `left + right`, of lists.
fn concat(left: &Term, right: &Term) -> Term {
    let (l, r) = (&left.smt, &right.smt);
    let smt = match (&left.items, &right.items, left.ty) {
        (Some(items), _, _) if items.is_empty() => return right.clone(),
        (_, Some(items), _) if items.is_empty() => return left.clone(),
        (Some(a), Some(b), Type::List(item)) => {
            return list(a.iter().chain(b).cloned().collect(), *item);
        }
        (None, Some(added), _) => {
            let mut array = format!("(items {})", l);
            for (i, item) in added.iter().enumerate() {
                array = format!("(store {} (+ (size {}) {}) {})", array, l, i, item);
            }
            seq(&array, &format!("(+ (size {}) {})", l, added.len()), left.ty)
        }
        _ => {
            let q = bound(&[l, r]);
            let first = item(l, &q);
            let second = item(r, &format!("(- {} (size {}))", q, l));
            let array = format!("(lambda (({q} Int)) (ite (< {q} (size {l})) {first} {second}))");
            seq(&array, &format!("(+ (size {}) (size {}))", l, r), left.ty)
        }
    };
    Term::new(smt, left.ty)
}

/// `left == right`, of any type.
fn equal(left: &Term, right: &Term) -> String {
    let (l, r) = (&left.smt, &right.smt);
    let inner = match left.ty {
        Type::Float => return format!("(fp.eq {} {})", l, r),
        Type::List(inner) => *inner,
        Type::Map((_, value)) => return same_pairs(l, r, *value),
        Type::Maybe(_) => return equal_maybes(left, right),
        Type::Struct(_) if !is_plain(left.ty) => {
            let pairs = fields(left).into_iter().zip(fields(right));
            return pairs.fold("true".to_string(), |all, (a, b)| and(&all, &equal(&a, &b)));
        }
        _ => return format!("(= {} {})", l, r),
    };
    let same = |index: &str| {
        equal(
            &Term::new(item(l, index), inner),
            &Term::new(item(r, index), inner),
        )
    };
    let sizes = format!("(= (size {}) (size {}))", l, r);
    match left.items.as_ref().or(right.items.as_ref()) {
        Some(items) => (0..items.len()).fold(sizes, |all, i| and(&all, &same(&i.to_string()))),
        None => {
            let q = bound(&[l, r]);
            let range = within("0", &q, &size(l));
            and(&sizes, &format!("(forall (({} Int)) (=> {} {}))", q, range, same(&q)))
        }
    }
}

/// Whether two values of this type are equal exactly when the solver says that
/// they are the same one.
fn is_plain(ty: Type) -> bool {
    match ty {
        Type::Struct(of) => of.fields().iter().all(|field| is_plain(field.ty)),
        Type::Maybe(ty) => is_plain(*ty),
        Type::Float | Type::List(_) | Type::Map(_) => false,
        _ => true,
    }
}

/// One step from a value to something inside it.
enum Place {
    /// Of a list or a map.
    Item(Term),
    /// Of a struct: its position.
    Field(usize),
}

/// What is there, and what must be true for it to be.
fn follow(from: &Term, place: &Place) -> (String, Term) {
    if let Type::Maybe(_) = from.ty {
        return follow(&as_sure(from), place);
    }
    match place {
        Place::Item(index) => at(from, index),
        Place::Field(at) => ("true".to_string(), fields(from).swap_remove(*at)),
    }
}

/// `whole.path = value`: the same list, map or struct with that one change. If something on
/// the way is `nil`, it still is: a loop may only change it when it isn't.
fn changed(whole: &Term, path: &[Place], value: &Term) -> Term {
    let Some((place, rest)) = path.split_first() else {
        return value.clone();
    };
    let smt = &whole.smt;
    if let Type::Maybe(_) = whole.ty {
        let new = as_maybe(&changed(&as_sure(whole), path, value), whole.ty);
        return match whole.items.as_deref() {
            Some([]) => whole.clone(),
            Some(_) => new,
            None => Term::new(format!("(ite {} {} {})", is_nil(whole), smt, new.smt), whole.ty),
        };
    }
    match (whole.ty, place) {
        (Type::List(inner), Place::Item(index)) => {
            let new = changed(&Term::new(item(smt, &index.smt), *inner), rest, value).smt;
            let array = format!("(store (items {}) {} {})", smt, index.smt, new);
            Term::new(seq(&array, &size(smt), whole.ty), whole.ty)
        }
        (Type::Map((_, inner)), Place::Item(key)) => {
            let new = changed(&Term::new(value_of(smt, &key.smt), *inner), rest, value).smt;
            Term::new(put(smt, whole.ty, &key.smt, &new), whole.ty)
        }
        (Type::Struct(of), Place::Field(at)) => {
            let mut fields = fields(whole);
            fields[*at] = changed(&fields[*at], rest, value);
            new(of, fields.into_iter().map(|field| field.smt).collect())
        }
        _ => unreachable!("the checker made sure"),
    }
}

/// What is true of every value of a type: Ints and sizes have limits.
fn limits(value: &str, ty: Type) -> Option<String> {
    match ty {
        Type::Int => Some(in_range(value)),
        // It isn't before the empty one, when the order matters (D30).
        Type::String => Some(format!("(text_ {})", value)),
        Type::Maybe(_) => {
            let value = Term::new(value, ty);
            let sure = as_sure(&value);
            limits(&sure.smt, sure.ty).map(|limits| format!("(or {} {})", is_nil(&value), limits))
        }
        Type::Struct(_) => fields(&Term::new(value, ty))
            .iter()
            .filter_map(|field| limits(&field.smt, field.ty))
            .reduce(|all, one| and(&all, &one)),
        Type::List(inner) => {
            let sizes = size_in_range(value);
            let q = bound(&[value]);
            let one = item(value, &q);
            Some(match limits(&one, *inner) {
                Some(items) => and(
                    &sizes,
                    &format!("(forall (({} Int)) (! {} :pattern ({})))", q, items, one),
                ),
                None => sizes,
            })
        }
        Type::Map((key, inner)) => {
            let keys = order(value);
            let q = bound(&[value]);
            let one = item(&keys, &q);
            // Each key is where its place says, so it is there only once.
            let mut each = format!("(= (select (place {}) {}) {})", value, one, q);
            // By position and not by key: with String keys, the solver can't
            // build a counterexample to something about every String.
            for limits in [limits(&one, *key), limits(&value_of(value, &one), *inner)] {
                each = and(&each, limits.as_deref().unwrap_or("true"));
            }
            Some(and(
                &size_in_range(&keys),
                &format!(
                    "(forall (({} Int)) (! (=> {} {}) :pattern ({})))",
                    q,
                    within("0", &q, &size(&keys)),
                    each,
                    one
                ),
            ))
        }
        _ => None,
    }
}

/// The memory of a list never goes past `i64::MAX` bytes, and an item takes 8.
/// So `len(xs) + 1` can't overflow.
const LONGEST: i64 = i64::MAX / 8;

fn size_in_range(list: &str) -> String {
    format!("(<= 0 (size {}) {})", list, LONGEST)
}

/// How many items of a list a counterexample shows.
const SHOWN: usize = 6;

/// How many they have when the solver gave up on any size.
const FEW: usize = 2;

/// A list or a map rebuilt from its first items, one by one. Saying that a
/// value is equal to it leaves nothing for a `forall` to range over.
fn written(smt: &str, ty: Type, most: usize) -> String {
    let inside = |smt: &str, ty: Type| match ty.is_collection() {
        true => written(smt, ty, most),
        false => smt.to_string(),
    };
    match ty {
        Type::List(inner) => {
            let items = (0..most).fold(nothing(*inner), |all, i| {
                let one = item(smt, &i.to_string());
                format!("(store {} {} {})", all, i, inside(&one, *inner))
            });
            seq(&items, &size(smt), ty)
        }
        Type::Map((key, value)) => {
            let keys = order(smt);
            let mut place = constant(*key, Type::Int, "0");
            let mut vals = constant(*key, *value, &filler(*value));
            // Backwards, so the keys past the end don't hide the real ones.
            for i in (0..most).rev() {
                let one = item(&keys, &i.to_string());
                place = format!("(store {} {} {})", place, one, i);
                let value = inside(&value_of(smt, &one), *value);
                vals = format!("(store {} {} {})", vals, one, value);
            }
            map(&written(&keys, Type::list(*key), most), &place, &vals, ty)
        }
        Type::Struct(of) => {
            let fields = fields(&Term::new(smt, ty));
            new(of, fields.iter().map(|field| inside(&field.smt, field.ty)).collect()).smt
        }
        Type::Maybe(_) => {
            let value = Term::new(smt, ty);
            let sure = as_sure(&value);
            let known = as_maybe(&Term::new(inside(&sure.smt, sure.ty), sure.ty), ty);
            format!("(ite {} {} {})", is_nil(&value), filler(ty), known.smt)
        }
        _ => smt.to_string(),
    }
}

/// The terms to ask for, with their types, to show a value: of a list, its size and its first
/// items, fewer the deeper they are.
fn parts(smt: &str, ty: Type, most: usize) -> Vec<(String, Type)> {
    let inner = match ty {
        Type::List(inner) => inner,
        Type::Map((key, value)) => {
            let keys = order(smt);
            let mut found = vec![(size(&keys), Type::Int)];
            for i in 0..most {
                let one = item(&keys, &i.to_string());
                found.extend(parts(&one, *key, 0));
                found.extend(parts(&value_of(smt, &one), *value, most.div_ceil(2)));
            }
            return found;
        }
        Type::Struct(_) => {
            let fields = fields(&Term::new(smt, ty));
            return fields.iter().flat_map(|field| parts(&field.smt, field.ty, most)).collect();
        }
        Type::Maybe(_) => {
            let value = Term::new(smt, ty);
            let sure = as_sure(&value);
            let mut found = vec![(is_nil(&value), Type::Bool)];
            found.extend(parts(&sure.smt, sure.ty, most));
            return found;
        }
        _ => return vec![(smt.to_string(), ty)],
    };
    let mut found = vec![(size(smt), Type::Int)];
    for i in 0..most {
        found.extend(parts(&item(smt, &i.to_string()), *inner, most.div_ceil(2)));
    }
    found
}

fn has_maps(ty: Type) -> bool {
    match ty {
        Type::List(inner) | Type::Maybe(inner) => has_maps(*inner),
        Type::Struct(of) => of.fields().iter().any(|field| has_maps(field.ty)),
        ty => matches!(ty, Type::Map(_)),
    }
}

/// What makes a value small enough to read at a glance. Its Ints are near zero
/// only if asked: what overflows never is.
fn small(smt: &str, ty: Type, most: usize, near: bool) -> Vec<String> {
    let inside = most.div_ceil(2).max(FEW.min(most));
    match ty {
        Type::Int if near => vec![format!("(<= (- 100) {} 100)", smt)],
        Type::Int => vec![in_range(smt)],
        Type::List(inner) => {
            let mut found = vec![format!("(<= 0 (size {}) {})", smt, most)];
            for i in 0..most {
                found.extend(small(&item(smt, &i.to_string()), *inner, inside, near));
            }
            found
        }
        Type::Map((key, value)) => {
            let keys = order(smt);
            let mut found = vec![format!("(<= {} {})", size(&keys), most)];
            for i in 0..most {
                let one = item(&keys, &i.to_string());
                found.extend(small(&one, *key, 0, near));
                found.extend(small(&value_of(smt, &one), *value, inside, near));
            }
            found
        }
        Type::Struct(_) => {
            let fields = fields(&Term::new(smt, ty));
            fields.iter().flat_map(|field| small(&field.smt, field.ty, most, near)).collect()
        }
        Type::Maybe(_) => {
            let value = Term::new(smt, ty);
            let sure = as_sure(&value);
            let limits = small(&sure.smt, sure.ty, most, near);
            limits.iter().map(|limit| format!("(or {} {})", is_nil(&value), limit)).collect()
        }
        _ => Vec::new(),
    }
}

/// A value as Aura writes it, from the values of its `parts`.
fn shown(ty: Type, most: usize, values: &mut impl Iterator<Item = String>) -> String {
    if let Type::Struct(of) = ty {
        let fields: Vec<String> = of
            .fields()
            .iter()
            .map(|field| format!("{}: {}", field.name, shown(field.ty, most, values)))
            .collect();
        return format!("{}({})", of.name, fields.join(", "));
    }
    if let Type::Maybe(ty) = ty {
        let nil = values.next().is_some_and(|value| value == "true");
        // Its value takes its place among the others even if there is none.
        let value = shown(*ty, most, values);
        return if nil { "nil".to_string() } else { value };
    }
    let mut next = || values.next().unwrap_or_else(|| "?".to_string());
    if !ty.is_collection() {
        return next();
    }
    let Ok(size) = next().parse::<usize>() else {
        return "?".to_string();
    };
    let inside = most.div_ceil(2);
    let mut items: Vec<String> = (0..most)
        .map(|_| match ty {
            Type::Map((key, value)) => {
                let key = shown(*key, 0, values);
                format!("{}: {}", key, shown(*value, inside, values))
            }
            Type::List(inner) => shown(*inner, inside, values),
            _ => unreachable!("returned above"),
        })
        .collect();
    items.truncate(size);
    if size > most {
        items.push(format!("... {} more", size - most));
    }
    if let (Type::Map(_), 0) = (ty, size) {
        return "[:]".to_string();
    }
    format!("[{}]", items.join(", "))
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

/// The functions about text, of which the solver only knows what `about_text`
/// and `text_facts` say. `str` isn't here: there is one for each type.
const TEXTS: [(&str, &str); 8] = [
    ("is_int_", "(String) Bool"),
    ("int_of_", "(String) Int"),
    ("is_float_", "(String) Bool"),
    ("float_of_", "(String) (_ FloatingPoint 11 53)"),
    ("truncate_", "((_ FloatingPoint 11 53)) Int"),
    ("split_", "(String String) (Seq_ String)"),
    ("join_", "((Seq_ String) String) String"),
    ("input_", "() (Seq_ String)"),
];

/// Declare the functions about text that a question mentions.
fn declare_texts(script: &str, goal: &str) -> String {
    let mut found = String::new();
    for (name, ty) in TEXTS {
        let mention = match name {
            "input_" => name.to_string(),
            _ => format!("({} ", name),
        };
        if script.contains(&mention) || goal.contains(&mention) {
            found.push_str(&format!("(declare-fun {} {})\n", name, ty));
        }
    }
    let mut sorts: Vec<&str> = Vec::new();
    for text in [script, goal] {
        for rest in text.split("(|str ").skip(1) {
            let sort = rest.split('|').next().unwrap_or("");
            if !sorts.contains(&sort) {
                sorts.push(sort);
            }
        }
    }
    for sort in sorts {
        found.push_str(&format!("(declare-fun |str {}| ({}) String)\n", sort, sort));
    }
    let mut maps: Vec<&str> = Vec::new();
    for text in [script, goal] {
        for rest in text.split("(|remove ").skip(1) {
            let sort = rest.split('|').next().unwrap_or("");
            if !maps.contains(&sort) {
                maps.push(sort);
            }
        }
    }
    for sort in maps {
        // `(Map_ K V)`, and `K` is one word.
        let key = sort.split(' ').nth(1).unwrap_or("");
        found.push_str(&format!("(declare-fun |remove {}| ({} {}) {})\n", sort, sort, key, sort));
    }
    let mut sorted: Vec<&str> = Vec::new();
    for text in [script, goal] {
        for rest in text.split("(|sort ").skip(1) {
            let name = rest.split('|').next().unwrap_or("");
            if !sorted.contains(&name) {
                sorted.push(name);
            }
        }
    }
    for name in sorted {
        // The type of the list and, with structs, the position of a field.
        let list = &name[..name.rfind(')').map_or(0, |end| end + 1)];
        found.push_str(&format!("(declare-fun |sort {name}| ({list}) {list})\n"));
        for way in ["came", "goes"] {
            found.push_str(&format!("(declare-fun |{way} {name}| ({list} Int) Int)\n"));
        }
    }
    found
}

/// A call to one of the functions about text, `sort` or `remove`: what must be
/// true for it to work, and its result. With values written in the program, the result is known.
fn about_text(name: &str, args: &[Term]) -> (String, Term) {
    let known: Option<Vec<Value>> = args.iter().map(Term::value).collect();
    if let Some(known) = known
        && let Some(result) = builtin::call(name, &known, Span::default())
    {
        return match result {
            Ok(value) => ("true".to_string(), Term::known(&value)),
            Err(_) => {
                let ty = match name {
                    "int" => Type::Int,
                    "float" => Type::Float,
                    _ => args[0].ty,
                };
                ("false".to_string(), Term::new(filler(ty), ty))
            }
        };
    }
    match name {
        "sort" => return sorted(&args[0], None),
        "remove" => return without(&args[0], &args[1]),
        _ => {}
    }
    let (a, ty) = (&args[0].smt, args[0].ty);
    let one = |function: &str, result: Type| Term::new(format!("({} {})", function, a), result);
    match (name, ty) {
        ("str", Type::String) => ("true".to_string(), args[0].clone()),
        ("str", Type::Bool) => {
            let text = format!("(ite {} \"true\" \"false\")", a);
            ("true".to_string(), Term::new(text, Type::String))
        }
        ("str", ty) => {
            let works = if ty == Type::Int { in_range(a) } else { "true".to_string() };
            (works, one(&format!("|str {}|", sort(ty)), Type::String))
        }
        ("int", Type::Float) => {
            // The limits are exact as Floats, and one past the highest Int.
            let limit = i64::MIN as f64;
            let works = format!("(and (fp.leq {} {a}) (fp.lt {a} {}))", float(limit).smt, float(-limit).smt);
            (works, one("truncate_", Type::Int))
        }
        ("int", _) => (one("is_int_", Type::Bool).smt, one("int_of_", Type::Int)),
        ("float", Type::Int) => (in_range(a), Term::new(promote(&args[0]), Type::Float)),
        ("float", _) => (one("is_float_", Type::Bool).smt, one("float_of_", Type::Float)),
        ("is_int", _) => ("true".to_string(), one("is_int_", Type::Bool)),
        ("is_float", _) => ("true".to_string(), one("is_float_", Type::Bool)),
        _ => {
            let result = if name == "join" { Type::String } else { Type::list(Type::String) };
            let value = format!("({}_ {} {})", name, a, args[1].smt);
            ("true".to_string(), Term::new(value, result))
        }
    }
}

/// What is always true of the result of a function about text, of `sort` or
/// of `remove`, once it has worked.
fn text_facts(name: &str, args: &[Term], result: &Term) -> Vec<String> {
    let r = &result.smt;
    match (name, args[0].ty) {
        ("str", Type::Int) => vec![
            format!("(is_int_ {})", r),
            format!("(= (int_of_ {}) {})", r, args[0].smt),
        ],
        ("int", Type::String) => {
            vec![format!("(=> (is_int_ {}) {})", args[0].smt, in_range(r))]
        }
        ("split", _) => {
            let (text, separator) = (&args[0].smt, &args[1].smt);
            let characters = format!("(= {} \"\")", separator);
            let q = bound(&[r]);
            let part = item(r, &q);
            vec![
                size_in_range(r),
                format!("(or {} (<= 1 (size {})))", characters, r),
                // As `join_`, but it doesn't mean that the program joins anything.
                format!("(= (rejoin_ {} {}) {})", r, separator, text),
                // The characters of a string: none only if it is empty.
                format!("(=> {} (= (= {} \"\") (= (size {}) 0)))", characters, text, r),
                format!(
                    "(=> {} (forall (({q} Int)) (! (=> {} (not (= {part} \"\"))) :pattern ({part}))))",
                    characters,
                    within("0", &q, &size(r))
                ),
            ]
        }
        ("sort", _) => sorted_facts(&args[0], None, result),
        ("remove", _) => removed_facts(&args[0], &args[1], result),
        _ => Vec::new(),
    }
}

/// What is always true of the calls to functions about text in a clause, and of its
/// remainders. Not of those about what a `forall` or an `exists` goes through,
/// which are many.
fn clause_facts(expr: &Expr, names: &dyn Fn(&str) -> Term, facts: &mut Vec<String>) {
    match &expr.kind {
        ExprKind::Grouping(inner) | ExprKind::Unary { right: inner, .. } => {
            clause_facts(inner, names, facts);
        }
        ExprKind::Binary { left, op: op @ BinaryOp::Mod, right } => {
            clause_facts(left, names, facts);
            clause_facts(right, names, facts);
            let (left, right) = (formula(left, names).1, formula(right, names).1);
            if !about_many(&[&left.smt, &right.smt]) {
                facts.extend(division_fact(&left, *op, &right));
            }
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Logical { left, right, .. }
        | ExprKind::Index { list: left, index: right } => {
            clause_facts(left, names, facts);
            clause_facts(right, names, facts);
        }
        ExprKind::Slice { list, start, end } => {
            [list, start, end].into_iter().for_each(|part| clause_facts(part, names, facts));
        }
        ExprKind::List { items, .. } => {
            items.iter().for_each(|item| clause_facts(item, names, facts));
        }
        ExprKind::Field { value, .. } => clause_facts(value, names, facts),
        ExprKind::New { fields, .. } => {
            fields.iter().for_each(|(_, value)| clause_facts(value, names, facts));
        }
        ExprKind::SortBy { list, field } => {
            clause_facts(list, names, facts);
            let (_, list) = formula(list, names);
            if !about_many(&[&list.smt]) {
                let (works, result) = sorted(&list, Some(field));
                let known = sorted_facts(&list, Some(field), &result);
                facts.extend(known.into_iter().map(|fact| match works.as_str() {
                    "true" => fact,
                    _ => format!("(=> {} {})", works, fact),
                }));
            }
        }
        ExprKind::Map { pairs, .. } => {
            for (key, value) in pairs {
                clause_facts(key, names, facts);
                clause_facts(value, names, facts);
            }
        }
        ExprKind::Call { name, args } => {
            args.iter().for_each(|arg| clause_facts(arg, names, facts));
            let terms: Vec<Term> = args.iter().map(|arg| formula(arg, names).1).collect();
            let smt: Vec<&String> = terms.iter().map(|term| &term.smt).collect();
            if name != "len" && name != "keys" && !about_many(&smt) {
                let (works, result) = about_text(name, &terms);
                if result.value().is_none() {
                    facts.extend(text_facts(name, &terms, &result).into_iter().map(|fact| {
                        match works.as_str() {
                            "true" => fact,
                            _ => format!("(=> {} {})", works, fact),
                        }
                    }));
                }
            }
        }
        ExprKind::Holds { predicate, args } => {
            args.iter().for_each(|arg| clause_facts(arg, names, facts));
            let (_, given) = given(predicate, args, names);
            clause_facts(predicate.clause(), &|name| find(&given, name), facts);
        }
        ExprKind::Quantifier { header, body, .. } => {
            clause_facts(&header.over, names, facts);
            if let Some(end) = &header.end {
                clause_facts(end, names, facts);
            }
            let over = formula(&header.over, names).1;
            let index = position(expr);
            clause_facts(body, &|name| inside(header, &over, &index, name).unwrap_or_else(|| names(name)), facts);
        }
        ExprKind::Sum { value, header, condition } => {
            clause_facts(&header.over, names, facts);
            if let Some(end) = &header.end {
                clause_facts(end, names, facts);
            }
            let over = formula(&header.over, names).1;
            let index = position(expr);
            let own = |name: &str| inside(header, &over, &index, name).unwrap_or_else(|| names(name));
            for part in condition.as_deref().into_iter().chain([&**value]) {
                clause_facts(part, &own, facts);
            }
            // With so few items there is nothing to find out.
            let ends = match &header.end {
                Some(end) => over.number().zip(formula(end, names).1.number()),
                None => Some(0).zip(len(&over).number()),
            };
            if let Some((start, end)) = ends.filter(|(start, end)| end - start <= sums::WRITTEN as i128) {
                let items = (start..end).map(|i| {
                    let index = Term::new(i.to_string(), Type::Int);
                    let own = |name: &str| inside(header, &over, &index, name).unwrap_or_else(|| names(name));
                    let value = formula(value, &own).1.smt;
                    match condition {
                        Some(condition) => format!(" (ite {} {} 0)", formula(condition, &own).1.smt, value),
                        None => format!(" {}", value),
                    }
                });
                let sum = formula(expr, names).1.smt;
                if !about_many(&[&sum]) {
                    facts.push(format!("(= {} (+ 0{}))", sum, items.collect::<String>()));
                }
            }
        }
        _ => {}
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
            // `mod` is never negative, whatever the divisor. Flipping both signs
            // leaves the remainder of `//` with its sign flipped too.
            Mod => match right.number() {
                Some(n) if n > 0 => (always(), int(format!("(mod {} {})", l, r))),
                _ => (
                    not(&format!("(= {} 0)", r)),
                    int(format!("(ite (> {r} 0) (mod {l} {r}) (- (mod (- {l}) (- {r}))))")),
                ),
            },
            Equal => (always(), bool("=")),
            NotEqual => (always(), Term::new(not(&bool("=").smt), Type::Bool)),
            Less => (always(), bool("<")),
            LessEqual => (always(), bool("<=")),
            Greater => (always(), bool(">")),
            GreaterEqual => (always(), bool(">=")),
            In => unreachable!("the right side is a map"),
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
                and(&not_nan(left, &l), &not_nan(right, &r)),
                Term::new(format!("({} {} {})", symbol, l, r), Type::Bool),
            )
        };
        // Only a zero becomes one.
        let nonzero = match (right.ty, right.number()) {
            (Type::Int, None) => not(&format!("(= {} 0)", right.smt)),
            _ => not(&format!("(fp.isZero {})", r)),
        };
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
            Mod | In => unreachable!("not with Floats"),
        };
    }

    // What is left is joining, and comparing two values of one type.
    match op {
        In => (always(), Term::new(has(r, l), Type::Bool)),
        Add if matches!(left.ty, Type::List(_)) => (always(), concat(left, right)),
        NotEqual => (always(), Term::new(not(&equal(left, right)), Type::Bool)),
        Add => (always(), Term::new(format!("(str.++ {} {})", l, r), Type::String)),
        Less => (always(), Term::new(format!("(str.< {} {})", l, r), Type::Bool)),
        LessEqual => (always(), Term::new(format!("(str.<= {} {})", l, r), Type::Bool)),
        Greater => (always(), Term::new(format!("(str.< {} {})", r, l), Type::Bool)),
        GreaterEqual => (always(), Term::new(format!("(str.<= {} {})", r, l), Type::Bool)),
        _ => (always(), Term::new(equal(left, right), Type::Bool)),
    }
}

/// What ties `%` to `//` (D30). The solver knows it, but with a divisor that
/// isn't a number it gets lost on the way.
fn division_fact(left: &Term, op: BinaryOp, right: &Term) -> Option<String> {
    if !matches!(op, BinaryOp::Mod) || right.number().is_some() {
        return None;
    }
    let (_, quotient) = binary(left, BinaryOp::FloorDiv, right);
    let (_, rest) = binary(left, op, right);
    let (l, r) = (&left.smt, &right.smt);
    Some(format!("(or (= {r} 0) (= {l} (+ (* {} {r}) {})))", quotient.smt, rest.smt))
}

/// `float` is the term as a Float: an Int never gives a NaN.
fn not_nan(term: &Term, float: &str) -> String {
    match (term.ty, term.value()) {
        (Type::Int, _) => "true".to_string(),
        (_, Some(Value::Float(x))) if !x.is_nan() => "true".to_string(),
        _ => not(&format!("(fp.isNaN {})", float)),
    }
}

/// What is true of an Int turned into a Float, which the solver doesn't know.
fn conversion(term: &Term) -> String {
    let limit = i64::MIN as f64;
    match (term.ty, term.number()) {
        (Type::Int, None) => {
            let float_term = promote(term);
            format!("(and (fp.leq {} {float_term}) (fp.leq {float_term} {}))", float(limit).smt, float(-limit).smt)
        }
        _ => "true".to_string(),
    }
}

/// Exactly when an operation with two Floats gives a NaN. The solver could work it
/// out, but it gets there bit by bit.
fn gives_nan(left: &Term, op: BinaryOp, right: &Term) -> Option<String> {
    let (l, r) = (promote(left), promote(right));
    let both = |a: &str, b: &str| format!("(and (fp.{} {}) (fp.{} {}))", a, l, b, r);
    let infinite = both("isInfinite", "isInfinite");
    let same_sign = format!("(= (fp.isNegative {}) (fp.isNegative {}))", l, r);
    let special = match op {
        BinaryOp::Add => and(&infinite, &not(&same_sign)),
        BinaryOp::Sub => and(&infinite, &same_sign),
        BinaryOp::Mul => format!("(or {} {})", both("isInfinite", "isZero"), both("isZero", "isInfinite")),
        BinaryOp::Div | BinaryOp::FloorDiv => infinite,
        _ => return None,
    };
    Some(format!("(or (fp.isNaN {}) (fp.isNaN {}) {})", l, r, special))
}

fn negate(right: &Term) -> Term {
    match (right.ty, right.number()) {
        (Type::Float, _) => Term::new(format!("(fp.neg {})", right.smt), Type::Float),
        (_, Some(n)) if n < 0 => Term::new((-n).to_string(), Type::Int),
        _ => Term::new(format!("(- {})", right.smt), Type::Int),
    }
}

/// `list[index]` or `map[key]`, and what must be true for it to work.
fn at(list: &Term, index: &Term) -> (String, Term) {
    let ty = match list.ty {
        Type::List(ty) => ty,
        Type::Map((_, value)) => {
            return (
                has(&list.smt, &index.smt),
                Term::new(value_of(&list.smt, &index.smt), *value),
            );
        }
        _ => unreachable!("the checker made sure"),
    };
    let known = list.items.as_ref().zip(index.number());
    let value = known.and_then(|(items, i)| items.get(usize::try_from(i).ok()?));
    match value {
        Some(value) => ("true".to_string(), Term::new(value.as_str(), *ty)),
        None => (
            within("0", &index.smt, &size(&list.smt)),
            Term::new(item(&list.smt, &index.smt), *ty),
        ),
    }
}

/// `list[start..end]`, and what must be true for it to work.
fn slice(list: &Term, start: &Term, end: &Term) -> (String, Term) {
    if let (Some(items), Some(from), Some(to)) = (&list.items, start.number(), end.number())
        && let Some(range) = builtin::slice(from, to, items.len())
        && let Type::List(item) = list.ty
    {
        return ("true".to_string(), self::list(items[range].to_vec(), *item));
    }
    let (l, a, b) = (&list.smt, &start.smt, &end.smt);
    let works = format!("(<= 0 {} {} {})", a, b, size(l));
    let q = bound(&[l, a]);
    let array = format!("(lambda (({q} Int)) {})", item(l, &format!("(+ {} {})", q, a)));
    (works, Term::new(seq(&array, &format!("(- {} {})", b, a), list.ty), list.ty))
}

/// `remove(from, what)`, of a list or a map, and what must be true for it to work.
fn without(from: &Term, what: &Term) -> (String, Term) {
    let (f, w) = (&from.smt, &what.smt);
    let Type::List(ty) = from.ty else {
        // See `removed_facts`. In a `forall` that chooses the key it can't have
        // facts, so there it is written out.
        let value = match about_many(&[f, w]) {
            true => map_without(f, w, from.ty),
            false => format!("(|remove {}| {} {})", sort(from.ty), f, w),
        };
        return (has(f, w), Term::new(value, from.ty));
    };
    let place = what.number().and_then(|i| usize::try_from(i).ok());
    if let (Some(items), Some(place)) = (&from.items, place)
        && place < items.len()
    {
        let mut items = items.clone();
        items.remove(place);
        return ("true".to_string(), list(items, *ty));
    }
    (within("0", w, &size(f)), Term::new(list_without(f, w, from.ty), from.ty))
}

/// A list without the item at `gone`.
fn list_without(list: &str, gone: &str, ty: Type) -> String {
    let q = bound(&[list, gone]);
    let next = item(list, &format!("(+ {} 1)", q));
    let array = format!("(lambda (({q} Int)) (ite (< {q} {gone}) {} {next}))", item(list, &q));
    seq(&array, &format!("(- {} 1)", size(list)), ty)
}

fn map_without(old: &str, key: &str, ty: Type) -> String {
    let Type::Map((key_ty, _)) = ty else { unreachable!("a list has another one") };
    let m = bound(&[old, key]);
    let k = bound(&[&m]);
    let p = bound(&[&k]);
    let q = bound(&[&p]);
    let places = format!("(lambda (({q} {})) {})", sort(*key_ty), place_without(&m, &k, &p, &q));
    let left = list_without(&order(&m), &p, Type::list(*key_ty));
    let new = map(&left, &places, &format!("(vals {})", m), ty);
    format!("(let (({m} {old}) ({k} {key})) (let (({p} (select (place {m}) {k}))) {new}))")
}

/// Where `other` is once `key`, which was at `gone`, isn't in the map: the ones
/// after it move one back. A place outside says that it isn't there.
fn place_without(map: &str, key: &str, gone: &str, other: &str) -> String {
    let place = format!("(select (place {}) {})", map, other);
    format!("(ite (= {other} {key}) (- 1) (ite (> {place} {gone}) (- {place} 1) {place}))")
}

/// The same as `map_without`, as facts about a map with its own name. The
/// solver gets lost with functions inside functions when several keys go.
fn removed_facts(old: &Term, key: &Term, new: &Term) -> Vec<String> {
    if !matches!(old.ty, Type::Map(_)) {
        return Vec::new();
    }
    let (m, k, r) = (&old.smt, &key.smt, &new.smt);
    let q = bound(&[m, k, r]);
    let gone = format!("(select (place {}) {})", m, k);
    let count = size(&order(r));
    let one = item(&order(r), &q);
    let place = |map: &str, key: &str| format!("(select (place {}) {})", map, key);
    let before = item(&order(m), &q);
    let left = format!("(ite (< {q} {gone}) {q} (- {q} 1))");
    vec![
        format!("(= (vals {}) (vals {}))", r, m),
        format!("(= {} (- {} 1))", count, size(&order(m))),
        format!(
            "(forall (({q} Int)) (! (=> {} (and (= {one} {}) (= {} {q}))) :pattern ({one})))",
            within("0", &q, &count),
            item(&order(m), &format!("(ite (< {q} {gone}) {q} (+ {q} 1))")),
            place(r, &one),
        ),
        format!("(= {} (- 1))", place(r, k)),
        // The keys that stay, seen from where they were. It goes by position, and
        // not by key, for the same reason as in `limits`.
        format!(
            "(forall (({q} Int)) (! (=> (and {} (not (= {q} {gone}))) (and (= {} {left}) (= {} {before}))) :pattern ({before})))",
            within("0", &q, &size(&order(m))),
            place(r, &before),
            item(&order(r), &left),
        ),
    ]
}

/// Whether a formula is about what a `forall` or an `exists` goes through: see
/// how `formula` calls it.
fn about_many(parts: &[&String]) -> bool {
    let words = parts.iter().flat_map(|part| part.split(|c: char| !c.is_ascii_alphanumeric() && c != '_'));
    words.into_iter().any(|word| word.starts_with("i_"))
}

/// The name of a list in `sort`: its type, and the field that gives the order.
fn sorting(list: &Term, by: Option<&FieldName>) -> String {
    match (list.ty, by) {
        (Type::List(item), Some(field)) => format!("{} {}", sort(list.ty), place_of(*item, field)),
        _ => sort(list.ty),
    }
}

/// What `sort` compares of the item at a position.
fn compared(list: &str, ty: Type, by: Option<&FieldName>, index: &str) -> Term {
    let one = Term::new(item(list, index), ty);
    by.map_or(one.clone(), |name| field(&one, name))
}

/// The result of `sort`, and what must be true for it to work.
fn sorted(list: &Term, by: Option<&FieldName>) -> (String, Term) {
    let Type::List(ty) = list.ty else { unreachable!("the checker made sure") };
    let q = bound(&[&list.smt]);
    let one = compared(&list.smt, *ty, by, &q);
    let works = match one.ty {
        // A NaN has no place in the order.
        Type::Float => {
            let fine = not(&format!("(fp.isNaN {})", one.smt));
            format!("(forall (({q} Int)) (=> {} {fine}))", within("0", &q, &size(&list.smt)))
        }
        _ => "true".to_string(),
    };
    (works, Term::new(format!("(|sort {}| {})", sorting(list, by), list.smt), list.ty))
}

/// The result of `sort` is in order, and it is the same items: each one comes
/// from one position of the list, and each position goes to one of the result.
/// By a field, those with the same value also keep the order they had.
fn sorted_facts(list: &Term, by: Option<&FieldName>, result: &Term) -> Vec<String> {
    let Type::List(ty) = list.ty else { return Vec::new() };
    let (l, r) = (&list.smt, &result.smt);
    let i = bound(&[l, r]);
    let j = bound(&[&i]);
    let count = size(r);
    let (first, second) = (compared(r, *ty, by, &i), compared(r, *ty, by, &j));
    let (_, ordered) = binary(&first, BinaryOp::LessEqual, &second);
    let place = |way: &str, i: &str| format!("(|{} {}| {} {})", way, sorting(list, by), l, i);
    let kept = match by {
        Some(_) => {
            let earlier = format!("(< {} {})", place("came", &i), place("came", &j));
            format!("(=> {} {})", equal(&first, &second), earlier)
        }
        None => "true".to_string(),
    };
    let pair = |from: &str, to: &str, way: &str, back: &str| {
        let there = place(way, &i);
        let again = place(back, &there);
        format!(
            "(forall (({i} Int)) (! (=> {} (and {} (= {} {}) (= {again} {i}))) :pattern ({})))",
            within("0", &i, &count),
            within("0", &there, &count),
            item(from, &i),
            item(to, &there),
            item(from, &i),
        )
    };
    vec![
        format!("(= {} {})", count, size(l)),
        format!(
            "(forall (({i} Int) ({j} Int)) (! (=> (and (<= 0 {i}) (< {i} {j}) (< {j} {count})) {}) :pattern ({} {})))",
            and(&ordered.smt, &kept),
            item(r, &i),
            item(r, &j)
        ),
        pair(r, l, "came", "goes"),
        pair(l, r, "goes", "came"),
    ]
}

fn len(list: &Term) -> Term {
    match &list.items {
        Some(items) => Term::new(items.len().to_string(), Type::Int),
        None => Term::new(count(&list.smt, list.ty), Type::Int),
    }
}

/// How many items or keys there are.
fn count(value: &str, ty: Type) -> String {
    match ty {
        Type::Map(_) => size(&order(value)),
        _ => size(value),
    }
}

fn keys(map: &Term) -> Term {
    let Type::Map((key, _)) = map.ty else {
        unreachable!("the checker made sure")
    };
    Term::new(order(&map.smt), Type::list(*key))
}

/// `[k: v, ...]`, from the terms of its pairs.
fn pairs(pairs: Vec<(String, String)>, ty: Type) -> Term {
    let start = filler(ty);
    let all = pairs.iter().fold(start, |map, (key, value)| put(&map, ty, key, value));
    Term::new(all, ty)
}

/// What a `forall` or an `exists` calls the position it is at. No other one in
/// this clause starts here.
fn position(quantifier: &Expr) -> Term {
    let Pos { line, column, .. } = quantifier.span.start;
    Term::new(format!("i_{}_{}", line, column), Type::Int)
}

/// A formula with its positions numbered as they appear, so the same clause written
/// in two places gives the same. Only to compare: the names that the solver sees change
/// the order in which it looks at things, and so what it can prove.
fn anywhere(formula: &str) -> String {
    let mut found: Vec<&str> = Vec::new();
    let mut text = String::new();
    // What is between quotes is a text of the program, not a name.
    for (nth, part) in formula.split('"').enumerate() {
        if nth > 0 {
            text.push('"');
        }
        if nth % 2 == 1 {
            text.push_str(part);
            continue;
        }
        for word in part.split_inclusive([' ', '(', ')']) {
            let name = word.trim_end_matches([' ', '(', ')']);
            if !name.starts_with("i_") {
                text.push_str(word);
                continue;
            }
            let at = found.iter().position(|other| *other == name).unwrap_or_else(|| {
                found.push(name);
                found.len() - 1
            });
            text.push_str(&format!("i_{}{}", at, &word[name.len()..]));
        }
    }
    text
}

/// The value of a name that a `forall` or an `exists` brings.
fn inside(header: &Header, over: &Term, index: &Term, name: &str) -> Option<Term> {
    if header.index_name() == Some(name) {
        Some(index.clone())
    } else if header.item_name() == Some(name) {
        Some(at(over, index).1)
    } else {
        None
    }
}

/// A contract clause as a formula: whether it can be evaluated without an
/// error, and its value. It holds when both are true, exactly when the
/// runtime check would pass. Integers have no limits here (D19).
fn formula(expr: &Expr, names: &dyn Fn(&str) -> Term) -> (String, Term) {
    let (works, value) = own_formula(expr, names);
    (works, changed_by(expr, value))
}

/// Whether what a clause puts inside a list, a map or a struct fits there: an Int
/// without limits may not.
fn fits(value: &Term) -> String {
    let int = match value.ty {
        Type::Maybe(Type::Int) if value.items.as_ref().is_some_and(|items| items.len() == 1) => as_sure(value),
        _ => value.clone(),
    };
    match (int.ty, int.number()) {
        (Type::Int, None) => in_range(&int.smt),
        _ => "true".to_string(),
    }
}

fn own_formula(expr: &Expr, names: &dyn Fn(&str) -> Term) -> (String, Term) {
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
        ExprKind::List { items, item } => {
            let mut works = fine();
            let mut values = Vec::new();
            for item in items {
                let (item_works, value) = formula(item, names);
                works = and(&and(&works, &item_works), &fits(&value));
                values.push(value.smt);
            }
            let ty = *item.get().expect("the checker knows its type");
            (works, list(values, ty))
        }
        ExprKind::Field { value, field: name } => {
            let (works, value) = formula(value, names);
            (works, field(&value, name))
        }
        ExprKind::New { ty, fields } => {
            let mut works = fine();
            let mut values = vec![String::new(); fields.len()];
            for (name, value) in fields {
                let (value_works, value) = formula(value, names);
                works = and(&and(&works, &value_works), &fits(&value));
                values[place_of(Type::Struct(ty), name)] = value.smt;
            }
            (works, new(ty, values))
        }
        ExprKind::SortBy { list, field } => {
            let (list_works, list) = formula(list, names);
            let (works, value) = sorted(&list, Some(field));
            (and(&list_works, &works), value)
        }
        ExprKind::Index { list, index } => {
            let (list_works, list) = formula(list, names);
            let (index_works, index) = formula(index, names);
            let (works, value) = at(&list, &index);
            (and(&and(&list_works, &index_works), &works), value)
        }
        ExprKind::Slice { list, start, end } => {
            let (list_works, list) = formula(list, names);
            let (start_works, start) = formula(start, names);
            let (end_works, end) = formula(end, names);
            let (works, value) = slice(&list, &start, &end);
            (and(&and(&list_works, &and(&start_works, &end_works)), &works), value)
        }
        ExprKind::Map {
            pairs: written,
            types,
        } => {
            let mut works = fine();
            let mut stored = |part: &Expr| {
                let (part_works, value) = formula(part, names);
                works = and(&and(&works, &part_works), &fits(&value));
                value.smt
            };
            let terms = written.iter().map(|(key, value)| (stored(key), stored(value))).collect();
            let (key, value) = *types.get().expect("the checker knows them");
            (works, pairs(terms, Type::map(key, value)))
        }
        ExprKind::Call { name, args } if name != "len" && name != "keys" => {
            let mut works = fine();
            let mut terms = Vec::new();
            for arg in args {
                let (arg_works, term) = formula(arg, names);
                works = and(&works, &arg_works);
                terms.push(term);
            }
            let (text_works, value) = about_text(name, &terms);
            (and(&works, &text_works), value)
        }
        ExprKind::Call { name, args } => {
            let (works, value) = formula(&args[0], names);
            (works, if name == "keys" { keys(&value) } else { len(&value) })
        }
        // What it says, about what it is given (D32).
        ExprKind::Holds { predicate, args } => {
            let (works, given) = given(predicate, args, names);
            let (holds_works, value) = formula(predicate.clause(), &|name| find(&given, name));
            (and(&works, &holds_works), value)
        }
        ExprKind::Quantifier { all, header, body } => {
            let (mut works, over) = formula(&header.over, names);
            let (start, end) = match &header.end {
                Some(end) => {
                    let (end_works, end) = formula(end, names);
                    works = and(&works, &end_works);
                    (over.smt.clone(), end.smt)
                }
                None => ("0".to_string(), size(&over.smt)),
            };
            let index = position(expr);
            let name = &index.smt;
            let (body_works, body) =
                formula(body, &|name| inside(header, &over, &index, name).unwrap_or_else(|| names(name)));
            let range = within(&start, name, &end);
            let every = |fact: &str| format!("(forall (({} Int)) (=> {} {}))", name, range, fact);
            // Every value has to work, even after one that decides.
            if body_works != "true" {
                works = and(&works, &every(&body_works));
            }
            let value = match all {
                true => every(&body.smt),
                false => format!("(exists (({} Int)) (and {} {}))", name, range, body.smt),
            };
            (works, Term::new(value, Type::Bool))
        }
        ExprKind::Sum { value, header, condition } => {
            let (mut works, over) = formula(&header.over, names);
            let (start, end) = match &header.end {
                Some(end) => {
                    let (end_works, end) = formula(end, names);
                    works = and(&works, &end_works);
                    (over.smt.clone(), end.smt)
                }
                None => ("0".to_string(), size(&over.smt)),
            };
            let index = position(expr);
            let own = |name: &str| inside(header, &over, &index, name).unwrap_or_else(|| names(name));
            let (mut item_works, _) = formula(value, &own);
            if let Some(condition) = condition {
                let (condition_works, condition) = formula(condition, &own);
                if item_works != "true" {
                    item_works = format!("(or {} {})", not(&condition.smt), item_works);
                }
                item_works = and(&condition_works, &item_works);
            }
            if item_works != "true" {
                let range = within(&start, &index.smt, &end);
                works = and(&works, &format!("(forall (({} Int)) (=> {} {}))", index.smt, range, item_works));
            }
            (works, sums::value(value, header, condition.as_deref(), names))
        }
        _ => unreachable!("the checker only lets formulas through (E401)"),
    }
}

/// The value of each parameter of a predicate, and whether they all work.
fn given(predicate: &Predicate, args: &[Expr], names: &dyn Fn(&str) -> Term) -> (String, Names) {
    let mut works = "true".to_string();
    let mut values = Vec::new();
    for (param, arg) in predicate.params().iter().zip(args) {
        let (arg_works, value) = formula(arg, names);
        works = and(&works, &arg_works);
        values.push((param.name.clone(), value));
    }
    (works, values)
}

fn find(names: &Names, name: &str) -> Term {
    let found = names.iter().find(|(other, _)| other == name);
    found.map(|(_, term)| term.clone()).expect("the checker made sure")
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

/// What is known at some point, as the solver reads it.
struct Script {
    script: String,
    /// The part that says what is known of the functions about text.
    texts: String,
    /// Whether it joins lists.
    joins: bool,
}

struct Loop<'a> {
    invariants: &'a [Expr],
    /// How many scopes were open when the loop started, with the one that
    /// has the position of a `for`.
    depth: usize,
    /// The name of that position, and its value in the next turn.
    next: Option<(String, Term)>,
    /// The position, the item and what the loop changes, as the turn starts.
    before: Names,
    /// The state at each `break`.
    breaks: Vec<State>,
    /// Its place in `Verifier::endings`, if it must be proven to end.
    ending: Option<usize>,
}

/// The value of an expression, or `None` if it never finishes: every path
/// through it ends in `return`, `break` or `continue`. The state means
/// nothing after a `None`.
type Eval = Option<Term>;

/// Names to show in a counterexample, with their values.
type Names = Vec<(String, Term)>;

/// What a turn of a loop has: see `Verifier::turn`.
type Turn = (Option<(String, Term)>, Option<(String, Term)>, Names);

struct Verifier<'a> {
    functions: &'a HashMap<String, Rc<Function>>,
    structs: &'a [&'static Struct],
    /// `None` for the code at the top level.
    current: Option<&'a Function>,
    /// Whether to prove that operations can't stop the program.
    stops: bool,
    /// SMT declarations. They only give names to values, so they are valid
    /// on every path; what depends on the path goes in `State::facts`.
    declarations: String,
    count: usize,
    /// The lists and maps of which only the type is known.
    collections: Names,
    origins: Vec<Origin>,
    /// The origins of the values with a name in the script, by their place in `origins`.
    sources: HashMap<String, BTreeSet<usize>>,
    state: State,
    loops: Vec<Loop<'a>>,
    claims: Vec<Claim>,
    /// The loops that must end, with `stops`.
    endings: Vec<ends::Ending>,
}

impl<'a> Verifier<'a> {
    fn new(
        functions: &'a HashMap<String, Rc<Function>>,
        structs: &'a [&'static Struct],
        current: Option<&'a Function>,
        stops: bool,
    ) -> Self {
        Verifier {
            functions,
            structs,
            current,
            stops,
            declarations: format!(
                "(declare-fun to_float (Int) {})\n",
                sort(Type::Float)
            ),
            count: 0,
            collections: Vec::new(),
            origins: Vec::new(),
            sources: HashMap::new(),
            state: State {
                scopes: vec![Vec::new()],
                facts: Vec::new(),
                loose: false,
            },
            loops: Vec::new(),
            claims: Vec::new(),
            endings: Vec::new(),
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
                [
                    format!("'{}' can break its `ensures {}`", function.name, contract::text(clause)),
                    format!("for what '{}' returns on line {}", function.name, from.start.line),
                    format!("fix the value it returns on line {}", from.start.line),
                ],
            );
        }
    }

    // --- Facts and claims ---

    fn assume(&mut self, fact: String) {
        // What has just been proven comes twice.
        let known = self.state.facts.iter().rev().take(2).any(|other| *other == fact);
        if fact != "true" && !known {
            self.state.facts.push(fact);
        }
    }

    /// A clause as one formula, with the names in scope and maybe `result`.
    fn clause(&mut self, clause: &Expr, result: Option<&Term>) -> String {
        let names = |name: &str| match result {
            Some(result) if name == "result" => result.clone(),
            _ => self.lookup(name),
        };
        let (works, value) = formula(clause, &names);
        let mut facts = Vec::new();
        clause_facts(clause, &names, &mut facts);
        facts.into_iter().for_each(|fact| self.assume(fact));
        and(&works, &value.smt)
    }

    /// Record that a clause must be proven here, then rely on it: a failure
    /// is reported once, not again by everything that follows from it. The texts are
    /// what to say if it can be false, where it must hold, and how to fix it. Returns
    /// the claim, unless it is known already.
    fn claim(
        &mut self,
        clause: &Expr,
        names: Vec<(String, Term)>,
        code: Code,
        span: Span,
        [message, place, help]: [String; 3],
    ) -> Option<&mut Claim> {
        let find = |name: &str| -> Option<Term> {
            names
                .iter()
                .rev()
                .find(|(other, _)| other == name)
                .map(|(_, term)| term.clone())
        };
        let term = |name: &str| find(name).expect("checked before");
        let (works, value) = formula(clause, &term);
        let goal = and(&works, &value.smt);
        let mut facts = Vec::new();
        clause_facts(clause, &term, &mut facts);
        facts.into_iter().for_each(|fact| self.assume(fact));

        let shown: Vec<(String, Term)> = contract::names(clause)
            .into_iter()
            .filter_map(|name| Some((name.to_string(), find(name)?)))
            .filter(|(_, term)| term.ty != Type::Nil)
            .collect();
        let unknown = format!("Can't prove `{}` {}, or find a case where it fails", contract::text(clause), place);
        let claim = self.ask(goal, shown, code, span, [message, unknown, help])?;
        claim.predicates = contract::predicates(clause);
        Some(claim)
    }

    /// Record a formula that must be proven here, and then rely on it. The
    /// texts are what to say if it can be false, what to say if the solver gives
    /// up, and how to fix it. Returns the claim, unless it is known already.
    fn ask(
        &mut self,
        goal: String,
        shown: Vec<(String, Term)>,
        code: Code,
        span: Span,
        [message, unknown, help]: [String; 3],
    ) -> Option<&mut Claim> {
        if self.knows(&goal) {
            return None;
        }
        let params: Vec<(String, Term)> = match self.current {
            Some(_) => self.state.scopes[0]
                .iter()
                .filter(|(_, term)| term.ty != Type::Nil)
                .filter(|param| !shown.contains(param))
                .cloned()
                .collect(),
            None => Vec::new(),
        };

        // The values to show can have things that the goal doesn't: `result` when
        // it is only about one of its fields.
        let shown_too: Vec<&str> = shown.iter().chain(&params).map(|(_, term)| term.smt.as_str()).collect();
        let Script { script, texts, joins } = self.script(&goal, &shown_too.join(" "));
        // With plain numbers there is nothing to doubt: `divide(7, 0)`.
        let fixed = params.is_empty() && shown
                .iter()
                .all(|(_, term)| !term.smt.trim_start_matches("(size ").starts_with('v'));
        // The solver doesn't know which Float an Int becomes.
        let converts = script.contains("(to_float ") || goal.contains("(to_float ");
        // What is known of the result of `sort` and `remove` leaves nothing out.
        let mut vague = texts.lines().filter(|line| {
            !["remove", "sort", "came", "goes"].iter().any(|name| line.starts_with(&format!("(declare-fun |{} ", name)))
        });
        let unchecked = joins || vague.clone().any(texts::is_unchecked);
        let vague = vague.next().is_some();
        let loose = !fixed && (self.state.loose || converts);
        let origins = self.origins_of(&goal);
        self.claims.push(Claim {
            script,
            goal: goal.clone(),
            code,
            span,
            unknown,
            message,
            help,
            names: shown,
            params,
            before: Vec::new(),
            origins,
            collections: self.collections.clone(),
            predicates: Vec::new(),
            loose: loose || vague,
            only_texts: !loose && !unchecked,
            calls: Vec::new(),
            size: 0,
            exists: goal.contains("(exists "),
        });
        self.assume(goal);
        self.claims.last_mut()
    }

    /// All that is known here, with what the solver needs to know about it, to ask about `goal`
    /// and show the values of `shown`.
    fn script(&self, goal: &str, shown: &str) -> Script {
        let mut script = self.declarations.clone();
        for fact in &self.state.facts {
            script.push_str(&format!("(assert {})\n", fact));
        }
        let asked = format!("{} {}", goal, shown);
        let joins = script.contains("(join_ ") || asked.contains("(join_ ");
        let asked = asked.replace("(rejoin_ ", "(join_ ");
        let mut script = script.replace("(rejoin_ ", "(join_ ");
        script.push_str(&texts::number_facts(&script, goal));
        // After the first line, which has the function that they may use.
        let first = script.find('\n').map_or(0, |end| end + 1);
        let (before, after) = sums::declare([&script, &asked]);
        script.insert_str(first, &before);
        script.push_str(&after);
        let texts = declare_texts(&script, &asked);
        let structs = declare_structs(self.structs, |name| script.contains(name) || asked.contains(name));
        let keys = declare_keys(|map| [&script, &asked, &structs].iter().any(|text| text.contains(map)));
        script.insert_str(0, &(keys + &structs + &texts));
        let mentions = |words: [&str; 2]| {
            words.iter().any(|word| script.contains(word) || asked.contains(word))
        };
        let maps = mentions(["(order ", "Map_"]);
        if maps || mentions(["(size ", "Seq_"]) {
            script.insert_str(0, if maps { MAPS } else { "" });
            script.insert_str(0, LISTS);
        }
        if script.contains("Opt_") || asked.contains("Opt_") {
            script.insert_str(0, MAYBES);
        }
        Script { script, texts, joins }
    }

    /// Whether a formula is one of the facts, maybe from a clause written somewhere else.
    fn knows(&self, goal: &str) -> bool {
        let facts = &self.state.facts;
        let quantified = |formula: &str| formula.contains("(i_");
        facts.iter().any(|fact| fact == goal)
            || quantified(goal) && {
                let goal = anywhere(goal);
                facts.iter().any(|fact| quantified(fact) && anywhere(fact) == goal)
            }
    }

    /// Where the values in a formula come from, by their place in `origins`.
    fn sources(&self, smt: &str) -> BTreeSet<usize> {
        let words = smt.split(|c: char| !c.is_ascii_alphanumeric());
        words.filter_map(|word| self.sources.get(word)).flatten().copied().collect()
    }

    fn origins_of(&self, smt: &str) -> Vec<Origin> {
        self.sources(smt).into_iter().map(|at| self.origins[at].clone()).collect()
    }

    /// An operation that stops the program unless `works`. `says` is what goes
    /// wrong and what can't be proven: "can overflow", "never overflows".
    fn can_stop(&mut self, works: &str, code: Code, operation: &Expr, says: [&str; 2], names: Names) {
        if !self.stops || works == "true" {
            return;
        }
        let text = match contract::text(operation) {
            text if text.len() <= 60 => format!("`{}`", text),
            _ => "this".to_string(),
        };
        let help = match code {
            Code::E301 | Code::E306 => "check the values first, or limit them with a `requires` or an `invariant`",
            Code::E302 => "check the divisor first, or say it isn't zero with a `requires` or an `invariant`",
            Code::E305 => "a Float that is a NaN isn't equal to itself: `x == x` says that it isn't one",
            Code::E307 => "check it first: `if k in m { ... }`",
            _ => "ask `is_int` or `is_float` first, or check that it isn't too big",
        };
        let message = match text.as_str() {
            "this" => format!("This {}", says[0]),
            _ => format!("{} {}", text, says[0]),
        };
        let unknown = format!("Can't prove that {} {}, or find a case where it does", text, says[1]);
        self.ask(works.to_string(), names, code, operation.span, [message, unknown, help.to_string()]);
    }

    /// The result of a call or an index, to show it: nothing else says it.
    fn result(&self, expr: &Expr, value: &Term) -> Names {
        match &expr.kind {
            ExprKind::Grouping(inner) => self.result(inner, value),
            ExprKind::Call { .. } | ExprKind::Index { .. } | ExprKind::Field { .. }
                if value.value().is_none() && !is_field_of_variable(expr) =>
            {
                vec![(contract::text(expr), value.clone())]
            }
            _ => Vec::new(),
        }
    }

    /// The variables in some expressions, with their values. If one of them assigns
    /// something, the values now aren't the ones it used.
    fn seen(&self, exprs: &[&Expr]) -> Names {
        let mut assigned = Vec::new();
        exprs.iter().for_each(|expr| assignments(expr, &mut assigned));
        let mut found: Names = Vec::new();
        for name in exprs.iter().flat_map(|expr| contract::names(expr)) {
            if assigned.is_empty() && !found.iter().any(|(other, _)| other == name) {
                found.push((name.to_string(), self.lookup(name)));
            }
        }
        found
    }

    /// `list[index]` or `map[key]` when it has to be there.
    fn must_have(&mut self, works: &str, place: &Term, operation: &Expr, list: &Expr, index: &Expr) {
        let mut names = self.seen(&[index]);
        if let Type::Map(_) = place.ty {
            names.extend(self.seen(&[list]).into_iter().filter(|(_, term)| term.ty.is_collection()));
            self.can_stop(works, Code::E307, operation, ["can ask for a missing key", "never asks for a missing key"], names);
        } else {
            names.push((format!("len({})", contract::text(list)), len(place)));
            self.can_stop(works, Code::E306, operation, ["can be out of range", "is never out of range"], names);
        }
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
        if let Some(limits) = limits(&name, ty) {
            // True of every value of its type, whatever the path.
            self.declarations.push_str(&format!("(assert {})\n", limits));
        }
        if ty.is_collection() {
            self.collections.push((name.clone(), Term::new(name.clone(), ty)));
        }
        Term::new(name, ty)
    }

    /// Give a name to a value, so using it twice doesn't repeat its formula.
    fn named(&mut self, term: Term) -> Term {
        let written = term.number().is_some() || term.ty == Type::Float && term.value().is_some();
        if !term.smt.starts_with('(') || written {
            return term;
        }
        self.count += 1;
        let name = format!("v{}", self.count);
        self.sources.insert(name.clone(), self.sources(&term.smt));
        self.declarations.push_str(&format!(
            "(define-const {} {} {})\n",
            name,
            sort(term.ty),
            term.smt
        ));
        Term {
            smt: name,
            ..term
        }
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
        if a.ty.is_collection()
            && a.smt == b.smt
        {
            return Term::new(a.smt, a.ty);
        }
        let ty = a.ty;
        if let Type::Struct(of) = ty {
            // Field by field, so what is the same on both paths stays known.
            let pairs = fields(&a).into_iter().zip(fields(&b));
            let fields = pairs.map(|(a, b)| self.choose(first, a, b).smt).collect();
            return self.named(new(of, fields));
        }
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
        let value = self.own_value(expr)?;
        let changed = changed_by(expr, value);
        Some(match expr.change.get() {
            // The checker has made sure that it is there.
            Change::Sure(_) => self.checked("true".to_string(), changed),
            _ => changed,
        })
    }

    /// The value as the expression gives it, before any change (D35).
    fn own_value(&mut self, expr: &'a Expr) -> Eval {
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::Nil => Some(own_formula(expr, &|_| Term::nil()).1),
            ExprKind::Variable(name) => Some(self.lookup(name)),
            ExprKind::Grouping(inner) => self.expr(inner),
            ExprKind::Unary { op, right } => {
                let right = self.expr(right)?;
                match op {
                    UnaryOp::Not => Some(Term::new(not(&right.smt), Type::Bool)),
                    UnaryOp::Negate => {
                        let value = self.arithmetic(negate(&right), expr, Vec::new());
                        Some(self.checked("true".to_string(), value))
                    }
                }
            }
            ExprKind::Binary { left, op, right } => {
                let (l, r) = (self.expr(left)?, self.expr(right)?);
                let (works, value) = binary(&l, *op, &r);
                let divides = matches!(op, BinaryOp::Div | BinaryOp::FloorDiv | BinaryOp::Mod);
                let (code, says, mut seen) = match divides {
                    true => (Code::E302, ["can divide by zero", "never divides by zero"], Vec::new()),
                    false => (Code::E305, ["can compare a NaN", "never compares a NaN"], self.result(left, &l)),
                };
                seen.extend(self.result(right, &r));
                let operands: [&Expr; 2] = [left, right];
                seen.extend(self.seen(&operands[usize::from(divides)..]));
                if value.ty == Type::Float || works.contains("fp.") || value.smt.contains("(fp.") {
                    self.assume(conversion(&l));
                    self.assume(conversion(&r));
                }
                self.can_stop(&works, code, expr, says, seen);
                self.assume(works.clone());
                if let Some(fact) = division_fact(&l, *op, &r) {
                    self.assume(fact);
                }
                let fits = matches!(op, BinaryOp::Mod) || divides && r.number().is_some_and(|n| n > 0);
                let value = match fits {
                    true => value,
                    false => {
                        let results = [self.result(left, &l), self.result(right, &r)].concat();
                        self.arithmetic(value, expr, results)
                    }
                };
                if self.stops
                    && value.ty == Type::Float
                    && let Some(nan) = gives_nan(&l, *op, &r)
                {
                    let value = self.named(value);
                    self.assume(works);
                    self.assume(format!("(= (fp.isNaN {}) {})", value.smt, nan));
                    return Some(value);
                }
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
            ExprKind::AssignItem { name, path, value } => {
                let whole = self.lookup(name);
                let mut places = Vec::new();
                let mut ty = whole.ty;
                for step in path {
                    ty = ty.sure();
                    let place = match step {
                        Step::Index(index) => {
                            let index = self.expr(index)?;
                            Place::Item(self.named(index))
                        }
                        Step::Field(field) => Place::Field(place_of(ty, field)),
                    };
                    ty = match (ty, &place) {
                        (Type::Struct(of), Place::Field(at)) => of.fields()[*at].ty,
                        (Type::List(inner) | Type::Map((_, inner)), _) => *inner,
                        _ => unreachable!("the checker made sure"),
                    };
                    places.push(place);
                }
                let value = self.expr(value)?;
                let value = self.named(value);
                let whole = self.lookup(name);
                let mut inside = whole.clone();
                // `name[a].b`, up to each step.
                let mut text = Expr::new(ExprKind::Variable(name.clone()), expr.span);
                for (i, (step, place)) in path.iter().zip(&places).enumerate() {
                    let (works, next) = follow(&inside, place);
                    let longer = stepped(text.clone(), step, expr.span);
                    // The last index can add a key to a map.
                    if let Step::Index(index) = step
                        && (i + 1 < path.len() || matches!(inside.ty, Type::List(_)))
                    {
                        self.must_have(&works, &inside, &longer, &text, index);
                        self.assume(works);
                    }
                    (inside, text) = (next, longer);
                }
                let new = self.named(changed(&whole, &places, &value));
                self.assign(name, new);
                Some(Term::nil())
            }
            ExprKind::Field { value, field: name } => {
                let value = self.expr(value)?;
                let value = self.named(value);
                let value = field(&value, name);
                match value.smt.starts_with('(') {
                    true => Some(self.checked("true".to_string(), value)),
                    false => Some(value),
                }
            }
            ExprKind::New { ty, fields } => {
                let mut values = vec![String::new(); fields.len()];
                for (name, value) in fields {
                    let value = self.expr(value)?;
                    values[place_of(Type::Struct(ty), name)] = self.named(value).smt;
                }
                Some(new(ty, values))
            }
            ExprKind::SortBy { list, field } => {
                let term = self.expr(list)?;
                let term = self.named(term);
                let (works, value) = sorted(&term, Some(field));
                let says = ["can compare a NaN", "never compares a NaN"];
                let seen = self.seen(&[list]);
                self.can_stop(&works, Code::E305, expr, says, seen);
                let value = self.checked(works, value);
                for fact in sorted_facts(&term, Some(field), &value) {
                    self.assume(fact);
                }
                Some(value)
            }
            ExprKind::List { items, item } => {
                let mut values = Vec::new();
                for item in items {
                    let value = self.expr(item)?;
                    values.push(self.named(value).smt);
                }
                let ty = *item.get().expect("the checker knows its type");
                Some(list(values, ty))
            }
            ExprKind::Index { list, index } => {
                let place = self.expr(list)?;
                let place = self.named(place);
                let position = self.expr(index)?;
                let position = self.named(position);
                let (works, value) = at(&place, &position);
                self.must_have(&works, &place, expr, list, index);
                Some(self.checked(works, value))
            }
            ExprKind::Slice { list, start, end } => {
                let whole = self.expr(list)?;
                let whole = self.named(whole);
                let from = self.expr(start)?;
                let from = self.named(from);
                let to = self.expr(end)?;
                let to = self.named(to);
                let (works, value) = slice(&whole, &from, &to);
                let mut names = self.seen(&[start, end]);
                names.push((format!("len({})", contract::text(list)), len(&whole)));
                self.can_stop(&works, Code::E306, expr, ["can be out of range", "is never out of range"], names);
                Some(self.checked(works, value))
            }
            ExprKind::Map {
                pairs: written,
                types,
            } => {
                let mut terms = Vec::new();
                for (key, value) in written {
                    let key = self.expr(key)?;
                    let key = self.named(key).smt;
                    let value = self.expr(value)?;
                    terms.push((key, self.named(value).smt));
                }
                let (key, value) = *types.get().expect("the checker knows them");
                Some(pairs(terms, Type::map(key, value)))
            }
            ExprKind::Call { name, .. } if name == "input" => {
                // The same one every time.
                Some(self.checked("true".to_string(), Term::new("input_", Type::list(Type::String))))
            }
            ExprKind::Call { name, args } if builtin::is_built_in(name) && name != "len" && name != "keys" => {
                let mut terms = Vec::new();
                for arg in args {
                    let term = self.expr(arg)?;
                    terms.push(self.named(term));
                }
                let (works, value) = about_text(name, &terms);
                let known = value.value().is_some();
                if name == "float" {
                    self.assume(conversion(&terms[0]));
                }
                if name == "remove" {
                    self.must_have(&works, &terms[0], expr, &args[0], &args[1]);
                } else {
                    let args: Vec<&Expr> = args.iter().collect();
                    let seen = self.seen(&args);
                    let (code, says) = match (name.as_str(), terms[0].ty) {
                        ("sort", _) => (Code::E305, ["can compare a NaN", "never compares a NaN"]),
                        (_, Type::Float) => (Code::E308, ["can be too big for an Int", "is never too big for an Int"]),
                        _ => (Code::E308, ["can get something that isn't a number", "never gets something that isn't a number"]),
                    };
                    self.can_stop(&works, code, expr, says, seen);
                }
                let value = self.checked(works, value);
                if known {
                    return Some(value);
                }
                let value = self.named(value);
                for fact in text_facts(name, &terms, &value) {
                    self.assume(fact);
                }
                Some(value)
            }
            ExprKind::Call { name, args } if name == "len" || name == "keys" => {
                let value = self.expr(&args[0])?;
                let value = self.named(value);
                let result = if name == "keys" { keys(&value) } else { len(&value) };
                Some(self.checked("true".to_string(), result))
            }
            ExprKind::Quantifier { .. } | ExprKind::Sum { .. } | ExprKind::Holds { .. } => unreachable!("only in contracts"),
            ExprKind::Assert(clause) => {
                let names = self.visible();
                self.claim(
                    clause,
                    names,
                    Code::E407,
                    clause.span,
                    [
                        format!("This `assert {}` can fail", contract::text(clause)),
                        "here".to_string(),
                        "fix the code before it, or the `assert`".to_string(),
                    ],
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
            } => self.repeat(expr.span.start.line, condition, invariants, body),
            ExprKind::For {
                header,
                invariants,
                body,
            } => self.for_each(expr.span.start.line, header, invariants, body),
            ExprKind::Break => {
                if let Some(current) = self.loops.last_mut() {
                    let mut state = self.state.clone();
                    state.scopes.truncate(current.depth);
                    current.breaks.push(state);
                }
                None
            }
            ExprKind::Continue => {
                self.end_of_turn(expr.span.start.line);
                None
            }
            ExprKind::Function(_) | ExprKind::Struct(_) | ExprKind::Predicate(_) => Some(Term::nil()),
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

    /// The result of an operation with numbers, which can overflow.
    fn arithmetic(&mut self, value: Term, operation: &Expr, mut names: Names) -> Term {
        if value.ty != Type::Int || value.number().is_some() {
            return value;
        }
        let value = self.named(value);
        names.extend(self.seen(&[operation]));
        self.can_stop(&in_range(&value.smt), Code::E301, operation, ["can overflow", "never overflows"], names);
        value
    }

    /// The result of an operation that has passed its runtime checks.
    fn checked(&mut self, works: String, value: Term) -> Term {
        self.assume(works);
        if value.ty == Type::Int && value.number().is_none() {
            let value = self.named(value);
            self.assume(in_range(&value.smt));
            return value;
        }
        if value.ty.is_collection() && value.items.is_none() {
            let value = self.named(value);
            if !matches!(value.ty, Type::Struct(_) | Type::Maybe(_)) {
                self.assume(format!("(<= 0 {} {})", count(&value.smt, value.ty), i64::MAX));
            }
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
                [
                    format!("This call can break `requires {}` of '{}'", contract::text(clause), name),
                    format!("for this call to '{}'", name),
                    "check it before calling, or require it in the caller too".to_string(),
                ],
            );
        }

        let result = self.unknown(function.return_type);
        if function.return_type != Type::Nil {
            self.state.loose = true;
            let mut sources: BTreeSet<usize> =
                names.iter().flat_map(|(_, value)| self.sources(&value.smt)).collect();
            sources.insert(self.origins.len());
            self.sources.insert(result.smt.clone(), sources);
            self.origins.push(Origin {
                from: Contract::Call(name.to_string()),
                name: "result".to_string(),
                told: function.ensures.iter().any(|clause| contract::names(clause).contains(&"result")),
            });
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
        line: usize,
        condition: &'a Expr,
        invariants: &'a [Expr],
        body: &'a Expr,
    ) -> Eval {
        self.start_loop(invariants);
        let before = self.forget(&[condition, body], line, invariants);
        self.rely_on(invariants);
        let base = self.state.facts.len();
        // Before the condition, as it is at the end of a turn: it can change something.
        let ending = self.stops.then(|| self.ending(condition, invariants));

        // The parser doesn't let the condition jump out of this loop.
        let condition = self.expr(condition)?;
        let condition = self.named(condition);
        let mut exit = self.state.clone();

        self.assume(condition.smt.clone());
        exit.facts.push(not(&condition.smt));
        self.turn(invariants, body, (None, None, before), base, exit, ending);
        Some(Term::nil())
    }

    /// `for`: also one turn for all of them, at any position. The list and
    /// the ends of a range are the ones there were before the first one.
    fn for_each(&mut self, line: usize, header: &'a Header, invariants: &'a [Expr], body: &'a Expr) -> Eval {
        let over = self.expr(&header.over)?;
        let over = self.named(over);
        let (start, end) = match &header.end {
            Some(end) => {
                let end = self.expr(end)?;
                (over.clone(), self.named(end))
            }
            None => (Term::new("0", Type::Int), len(&over)),
        };

        self.state.scopes.push(Vec::new());
        if let Some(name) = header.index_name() {
            self.declare(name, start.clone());
        }
        self.start_loop(invariants);
        let changed = self.forget(&[body], line, invariants);
        let position = self.unknown(Type::Int);
        self.state.loose = true;
        let i = &position.smt;
        if let Some(name) = header.index_name() {
            self.assign(name, position.clone());
        }
        self.assume(format!("(<= {} {})", start.smt, i));
        // A range that ends before it starts has no turns.
        self.assume(format!("(or (<= {} {}) (= {} {}))", i, end.smt, i, start.smt));
        self.rely_on(invariants);
        let base = self.state.facts.len();

        let mut exit = self.state.clone();
        exit.facts.push(format!("(>= {} {})", i, end.smt));
        self.assume(format!("(< {} {})", i, end.smt));
        let next = self.named(Term::new(format!("(+ {} 1)", i), Type::Int));
        let next = header.index_name().map(|name| (name.to_string(), next));
        let mut before = Names::new();
        before.extend(header.index_name().map(|name| (name.to_string(), position.clone())));
        let item = header.item_name().map(|name| {
            let (_, value) = at(&over, &position);
            (name, self.checked("true".to_string(), value))
        });
        let item = item.map(|(name, value)| (name.to_string(), self.named(value)));
        before.extend(item.clone());
        before.extend(changed);
        self.turn(invariants, body, (next, item, before), base, exit, None);
        self.state.scopes.pop();
        Some(Term::nil())
    }

    /// Every invariant must hold when a loop starts.
    fn start_loop(&mut self, invariants: &'a [Expr]) {
        for invariant in invariants {
            let names = self.visible();
            self.claim(
                invariant,
                names,
                Code::E406,
                invariant.span,
                [
                    "This invariant can be false when the loop starts".to_string(),
                    "when the loop starts".to_string(),
                    "fix the values the loop starts with, or the invariant".to_string(),
                ],
            );
        }
    }

    /// Forget what a loop changes, to stand at the start of any turn. If it only
    /// changes some fields of a struct, the rest is still known. Returns what it changes,
    /// with the values it has then.
    fn forget(&mut self, parts: &[&Expr], line: usize, invariants: &[Expr]) -> Names {
        let mut found = Vec::new();
        for part in parts {
            changes(part, &mut found);
        }
        let mut changes = Names::new();
        for (name, path) in found {
            // A name declared inside the loop isn't in scope yet.
            let known = self.visible().iter().any(|(other, _)| other == name);
            if known {
                let whole = self.lookup(name);
                let mut places = Vec::new();
                let mut ty = whole.ty;
                for field in path {
                    let Type::Struct(of) = ty.sure() else { unreachable!("the checker made sure") };
                    let at = place_of(ty.sure(), field);
                    ty = of.fields()[at].ty;
                    places.push(Place::Field(at));
                }
                let value = self.unknown(ty);
                self.sources.insert(value.smt.clone(), BTreeSet::from([self.origins.len()]));
                self.origins.push(Origin {
                    from: Contract::Loop(line),
                    name: name.to_string(),
                    told: invariants.iter().any(|clause| contract::names(clause).contains(&name)),
                });
                let value = self.named(changed(&whole, &places, &value));
                changes.retain(|(other, _)| other != name);
                changes.push((name.to_string(), value.clone()));
                self.assign(name, value);
                self.state.loose = true;
            }
        }
        changes
    }

    fn rely_on(&mut self, invariants: &'a [Expr]) {
        for invariant in invariants {
            let holds = self.clause(invariant, None);
            self.assume(holds);
        }
    }

    /// One turn of a loop, from its state at the start of the body, and then
    /// the state after the loop: `exit`, or any `break`. A `for` gives the
    /// name of its position with its next value, and its item. Then, the values to
    /// show if the turn breaks an invariant.
    fn turn(
        &mut self,
        invariants: &'a [Expr],
        body: &'a Expr,
        (next, item, before): Turn,
        base: usize,
        mut exit: State,
        ending: Option<usize>,
    ) {
        self.loops.push(Loop {
            invariants,
            depth: self.state.scopes.len(),
            next,
            before,
            breaks: Vec::new(),
            ending,
        });
        self.state.scopes.push(Vec::new());
        if let Some((name, value)) = item {
            self.declare(&name, value);
        }
        if self.expr(body).is_some() {
            self.end_of_turn(body.span.end.line);
        }
        let finished = self.loops.pop().expect("pushed above");
        for state in finished.breaks {
            let first = self.unknown(Type::Bool).smt;
            exit = self.join(&first, base, exit, state);
        }
        self.state = exit;
    }

    /// A loop that must end, as one of its turns starts. Returns its place in `endings`.
    fn ending(&mut self, condition: &Expr, invariants: &[Expr]) -> usize {
        let value = |value: &Expr| formula(value, &|name| self.lookup(name)).1;
        let numbers = ends::numbers(condition, invariants, &|expr| value(expr).ty == Type::Int);
        // Without a name, which would change what is asked about everything else.
        let before = numbers.iter().map(|number| ends::as_int(&value(&number.value)).smt).collect();
        self.endings.push(ends::Ending { span: condition.span, numbers, before, turns: Vec::new() });
        self.endings.len() - 1
    }

    /// Every invariant must hold again before the next turn, and some number of the loop
    /// must have gone down.
    fn end_of_turn(&mut self, line: usize) {
        let Some(current) = self.loops.last() else { return };
        let (invariants, depth, ending) = (current.invariants, current.depth, current.ending);
        let (next, before) = (current.next.clone(), current.before.clone());
        let mut names: Vec<_> = self.state.scopes[..depth].iter().flatten().cloned().collect();
        names.extend(next);
        for invariant in invariants {
            let origins: Vec<Vec<Origin>> = before.iter().map(|(_, value)| self.origins_of(&value.smt)).collect();
            let claim = self.claim(
                invariant,
                names.clone(),
                Code::E406,
                invariant.span,
                [
                    "This invariant can be false after a turn of the loop".to_string(),
                    "after a turn of the loop".to_string(),
                    "fix the loop's body, or the invariant".to_string(),
                ],
            );
            if let Some(claim) = claim {
                // Not the values that have nothing to do with this invariant, or haven't
                // changed.
                let matters = |value: &(String, Term), origins: &[Origin]| {
                    origins.iter().all(|origin| claim.origins.contains(origin)) && !claim.names.contains(value)
                };
                let values = before.iter().zip(&origins).filter(|(value, origins)| matters(value, origins));
                claim.before = values.map(|(value, _)| value.clone()).collect();
            }
        }
        if let Some(ending) = ending {
            let find = |name: &str| {
                let found = names.iter().rev().find(|(other, _)| other == name);
                found.map(|(_, value)| value.clone()).expect("it is in scope around the loop")
            };
            let after = |number: &ends::Number| ends::as_int(&formula(&number.value, &find).1).smt;
            let after: Vec<String> = self.endings[ending].numbers.iter().map(after).collect();
            let script = self.script(&after.join(" "), &self.endings[ending].before.join(" ")).script;
            self.endings[ending].turns.push(ends::Turn { line, script, after });
        }
    }
}

/// The names assigned anywhere inside an expression, once each.
pub fn assignments(expr: &Expr, found: &mut Vec<String>) {
    let mut all = Vec::new();
    changes(expr, &mut all);
    for (name, _) in all {
        if !found.iter().any(|other| other == name) {
            found.push(name.to_string());
        }
    }
}

/// What an expression assigns anywhere inside it, once each: a name, and the
/// fields that lead to what changes. `e.items[i] = 0` changes `e.items`.
pub fn changes<'a>(expr: &'a Expr, found: &mut Vec<(&'a str, Vec<&'a FieldName>)>) {
    let mut add = |name: &'a str, path: Vec<&'a FieldName>| {
        let same = |other: &[&FieldName]| {
            other.len() == path.len() && other.iter().zip(&path).all(|(a, b)| a.name == b.name)
        };
        if !found.iter().any(|(other, fields)| *other == name && same(fields)) {
            found.push((name, path));
        }
    };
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
        | ExprKind::Quantifier { .. }
        | ExprKind::Sum { .. }
        | ExprKind::Holds { .. }
        | ExprKind::Function(_)
        | ExprKind::Struct(_)
        | ExprKind::Predicate(_)
        | ExprKind::Return(None) => {}
        ExprKind::Assign { name, value } => {
            add(name, Vec::new());
            changes(value, found);
        }
        ExprKind::AssignItem { name, path, value } => {
            let fields = path.iter().map_while(|step| match step {
                Step::Field(field) => Some(field),
                Step::Index(_) => None,
            });
            add(name, fields.collect());
            for step in path {
                if let Step::Index(index) = step {
                    changes(index, found);
                }
            }
            changes(value, found);
        }
        ExprKind::New { fields, .. } => {
            fields.iter().for_each(|(_, value)| changes(value, found));
        }
        ExprKind::Unary { right: inner, .. }
        | ExprKind::Grouping(inner)
        | ExprKind::Field { value: inner, .. }
        | ExprKind::SortBy { list: inner, .. }
        | ExprKind::Print(inner)
        | ExprKind::Declare { value: inner, .. }
        | ExprKind::Return(Some(inner)) => changes(inner, found),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Logical { left, right, .. }
        | ExprKind::Index {
            list: left,
            index: right,
        } => {
            changes(left, found);
            changes(right, found);
        }
        ExprKind::Slice { list, start, end } => {
            [list, start, end].into_iter().for_each(|part| changes(part, found));
        }
        ExprKind::Map { pairs, .. } => {
            for (key, value) in pairs {
                changes(key, found);
                changes(value, found);
            }
        }
        ExprKind::Block(items)
        | ExprKind::Call { args: items, .. }
        | ExprKind::List { items, .. } => {
            for item in items {
                changes(item, found);
            }
        }
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            changes(condition, found);
            changes(then_branch, found);
            if let Some(else_branch) = else_branch {
                changes(else_branch, found);
            }
        }
        ExprKind::For { header, body, .. } => {
            changes(&header.over, found);
            if let Some(end) = &header.end {
                changes(end, found);
            }
            changes(body, found);
        }
        ExprKind::While { condition, body, .. } => {
            changes(condition, found);
            changes(body, found);
        }
    }
}

/// `value[index]` or `value.field`, to talk about it.
fn stepped(value: Expr, step: &Step, span: Span) -> Expr {
    let value = Box::new(value);
    let kind = match step {
        Step::Index(index) => ExprKind::Index { list: value, index: Box::new(index.clone()) },
        Step::Field(field) => ExprKind::Field { value, field: field.clone() },
    };
    Expr::new(kind, span)
}

/// `e.a.b`: a counterexample already shows it with the variable.
fn is_field_of_variable(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Field { value, .. } => {
            matches!(value.kind, ExprKind::Variable(_)) || is_field_of_variable(value)
        }
        _ => false,
    }
}

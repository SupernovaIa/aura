//! What the solver is told about sums (D38).
//!
//! It knows nothing of them and can't do induction. Every different sum of a program, whatever
//! list it is about, has a function `sum_n` of what it uses and of its two ends, and the facts that
//! `facts` gives. When they are not enough to find a case that fails, `short` writes the sums out
//! item by item, for short lists.

use super::*;

/// One kind of sum: the same value and condition, of any lists and with any other values.
struct Shape {
    /// The types of what it uses that doesn't change from item to item: `q1`, `q2`...
    args: Vec<Type>,
    /// What the item at `q0` adds.
    part: String,
    /// Whether it adds ones.
    counts: bool,
}

thread_local! {
    /// The ones of this program, in the order they are found, so the ones inside another go first.
    static SHAPES: RefCell<Vec<Shape>> = const { RefCell::new(Vec::new()) };
}

/// Around what a script says of the sums, to find it.
const START: &str = "; sums\n";
const END: &str = "; end of sums\n";

/// The most items of a sum of a known length that are written one by one.
pub const WRITTEN: usize = 16;

/// Forget the sums of another program.
pub fn start() {
    SHAPES.with(|shapes| shapes.borrow_mut().clear());
}

/// Takes out of a sum what is the same for every item.
struct Lift<'a> {
    header: &'a Header,
    /// The list, and where the sum starts in it.
    list: Option<(&'a Expr, &'a Expr)>,
    /// The names that a `forall` or another sum inside brings.
    inner: Vec<String>,
    names: &'a dyn Fn(&str) -> Term,
    /// Each one as it is written, and its value.
    args: Vec<(String, Term)>,
}

/// The name of an argument, which no program can have.
fn argument(n: usize) -> String {
    format!("%{}", n)
}

fn is_comparison(op: BinaryOp) -> bool {
    use BinaryOp::*;
    matches!(op, Equal | NotEqual | Less | LessEqual | Greater | GreaterEqual)
}

fn is_literal(expr: &Expr) -> bool {
    matches!(expr.bare().kind, ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Nil)
}

impl Lift<'_> {
    /// Whether an expression is the same for every item.
    fn is_fixed(&self, expr: &Expr) -> bool {
        let own = [self.header.index_name(), self.header.item_name()];
        contract::names(expr)
            .iter()
            .all(|name| !own.contains(&Some(name)) && !self.inner.iter().any(|inner| inner == name))
    }

    fn argument(&mut self, expr: &Expr) -> Expr {
        let text = contract::text(expr);
        let value = formula(expr, self.names).1;
        let same = |(other, term): &(String, Term)| *other == text && term.ty == value.ty;
        let at = self.args.iter().position(same).unwrap_or_else(|| {
            self.args.push((text, value));
            self.args.len() - 1
        });
        Expr::new(ExprKind::Variable(argument(at + 1)), expr.span)
    }

    /// The same expression in terms of `%0`, the position, and of the arguments.
    fn rewrite(&mut self, expr: &mut Expr) {
        if let ExprKind::Variable(name) = &expr.kind
            && !self.inner.contains(name)
        {
            if name.starts_with('%') {
                return;
            }
            let position = Expr::new(ExprKind::Variable(argument(0)), expr.span);
            let kind = if self.header.item_name() == Some(name) {
                let (list, _) = self.list.expect("only a list has items");
                ExprKind::Index { list: Box::new(self.argument(list)), index: Box::new(position) }
            } else if self.header.index_name() == Some(name) {
                match self.list {
                    Some((_, start)) if !matches!(start.kind, ExprKind::Int(0)) => ExprKind::Grouping(Box::new(Expr::new(
                        ExprKind::Binary { left: Box::new(position), op: BinaryOp::Sub, right: Box::new(self.argument(start)) },
                        expr.span,
                    ))),
                    _ => position.kind,
                }
            } else {
                // It may be read as something else in the place where it is.
                *expr = self.argument(expr);
                return;
            };
            expr.kind = kind;
            return;
        }
        if is_literal(expr) {
            return;
        }
        if self.is_fixed(expr) {
            *expr = self.argument(expr);
            return;
        }
        let compares = matches!(&expr.kind, ExprKind::Binary { op, .. } if is_comparison(*op));
        let own: Vec<String> = match &expr.kind {
            ExprKind::Quantifier { header, .. } | ExprKind::Sum { header, .. } => {
                std::iter::once(&header.first).chain(&header.second).cloned().collect()
            }
            _ => Vec::new(),
        };
        let bounds = match &expr.kind {
            ExprKind::Quantifier { header, .. } | ExprKind::Sum { header, .. } => 1 + usize::from(header.end.is_some()),
            _ => 0,
        };
        let outer = self.inner.len();
        for (i, part) in contract::parts_mut(expr).into_iter().enumerate() {
            if i == bounds {
                self.inner.extend(own.iter().cloned());
            }
            match part.bare().kind {
                // `x > 5` is the same sum as `x > limit`.
                ExprKind::Int(_) if compares => *part = self.argument(part),
                _ => self.rewrite(part),
            }
        }
        self.inner.truncate(outer);
    }
}

/// A sum as a term. What must be true for it to work is up to who calls it.
pub fn value(value: &Expr, header: &Header, condition: Option<&Expr>, names: &dyn Fn(&str) -> Term) -> Term {
    let zero = Expr::new(ExprKind::Int(0), value.span);
    // A slice is a part of its list.
    let (list, start, end) = match (&header.end, &header.over.bare().kind) {
        (Some(end), _) => (None, formula(&header.over, names).1.smt, formula(end, names).1.smt),
        (None, ExprKind::Slice { list, start, end }) => {
            (Some((&**list, &**start)), formula(start, names).1.smt, formula(end, names).1.smt)
        }
        (None, _) => {
            let list = formula(&header.over, names).1;
            (Some((&*header.over, &zero)), "0".to_string(), len(&list).smt)
        }
    };
    let mut lift = Lift { header, list, inner: Vec::new(), names, args: Vec::new() };
    let mut adds = value.clone();
    lift.rewrite(&mut adds);
    let condition = condition.map(|condition| {
        let mut condition = condition.clone();
        lift.rewrite(&mut condition);
        condition
    });
    let args = lift.args;
    let inside = |name: &str| match name.strip_prefix('%').and_then(|n| n.parse::<usize>().ok()) {
        Some(0) => Term::new("q0", Type::Int),
        Some(n) => Term::new(format!("q{}", n), args[n - 1].1.ty),
        None => names(name),
    };
    let mut part = formula(&adds, &inside).1.smt;
    if let Some(condition) = &condition {
        part = format!("(ite {} {} 0)", formula(condition, &inside).1.smt, part);
    }
    // The positions of a `forall` say where it is written, which doesn't matter.
    let shape = Shape {
        args: args.iter().map(|(_, term)| term.ty).collect(),
        part: anywhere(&part),
        counts: matches!(adds.bare().kind, ExprKind::Int(1)),
    };
    let n = SHAPES.with(|shapes| {
        let mut shapes = shapes.borrow_mut();
        let same = |other: &Shape| other.part == shape.part && other.args == shape.args;
        shapes.iter().position(same).unwrap_or_else(|| {
            shapes.push(shape);
            shapes.len() - 1
        })
    });
    let args: Vec<&str> = args.iter().map(|(_, term)| term.smt.as_str()).collect();
    let args = args.iter().map(|arg| format!("{} ", arg)).collect::<String>();
    Term::new(format!("(sum_{} {}{} {})", n, args, start, end), Type::Int)
}

/// Whether a formula has a sum of this kind.
fn mentions(formula: &str, n: usize) -> bool {
    formula.contains(&format!("(sum_{} ", n))
}

/// What a script has to say of the sums in some formulas: before them, and after the
/// declarations of what they mention.
pub fn declare(formulas: [&str; 2]) -> (String, String) {
    SHAPES.with(|shapes| {
        let shapes = shapes.borrow();
        let used = used(&shapes, &formulas);
        if used.is_empty() {
            return (String::new(), String::new());
        }
        let cuts = cuts(formulas);
        let from_start = |(_, args): (usize, Vec<&str>)| args[args.len() - 2] == "0";
        let whole = cuts.is_empty() && formulas.iter().all(|formula| calls_in(formula, &used).into_iter().all(from_start));
        let mut before = START.to_string();
        if !cuts.is_empty() {
            before.push_str("(declare-fun cut_ (Int) Bool)\n");
        }
        for (i, &n) in used.iter().enumerate() {
            before.push_str(&facts(n, &shapes[n]));
            for &other in &used[..i] {
                before.push_str(&facts_of_two(&shapes, other, n));
                before.push_str(&facts_of_two(&shapes, n, other));
            }
            if !whole {
                before.push_str(&facts_of_pieces(n, &shapes[n], !cuts.is_empty()));
            }
            before.push_str(&facts_of_sorted(n, &shapes[n], formulas));
        }
        before.push_str(END);
        let after = match cuts.is_empty() {
            true => String::new(),
            false => {
                let cuts: String = cuts.iter().map(|cut| format!("(assert (cut_ {}))\n", cut)).collect();
                format!("{}{}{}", START, cuts, END)
            }
        };
        (before, after)
    })
}

/// Where some list is cut or joined, and so where the sums of its items have to be split: the
/// ends of a slice, the end of the first of two lists, and what `remove` takes out.
fn cuts(formulas: [&str; 2]) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let mut add = |cut: String| {
        if cut != "0" && !texts::has_bound(&cut) && !found.contains(&cut) {
            found.push(cut);
        }
    };
    let next = |formula: &'_ str| texts::term_end(formula);
    for formula in formulas {
        // See `slice`, `concat` and `list_without`.
        for (at, start) in formula.match_indices("(lambda ((q") {
            let lambda = &formula[at..at + next(&formula[at..])];
            let name = &lambda[start.len() - 1..];
            let name = &name[..name.find(' ').unwrap_or(0)];
            if let Some(rest) = lambda.split_once(&format!("Int)) (ite (< {} ", name)).map(|(_, rest)| rest) {
                let cut = &rest[..next(rest)];
                add(cut.to_string());
                if !cut.starts_with("(size ") {
                    add(format!("(+ {} 1)", cut));
                }
            } else if let Some((_, rest)) = lambda.rsplit_once(&format!("(+ {} ", name)) {
                let start = &rest[..next(rest)];
                add(start.to_string());
                let size = formula[at + lambda.len()..].trim_start();
                if let Some(end) = size.strip_prefix("(- ") {
                    add(end[..next(end)].to_string());
                }
            }
        }
        for (at, start) in formula.match_indices("(|remove ") {
            let rest = &formula[at + start.len()..];
            let Some((_, rest)) = rest.split_once("| ") else { continue };
            let (map, rest) = rest.split_at(next(rest));
            let key = rest.trim_start();
            let gone = format!("(select (place {}) {})", map, &key[..next(key)]);
            add(format!("(+ {} 1)", gone));
            add(gone);
        }
    }
    found
}

/// The kinds of sums in some formulas, and in the ones inside them, in order.
fn used(shapes: &[Shape], formulas: &[&str]) -> Vec<usize> {
    let mut used: Vec<usize> = Vec::new();
    for n in (0..shapes.len()).rev() {
        let inside = used.iter().any(|&other| mentions(&shapes[other].part, n));
        if inside || formulas.iter().any(|formula| mentions(formula, n)) {
            used.push(n);
        }
    }
    used.reverse();
    used
}

impl Shape {
    /// `(q1 Int) (q2 String) `, with another letter for another one of the same kind.
    fn params(&self, letter: char) -> String {
        let params = self.args.iter().enumerate();
        params.map(|(i, ty)| format!("({}{} {}) ", letter, i + 1, sort(*ty))).collect()
    }

    fn names(&self, letter: char) -> String {
        (1..=self.args.len()).map(|i| format!("{}{} ", letter, i)).collect()
    }

    fn sorts(&self) -> String {
        self.args.iter().map(|ty| format!("{} ", sort(*ty))).collect()
    }

    /// What one item adds.
    fn declare_part(&self, n: usize) -> String {
        format!("(define-fun part_{} ({}(q0 Int)) Int {})\n", n, self.params('q'), self.part)
    }

    /// What makes the solver think of the item at `at`: that it is read from one of the lists.
    fn reads(&self, letter: char, at: &str) -> Vec<String> {
        (1..=self.args.len())
            .filter(|i| self.part.contains(&format!("(select (items q{}) q0)", i)))
            .map(|i| item(&format!("{}{}", letter, i), at))
            .collect()
    }
}

fn facts(n: usize, shape: &Shape) -> String {
    let (q, p) = (shape.names('q'), shape.names('p'));
    let (q_params, p_params) = (shape.params('q'), shape.params('p'));
    let sorts = shape.sorts();
    let ends = "(low Int) (high Int)";
    let (all, one) = (format!("(sum_{} {}low high)", n, q), format!("(run_{} {}low high)", n, q));
    let other = format!("(run_{} {}low high)", n, p);
    let part = |args: &str, at: &str| format!("(part_{} {}{})", n, args, at);
    let inside = |at: &str| within("low", at, "high");
    let mut text = shape.declare_part(n);
    let mut declare = |name: &str, sorts: &str| {
        text.push_str(&format!("(declare-fun {}_{} ({}Int Int) Int)\n", name, n, sorts));
    };
    declare("sum", &sorts);
    // The same sum. Only the ones that are written open up, one item: the solver would never end.
    declare("run", &sorts);
    declare("minus", &sorts);
    declare("plus", &sorts);
    let both = format!("{}{}", sorts, sorts);
    declare("more", &both);
    declare("first", &both);
    declare("second", &both);
    let mut say = |params: &str, pattern: &[&str], fact: String| {
        text.push_str(&format!(
            "(assert (forall ({}{}) (! {} :pattern ({}))))\n",
            params,
            ends,
            fact,
            pattern.join(" ")
        ));
    };
    let last = "(- high 1)";
    let before = format!("(run_{} {}low {})", n, q, last);
    say(&q_params, &[&all], format!("(= {} {})", all, one));
    say(&q_params, &[&all], format!("(= {} (ite (<= high low) 0 (+ {} {})))", one, before, part(&q, last)));
    let minus = format!("(minus_{} {}low high)", n, q);
    let plus = format!("(plus_{} {}low high)", n, q);
    for (limit, beyond, at) in [(">=", "<", &minus), ("<=", ">", &plus)] {
        let fact = format!("(or ({limit} {one} 0) (and {} ({beyond} {} 0)))", inside(at), part(&q, at));
        say(&q_params, &[&one], fact);
    }
    let single = format!("(=> (= high (+ low 1)) (= {} {}))", one, part(&q, "low"));
    say(&q_params, &[&one], format!("(and (=> (<= high low) (= {} 0)) {})", one, single));
    if shape.counts {
        say(&q_params, &[&one], format!("(or (<= {one} 0) (<= {one} (- high low)))"));
    }
    for read in shape.reads('q', "at") {
        text.push_str(&format!(
            "(assert (forall ({q_params}{ends} (at Int)) (! (=> {} (or (<= {} {one}) (and {} (< {} 0)))) :pattern ({one} {read}))))\n",
            inside("at"),
            part(&q, "at"),
            inside(&minus),
            part(&q, &minus),
        ));
    }
    let mut say = |fact: String| {
        text.push_str(&format!(
            "(assert (forall ({q_params}{p_params}{ends}) (! {fact} :pattern ({one} {other}))))\n"
        ));
    };
    let witness = |name: &str| format!("({}_{} {}{}low high)", name, n, q, p);
    let (more, first, second) = (witness("more"), witness("first"), witness("second"));
    say(format!("(or (<= {one} {other}) (and {} (> {} {})))", inside(&more), part(&q, &more), part(&p, &more)));
    let same = |at: &str| format!("(= {} {})", part(&q, at), part(&p, at));
    let reads: String = shape.reads('q', "at").into_iter().chain(shape.reads('p', "at")).map(|read| format!(" :pattern ({})", read)).collect();
    // Without a list there is nothing that brings an item to mind.
    let every = |except: &str| match reads.is_empty() {
        true => "true".to_string(),
        false => format!("(forall ((at Int)) (! (=> (and {}{}) {}){}))", inside("at"), except, same("at"), reads),
    };
    say(format!(
        "(or (and (= {one} {other}) {}) (and {} (= (- {one} {other}) (- {} {})) {}) (and (<= low {first}) (< {first} {second}) (< {second} high) (not {}) (not {})))",
        every(""),
        inside(&first),
        part(&q, &first),
        part(&p, &first),
        every(&format!(" (not (= at {}))", first)),
        same(&first),
        same(&second),
    ));
    text
}

/// A sum isn't more than one of another kind, unless some item is. It is also what makes two ways
/// to write the same one equal.
fn facts_of_two(shapes: &[Shape], a: usize, b: usize) -> String {
    let (one, two) = (&shapes[a], &shapes[b]);
    let (q, p) = (one.names('q'), two.names('p'));
    let (left, right) = (format!("(run_{} {}low high)", a, q), format!("(run_{} {}low high)", b, p));
    let place = format!("(over_{}_{} {}{}low high)", a, b, q, p);
    format!(
        "(declare-fun over_{a}_{b} ({}{}Int Int) Int)\n(assert (forall ({}{}(low Int) (high Int)) (! (or (<= {left} {right}) (and {} (> (part_{a} {q}{place}) (part_{b} {p}{place})))) :pattern ({left} {right}))))\n",
        one.sorts(),
        two.sorts(),
        one.params('q'),
        two.params('p'),
        within("low", &place, "high"),
    )
}

/// What is true of the sums of a part of a list: they start with one item, two in a row are
/// one, and it doesn't matter where the same items are.
fn facts_of_pieces(n: usize, shape: &Shape, cuts: bool) -> String {
    let (q, p) = (shape.names('q'), shape.names('p'));
    let (q_params, p_params) = (shape.params('q'), shape.params('p'));
    let sorts = shape.sorts();
    let run = |args: &str, low: &str, high: &str| format!("(run_{} {}{} {})", n, args, low, high);
    let one = run(&q, "low", "high");
    let mut text = format!("(declare-fun moved_{} ({}{}Int Int Int Int) Int)\n", n, sorts, sorts);
    let mut say = |params: &str, pattern: &str, fact: String| {
        text.push_str(&format!(
            "(assert (forall ({q_params}{params}(low Int) (high Int)) (! {fact} :pattern ({pattern}))))\n"
        ));
    };
    let first = format!("(+ (part_{} {}low) {})", n, q, run(&q, "(+ low 1)", "high"));
    say("", &format!("(sum_{} {}low high)", n, q), format!("(= {one} (ite (<= high low) 0 {first}))"));
    let (left, right) = (run(&q, "low", "cut"), run(&q, "cut", "high"));
    let split = format!("(=> (<= low cut high) (= {one} (+ {left} {right})))");
    say("(cut Int) ", &format!("{} {}", left, right), split.clone());
    if cuts {
        say("(cut Int) ", &format!("{} (cut_ cut)", one), split);
    }
    let other = run(&p, "from", "to");
    let place = format!("(moved_{} {}{}low high from to)", n, q, p);
    let differ = format!(
        "(not (= (part_{n} {q}(+ low {place})) (part_{n} {p}(+ from {place}))))"
    );
    say(
        &format!("{}(from Int) (to Int) ", p_params),
        &format!("{} {}", one, other),
        format!(
            "(or (= low from) (not (= (- high low) (- to from))) (= {one} {other}) (and {} {differ}))",
            within("0", &place, "(- high low)")
        ),
    );
    text
}

/// The order of the items doesn't matter, if a sum uses nothing but them.
fn facts_of_sorted(n: usize, shape: &Shape, formulas: [&str; 2]) -> String {
    let mut text = String::new();
    let read = |i: usize| format!("(select (items q{}) q0)", i);
    let lists: Vec<usize> = (1..=shape.args.len()).filter(|i| shape.part.contains(&read(*i))).collect();
    let [list] = lists[..] else { return text };
    let rest = shape.part.replace(&read(list), "");
    let uses = |name: &str| rest.split([' ', '(', ')']).any(|word| word == name);
    if uses("q0") || uses(&format!("q{}", list)) {
        return text;
    }
    let ty = sort(shape.args[list - 1]);
    let (params, names) = (shape.params('q'), shape.names('q'));
    let mut done: Vec<String> = Vec::new();
    for formula in formulas {
        for (at, _) in formula.match_indices(&format!("(|sort {}", ty)) {
            let function = formula[at + 1..].split('|').nth(1).unwrap_or("");
            // The type of another list can start in the same way.
            let field = function.strip_prefix("sort ").and_then(|name| name.strip_prefix(&ty));
            if !field.is_some_and(|field| field.is_empty() || field.starts_with(' ')) || done.iter().any(|other| other == function) {
                continue;
            }
            done.push(function.to_string());
            let (from, sorted) = (format!("q{}", list), format!("(|{}| q{})", function, list));
            let one = format!("(run_{} {}0 high)", n, names);
            let other = format!("(run_{} {}0 high)", n, names.replace(&format!("{} ", from), &format!("{} ", sorted)));
            for pattern in [other.clone(), format!("{} {}", one, sorted)] {
                text.push_str(&format!(
                    "(assert (forall ({params}(high Int)) (! (=> (= high (size {from})) (= {one} {other})) :pattern ({pattern}))))\n"
                ));
            }
        }
    }
    text
}

/// Whether a script says anything of sums.
pub fn has(script: &str) -> bool {
    script.contains(START)
}

/// The same question about sums of `most` items at the most, written out one by one. `None` if
/// it has none, or if there is no way to say how long they are.
pub fn short(script: &str, goal: &str, most: usize) -> Option<String> {
    let (before, after) = script.split_once(START)?;
    // What it says of them is at the start and at the end.
    let middle = after.split_once(END)?.1;
    let middle = middle.split_once(START).map_or(middle, |(middle, _)| middle);
    let rest = [before, middle, goal];
    SHAPES.with(|shapes| {
        let shapes = shapes.borrow();
        let used = used(&shapes, &rest);
        // Some say how many items they have, and it may be more.
        let lengths = rest.iter().flat_map(|formula| calls_in(formula, &used)).filter_map(|(_, args)| {
            let number = |arg: &str| Term::new(arg, Type::Int).number();
            usize::try_from(number(args[args.len() - 1])? - number(args[args.len() - 2])?).ok()
        });
        let most = lengths.filter(|length| *length <= WRITTEN).fold(most, usize::max);
        let mut sums = String::new();
        let mut limits = String::new();
        for &n in &used {
            let shape = &shapes[n];
            sums.push_str(&shape.declare_part(n));
            let (params, names) = (shape.params('q'), shape.names('q'));
            let places = |each: &dyn Fn(&str) -> String| -> String {
                let each = |i| {
                    let at = format!("(+ low {})", i);
                    format!(" {}", each(&at).replace("AT", &at))
                };
                (0..most).map(each).collect()
            };
            let items = places(&|at| format!("(ite (< {at} high) (part_{n} {names}{at}) 0)"));
            sums.push_str(&format!("(define-fun sum_{n} ({params}(low Int) (high Int)) Int (+ 0{items}))\n"));
            // The sums inside each item have to be short too.
            let inner = calls_in(&shape.part, &used).into_iter().map(|(n, args)| format!(" (short_{} {})", n, args.join(" ")));
            sums.push_str(&format!("(define-fun part_short_{n} ({params}(q0 Int)) Bool (and true{}))\n", inner.collect::<String>()));
            let items = places(&|at| format!("(or (<= high {at}) (part_short_{n} {names}{at}))"));
            sums.push_str(&format!("(define-fun short_{n} ({params}(low Int) (high Int)) Bool (and (<= (- high low) {most}){items}))\n"));
        }
        for formula in rest {
            for (n, args) in calls_in(formula, &used) {
                let bound = args.iter().any(|arg| texts::has_bound(arg));
                let ends = &args[args.len() - 2..];
                if !bound {
                    limits.push_str(&format!("(assert (short_{} {}))\n", n, args.join(" ")));
                } else if !ends.iter().any(|end| texts::has_bound(end)) && calls_in(&shapes[n].part, &used).is_empty() {
                    limits.push_str(&format!("(assert (<= (- {} {}) {}))\n", ends[1], ends[0], most));
                } else {
                    return None;
                }
            }
        }
        Some(format!("{}{}{}{}", rest[0], sums, rest[1], limits))
    })
}

/// Every sum in a formula, once each: its kind, and what it is about.
fn calls_in<'a>(formula: &'a str, used: &[usize]) -> Vec<(usize, Vec<&'a str>)> {
    let calls = used.iter().flat_map(|&n| {
        let mut found = Vec::new();
        texts::calls_to(formula, &format!("sum_{}", n), &mut found);
        found.into_iter().map(move |args| (n, args))
    });
    calls.collect()
}

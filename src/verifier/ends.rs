//! Whether every `while` ends (D37).
//!
//! A loop ends if some number goes down every turn and can't go below zero. The
//! numbers to try come from its condition and its invariants. When none is enough
//! by itself, several can be: the ones that never go up settle every turn where
//! one of them goes down, and the rest only have to settle the others.

use super::*;

/// How many times to look at what the numbers found so far leave.
const ROUNDS: usize = 3;

/// Something to try: an `Int`, or a `Bool` that counts as 1 or 0.
pub struct Number {
    pub value: Expr,
    is_int: bool,
    /// Whether it comes from the condition, and not from an invariant.
    in_condition: bool,
}

/// The numbers to try for a loop, first the ones of its condition. `is_int` says whether
/// an expression that can be in a clause is an `Int`.
pub fn numbers(condition: &Expr, invariants: &[Expr], is_int: &dyn Fn(&Expr) -> bool) -> Vec<Number> {
    let mut found = Found { all: Vec::new(), is_int };
    found.look(condition, true, true);
    invariants.iter().for_each(|clause| found.look(clause, true, false));
    found.all
}

struct Found<'a> {
    all: Vec<Number>,
    is_int: &'a dyn Fn(&Expr) -> bool,
}

impl Found<'_> {
    /// Look in something that is true while the loop goes on, or false if `yes` is false.
    fn look(&mut self, clause: &Expr, yes: bool, condition: bool) {
        match &clause.kind {
            ExprKind::Grouping(inner) => self.look(inner, yes, condition),
            ExprKind::Unary { op: UnaryOp::Not, right } => self.look(right, !yes, condition),
            // Of `a or b` only one is true, but the other may hold all the same.
            ExprKind::Logical { left, op, right } if condition || (*op == LogicalOp::And) == yes => {
                self.look(left, yes, condition);
                self.look(right, yes, condition);
            }
            ExprKind::Binary { left, op, right } if is_order(*op) && self.are_ints(left, right) => {
                let left_is_less = matches!(op, BinaryOp::Less | BinaryOp::LessEqual) == yes;
                let up_to_a_number = matches!(right.bare().kind, ExprKind::Int(_));
                match op {
                    // It can be on either side: `n != 0` and `i != n`.
                    BinaryOp::NotEqual if up_to_a_number => {
                        self.add(distance(left, right), true, condition);
                        self.add(distance(right, left), true, condition);
                    }
                    BinaryOp::NotEqual => {
                        self.add(distance(right, left), true, condition);
                        self.add(distance(left, right), true, condition);
                    }
                    _ if left_is_less => self.add(distance(right, left), true, condition),
                    _ => self.add(distance(left, right), true, condition),
                }
                if condition {
                    self.items(left);
                    self.items(right);
                    self.add(left.bare().clone(), true, true);
                    self.add(right.bare().clone(), true, true);
                }
            }
            _ if condition => {
                self.items(clause);
                if is_simple(clause) {
                    let not = || ExprKind::Unary { op: UnaryOp::Not, right: Box::new(clause.clone()) };
                    self.add(if yes { clause.clone() } else { made(clause, not()) }, false, true);
                }
            }
            _ => {}
        }
    }

    fn are_ints(&self, left: &Expr, right: &Expr) -> bool {
        [left, right].iter().all(|side| is_simple(side) && (self.is_int)(side))
    }

    fn add(&mut self, value: Expr, is_int: bool, in_condition: bool) {
        let fixed = matches!(value.kind, ExprKind::Int(_) | ExprKind::Bool(_));
        if !fixed && !self.all.iter().any(|other| contract::text(&other.value) == contract::text(&value)) {
            self.all.push(Number { value, is_int, in_condition });
        }
    }

    /// What is left of each list that an expression looks at, and what is before.
    fn items(&mut self, expr: &Expr) {
        if let ExprKind::Index { list, index } = &expr.kind
            && self.are_ints(index, index)
            && is_simple(list)
        {
            let len = made(list, ExprKind::Call { name: "len".to_string(), args: vec![list.bare().clone()] });
            self.add(distance(&len, index), true, true);
            self.add(index.bare().clone(), true, true);
        }
        contract::parts(expr).into_iter().flatten().for_each(|part| self.items(part));
    }
}

fn is_order(op: BinaryOp) -> bool {
    use BinaryOp::*;
    matches!(op, Less | LessEqual | Greater | GreaterEqual | NotEqual)
}

/// Whether it can be in a clause, and means the same at the end of a turn: a `T?` that
/// isn't `nil` when the turn starts can be then.
fn is_simple(expr: &Expr) -> bool {
    !matches!(expr.change.get(), Change::Sure(_))
        && contract::parts(expr).is_some_and(|parts| parts.into_iter().all(is_simple))
}

fn made(from: &Expr, kind: ExprKind) -> Expr {
    Expr::new(kind, from.span)
}

/// `most - least`, without what isn't needed.
fn distance(most: &Expr, least: &Expr) -> Expr {
    let least = match &least.bare().kind {
        ExprKind::Int(0) => return most.bare().clone(),
        ExprKind::Binary { op: BinaryOp::Add | BinaryOp::Sub, .. } => {
            made(least, ExprKind::Grouping(Box::new(least.bare().clone())))
        }
        _ => least.bare().clone(),
    };
    made(most, ExprKind::Binary { left: Box::new(most.bare().clone()), op: BinaryOp::Sub, right: Box::new(least) })
}

/// A number, or a `Bool` as 1 or 0.
pub fn as_int(value: &Term) -> Term {
    match value.ty {
        Type::Bool => Term::new(format!("(ite {} 1 0)", value.smt), Type::Int),
        _ => value.clone(),
    }
}

/// A `while` that must end.
pub struct Ending {
    pub span: Span,
    pub numbers: Vec<Number>,
    /// Each number when a turn starts.
    pub before: Vec<String>,
    /// Every way in which a turn can end for another one to start.
    pub turns: Vec<Turn>,
}

pub struct Turn {
    /// The line where it ends.
    pub line: usize,
    /// All that is known there.
    pub script: String,
    /// Each number then.
    pub after: Vec<String>,
}

impl Ending {
    /// How a number compares in a turn with what it was: "<" if it goes down.
    fn compares(&self, turn: &Turn, n: usize, how: &str) -> String {
        format!("({} {} {})", how, turn.after[n], self.before[n])
    }

    fn not_below_zero(&self, n: usize) -> String {
        format!("(<= 0 {})", self.before[n])
    }

    /// Whether a turn leaves all these numbers as they were.
    fn same(&self, turn: &Turn, numbers: &[usize]) -> String {
        numbers.iter().fold("true".to_string(), |all, &n| and(&all, &self.compares(turn, n, "=")))
    }

    /// Ask something about each number in every turn, all the turns of one together.
    fn each(&self, numbers: &[usize], goal: impl Fn(&Turn, usize) -> String) -> Vec<Question> {
        let of = |n: usize| self.turns.iter().map(move |turn| (turn, n));
        numbers.iter().flat_map(|&n| of(n)).map(|(turn, n)| question(turn, goal(turn, n))).collect()
    }

    /// The error, once it is known in which turns each number goes down.
    fn error(&self, down: &[bool]) -> Diagnostic {
        let turns = self.turns.len();
        // Easier to understand with a number of the condition, and with the first of the
        // ones that go down in more turns.
        let counts = down.chunks(turns).map(|down| down.iter().filter(|down| **down).count());
        let best = (self.numbers.iter().zip(down.chunks(turns)).zip(counts))
            .filter(|((number, _), _)| number.is_int && number.in_condition)
            .rev()
            .max_by_key(|(_, count)| *count);
        let limit = "use a `for` with a limit and a `break`: `for _ in 0..limit { ... }`";
        let help = match best {
            Some(((number, _), count)) if count == turns => format!(
                "`{}` goes down every turn, but it may go below zero: if it can't, say so in an `invariant`; if it can, {limit}",
                contract::text(&number.value)
            ),
            Some(((number, down), count)) => {
                let at = down.iter().position(|down| !down).expect("it doesn't go down in every turn");
                let turn = match count {
                    0 => "each turn".to_string(),
                    _ => format!("in a turn that ends on line {}", self.turns[at].line),
                };
                format!(
                    "`{}` may not go down {turn}: if it does, say why in an `invariant`; if not, {limit}",
                    contract::text(&number.value)
                )
            }
            None => format!(
                "no number of its condition goes down each turn: say one in an `invariant`, such as `left >= 0`, or {limit}"
            ),
        };
        Diagnostic::new(Code::E411, self.span, "Can't prove that this loop ends").with_help(help)
    }
}

fn question(turn: &Turn, goal: String) -> Question {
    let models = !super::sums::has(&turn.script);
    Question { script: turn.script.clone(), goal, effort: solver::EFFORT / 20, models, values: Vec::new() }
}

/// Ask some questions about each loop, all at the same time, and say which are proven.
fn ask(loops: &[&Ending], questions: impl Fn(usize, &Ending) -> Vec<Question>) -> Result<Vec<Vec<bool>>, String> {
    let questions: Vec<Vec<Question>> = loops.iter().enumerate().map(|(i, ending)| questions(i, ending)).collect();
    let mut answers = solver::ask(&questions.concat())?.into_iter().map(|answer| matches!(answer, Answer::Proven));
    Ok(questions.iter().map(|asked| answers.by_ref().take(asked.len()).collect()).collect())
}

/// An error for each loop that can't be proven to end.
pub fn errors(endings: &[Ending]) -> Result<Vec<Diagnostic>, String> {
    let all = |ending: &Ending| (0..ending.numbers.len()).collect::<Vec<usize>>();

    // Most loops have a number that goes down in every turn.
    let mut left: Vec<&Ending> = endings.iter().filter(|ending| !ending.turns.is_empty()).collect();
    let down = ask(&left, |_, ending| {
        ending.each(&all(ending), |turn, n| and(&ending.not_below_zero(n), &ending.compares(turn, n, "<")))
    })?;
    let mut down = down.iter();
    left.retain(|ending| {
        let down = down.next().expect("one for each loop");
        !down.chunks(ending.turns.len()).any(|turns| turns.iter().all(|down| *down))
    });

    // If not, the ones that never go up settle the turns where one of them goes down. The
    // turns that leave them as they were are for the others.
    let mut settled: Vec<Vec<usize>> = vec![Vec::new(); left.len()];
    for _ in 0..ROUNDS {
        let others = |i: usize| all(left[i]).into_iter().filter(|n| !settled[i].contains(n)).collect::<Vec<usize>>();
        let never_up = ask(&left, |i, ending| {
            ending.each(&others(i), |turn, n| {
                let holds = and(&ending.not_below_zero(n), &ending.compares(turn, n, "<="));
                format!("(=> {} {})", ending.same(turn, &settled[i]), holds)
            })
        })?;
        let more: Vec<Vec<usize>> = (0..left.len())
            .map(|i| {
                let turns = never_up[i].chunks(left[i].turns.len());
                others(i).into_iter().zip(turns).filter(|(_, turns)| turns.iter().all(|fine| *fine)).map(|(n, _)| n).collect()
            })
            .collect();
        settled.iter_mut().zip(&more).for_each(|(settled, more)| settled.extend(more));

        let ends = ask(&left, |i, ending| {
            ending.turns.iter().map(|turn| question(turn, not(&ending.same(turn, &settled[i])))).collect()
        })?;
        // One that has found nothing new won't find it later either.
        let keep: Vec<bool> = ends.iter().map(|turns| !turns.iter().all(|fine| *fine)).collect();
        let mut kept = keep.iter();
        left.retain(|_| *kept.next().expect("one for each loop"));
        let mut kept = keep.iter();
        settled.retain(|_| *kept.next().expect("one for each loop"));
        if more.iter().all(Vec::is_empty) {
            break;
        }
    }

    let down = ask(&left, |_, ending| ending.each(&all(ending), |turn, n| ending.compares(turn, n, "<")))?;
    Ok(left.iter().zip(&down).map(|(ending, down)| ending.error(down)).collect())
}

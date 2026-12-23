//! Tests of the verifier (D20). They need `z3`.
//!
//! The last one doubts the verifier itself: it writes random programs and
//! compares each verdict with what the interpreter does for every input.

use crate::diagnostic::{Code, Diagnostic};
use crate::interpreter::Interpreter;
use crate::verifier::{self, Failure};

fn verify(source: &str) -> Vec<Diagnostic> {
    let items = match crate::compile(source, &Interpreter::new()) {
        Ok(items) => items,
        Err(e) => panic!("doesn't check: {}\n{}", e[0].message, source),
    };
    match verifier::verify(&items) {
        Ok(()) => Vec::new(),
        Err(Failure::Program(diagnostics)) => diagnostics,
        Err(Failure::Tool(message)) => panic!("{}\n{}", message, source),
    }
}

#[track_caller]
fn proves(source: &str) {
    let found = verify(source);
    if let Some(error) = found.first() {
        panic!("{:?} {}\n{}", error.code, error.message, source);
    }
}

/// The program must be rejected with exactly this error.
#[track_caller]
fn rejects(source: &str, code: Code, line: usize) -> String {
    let found = verify(source);
    let got: Vec<_> = found.iter().map(|d| (d.code, d.span.start.line)).collect();
    assert_eq!(got, [(code, line)], "{}", source);
    found[0].message.clone()
}

/// A program that proves, and broken versions of it that must not: each one
/// replaces some text and names the error it must give.
#[track_caller]
fn proves_unless(source: &str, broken: &[(&str, &str, Code, usize)]) {
    proves(source);
    for (from, to, code, line) in broken {
        assert_eq!(source.matches(from).count(), 1, "`{}` must appear once", from);
        rejects(&source.replace(from, to), *code, *line);
    }
}

#[test]
fn branches_and_early_returns() {
    proves_unless(
        "\
fn clamp(x: Int, lo: Int, hi: Int) -> Int
  requires lo <= hi
  ensures lo <= result and result <= hi
  ensures result == x or x < lo or x > hi
{
  if x < lo { return lo }
  if x > hi { hi } else { x }
}
print clamp(42, 0, 10)
",
        &[
            ("x < lo {", "x <= hi {", Code::E404, 4),
            ("{ hi } else", "{ x } else", Code::E404, 3),
            ("lo <= hi", "lo <= hi + 1", Code::E404, 3),
            ("(42, 0, 10)", "(42, 11, 10)", Code::E403, 9),
        ],
    );
}

#[test]
fn a_call_is_seen_through_its_contract() {
    proves_unless(
        "\
fn abs(x: Int) -> Int
  ensures result >= 0
  ensures result == x or result == -x
{
  if x < 0 { -x } else { x }
}
fn use_it(y: Int) -> Int
  ensures result >= y
{
  abs(y)
}
",
        // The body still does the right thing; its contract no longer says so.
        &[("ensures result >= 0", "ensures true", Code::E404, 8)],
    );
}

#[test]
fn recursion_uses_its_own_contract() {
    proves_unless(
        "\
fn sum(n: Int) -> Int
  requires n >= 0
  ensures result == n * (n + 1) // 2
{
  if n == 0 { 0 } else { n + sum(n - 1) }
}
",
        &[
            ("n == 0", "n <= 1", Code::E404, 3),
            ("n + sum(n - 1)", "sum(n - 1)", Code::E404, 3),
            ("{ 0 }", "{ 1 }", Code::E404, 3),
        ],
    );
}

#[test]
fn loops_are_seen_through_their_invariant() {
    proves_unless(
        "\
fn sum(n: Int) -> Int
  requires n >= 0
  ensures result == n * (n + 1) // 2
{
  var i = 0
  var total = 0
  while i < n
    invariant i <= n
    invariant total == i * (i + 1) // 2
  {
    i = i + 1
    total = total + i
  }
  total
}
",
        &[
            ("invariant i <= n", "invariant true", Code::E404, 3),
            // Each error points at the clause that fails.
            ("total = 0", "total = 1", Code::E406, 9),
            ("i < n", "i <= n", Code::E406, 8),
            ("total + i", "total + n", Code::E406, 9),
            ("total\n}", "total + 1\n}", Code::E404, 3),
        ],
    );
}

#[test]
fn break_and_continue() {
    proves_unless(
        "\
fn f(n: Int) -> Int
  ensures result == 10 or result == n
{
  var i = 0
  while true invariant i <= 10 {
    if i == 10 { break }
    if i == n { return n }
    i = i + 1
    if i == 5 { continue }
    if i == n { break }
  }
  i
}
",
        &[
            ("i == 10 {", "i == 11 {", Code::E406, 5),
            ("{ continue }", "{\n i = 20\n continue }", Code::E406, 5),
            ("{ return n }", "{ return 3 }", Code::E404, 2),
            ("if i == n { break }", "if i == 7 { break }", Code::E404, 2),
        ],
    );
}

#[test]
fn an_assert_is_proven_and_then_used() {
    proves_unless(
        "\
fn f(x: Int) -> Int
  requires x > 2
  ensures result > 4
{
  let y = x * x
  assert y > 8
  y - 4
}
",
        &[("y > 8", "y > 9", Code::E407, 6), ("y - 4", "y - 5", Code::E404, 3)],
    );
}

#[test]
fn passing_a_runtime_check_is_a_fact() {
    // Getting past `//` means `b` isn't zero; past `x + 1`, no overflow.
    proves("fn f(a: Int, b: Int)\n{\n  let q = a // b\n  assert b != 0\n}");
    proves("fn f(x: Int)\n{\n  let y = x + 1\n  assert x < 9223372036854775807\n}");
    rejects("fn f(x: Int)\n{\n  assert x < 9223372036854775807\n}", Code::E407, 3);
    // In a clause, it must be proven.
    rejects("fn f(a: Int, b: Int)\n{\n  assert a // b == a // b\n}", Code::E407, 3);
    proves("fn f(a: Int, b: Int)\n{\n  assert b == 0 or a // b == a // b\n}");
}

#[test]
fn division_rounds_down() {
    proves("assert 7 // -2 == -4\nassert -7 // -2 == 3\nassert -7 // 2 == -4\nassert 7 // 2 == 3\nlet a = -7\nlet b = -2\nassert a // b == 3");
    rejects("assert 7 // -2 == -3", Code::E407, 1);
}

#[test]
fn floats_are_floats() {
    rejects("assert 0.1 + 0.2 == 0.3", Code::E407, 1);
    proves("assert 0.1 + 0.2 != 0.3\nassert 1 / 2 == 0.5\nassert 7.5 // 2 == 3.0\nassert -7.5 // 2 == -4.0");
    // NaN can't be ordered, so a clause that orders one doesn't hold.
    let nan = "fn f(x: Float) -> Float\n  ensures result <= result\n{\n  x\n}";
    assert!(rejects(nan, Code::E404, 2).contains("result = NaN"));
    proves(&nan.replace("{\n  x", "{\n  assert x != x or x <= x\n  if x > 0.0 { x } else { x }"));
}

#[test]
fn strings() {
    proves("fn f(s: String) -> String\n  requires s != \"\"\n  ensures result != \"a\"\n{\n  \"a\" + s\n}\nprint f(\"\\\"\\\\é\\n\")");
    assert!(rejects("fn f(s: String)\n{\n  assert s != \"\\\"é\\n\"\n}", Code::E407, 3).contains("(s = \"\\\"é\\n\")"));
    // Characters that Z3 doesn't have, and text that looks like its escapes.
    proves("assert \"\u{10ffff}\" != \"\u{10fffe}\"\nassert \"\u{10ffff}\" != \"\\\\u{10ffff}\"\nassert \"\\\\u{41}\" != \"A\"");
}

#[test]
fn scopes_and_shadowing() {
    proves("let x = 1\n{\n  let x = 2\n  assert x == 2\n}\nassert x == 1");
    proves("var x = 1\nif true { x = 2 } else { x = 3 }\nassert x == 2");
    proves("var x = 1\nvar i = 0\nwhile i < 3 {\n  let x = 5\n  i = i + 1\n  assert x == 5\n}\nassert x == 1");
    // Whichever side of `and` runs, its assignments count.
    proves("fn f(c: Bool)\n{\n  var x = 1\n  let d = c and {\n    x = 2\n    true\n  }\n  assert x == 1 and not d or x == 2 and d and c\n}");
}

#[test]
fn a_counterexample_shows_the_values_and_the_parameters() {
    let source = "fn div(a: Int, b: Int) -> Int\n  requires b != 0\n{\n  a // b\n}\nfn f(x: Int) -> Int\n{\n  div(1, x - 3)\n}";
    assert_eq!(
        rejects(source, Code::E403, 8),
        "This call can break `requires b != 0` of 'div' (b = 0) when x = 3"
    );
}

#[test]
fn giving_up_is_not_a_counterexample() {
    let source = "fn f(a: Int, b: Int, c: Int)\n  requires a > 1 and b > 1 and c > 1\n{\n  assert a * a * a + b * b * b != c * c * c\n}";
    assert!(rejects(source, Code::E408, 4).starts_with("Can't prove `a * a * a"));
}

// --- Random programs ---

/// A small pseudo-random generator, so a failure can be repeated.
pub struct Random(u64);

/// A number from the environment, to run more random programs than usual.
pub fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

impl Random {
    pub fn new(seed: u64) -> Self {
        Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }

    pub fn pick<'a>(&mut self, options: &[&'a str]) -> &'a str {
        options[self.below(options.len() as u64) as usize]
    }

    fn int(&mut self, names: &[&str], depth: u32) -> String {
        if depth == 0 || self.below(4) == 0 {
            return match self.below(3) {
                0 => self.pick(&["0", "1", "2", "3", "-1", "-2"]).to_string(),
                _ => self.pick(names).to_string(),
            };
        }
        let left = self.int(names, depth - 1);
        match self.below(8) {
            0 => format!("({} // {})", left, self.int(names, 0)),
            1 => format!("({} * {})", left, self.pick(&["2", "3", "-1", "a"])),
            2..=4 => format!("({} - {})", left, self.int(names, depth - 1)),
            _ => format!("({} + {})", left, self.int(names, depth - 1)),
        }
    }

    fn bool(&mut self, names: &[&str], depth: u32) -> String {
        if depth == 0 || self.below(3) > 0 {
            let op = self.pick(&["<", "<=", ">", ">=", "==", "!="]);
            return format!("{} {} {}", self.int(names, 1), op, self.int(names, 1));
        }
        let left = self.bool(names, depth - 1);
        match self.below(4) {
            0 => format!("not ({})", left),
            1 => format!("({} and {})", left, self.bool(names, depth - 1)),
            _ => format!("({} or {})", left, self.bool(names, depth - 1)),
        }
    }

    /// A clause likely enough to be true that some get proven.
    fn clause(&mut self, names: &[&str]) -> String {
        let bound = self.below(30);
        let name = names[names.len() - 1];
        match self.below(4) {
            0 => format!("{} <= {}", name, bound),
            1 => format!("{} >= -{}", name, bound),
            2 => format!("{} != {} or {}", name, self.int(names, 1), self.bool(names, 0)),
            _ => self.bool(names, 1),
        }
    }

    /// Items that may change `x` and `y`. `turn` is inside a loop.
    fn items(&mut self, names: &[&str], depth: u32, calls: bool, turn: bool) -> String {
        let mut out = String::new();
        for _ in 0..1 + self.below(3) {
            let var = self.pick(&["x", "y"]);
            let item = match self.below(if depth == 0 { 6 } else { 12 }) {
                0..=2 => format!("{} = {}", var, self.int(names, 2)),
                3 => format!("assert {}", self.clause(names)),
                4 if turn => {
                    let jump = self.pick(&["break", "continue", "return x"]);
                    format!("if {} {{ {} }}", self.bool(names, 1), jump)
                }
                4 => format!("if {} {{ return {} }}", self.bool(names, 1), self.int(names, 1)),
                5 if calls => format!("{} = g({})", var, self.int(names, 1)),
                5 => format!("{} = if {} {{ x }} else {{ y }}", var, self.bool(names, 1)),
                6 => format!(
                    "{} = if {} and {{\n{}{}\n}} {{ x }} else {{ {} }}",
                    var,
                    self.bool(names, 0),
                    self.items(names, 0, calls, turn),
                    self.bool(names, 0),
                    self.int(names, 1)
                ),
                7 | 8 => format!(
                    "if {} {{\n{}}} else {{\n{}}}",
                    self.bool(names, 1),
                    self.items(names, depth - 1, calls, turn),
                    self.items(names, depth - 1, calls, turn)
                ),
                9 => format!("{{\nlet a = {}\n{}}}", self.int(names, 1), self.items(names, depth - 1, calls, turn)),
                // Loops always end: nothing else assigns their counter.
                _ => {
                    let i = format!("i{}", depth);
                    let mut inner = names.to_vec();
                    inner.insert(0, &i);
                    let end = self.below(4);
                    let invariant = match self.below(4) {
                        0 => String::new(),
                        1 => format!(" invariant 0 <= {} and {} <= {}", i, i, end),
                        2 => format!(" invariant {}", self.clause(&inner)),
                        _ => format!("\ninvariant {}\ninvariant {}\n", self.clause(&inner), self.clause(&inner)),
                    };
                    let (condition, stop) = match self.below(3) {
                        0 => ("true".to_string(), format!("if {} >= {} {{ break }}\n", i, end)),
                        _ => (format!("{} < {}", i, end), String::new()),
                    };
                    format!(
                        "{{\nvar {i} = 0\nwhile {condition}{invariant} {{\n{stop}{i} = {i} + 1\n{}}}\n}}",
                        self.items(&inner, depth - 1, calls, true)
                    )
                }
            };
            out.push_str(&item);
            out.push('\n');
        }
        out
    }

    fn program(&mut self) -> String {
        let calls = self.below(3) == 0;
        let mut out = String::new();
        if calls {
            out.push_str(&format!(
                "fn g(a: Int) -> Int\n  requires {}\n  ensures {}\n{{\n  {}\n}}\n",
                self.clause(&["a"]),
                self.clause(&["a", "result"]),
                self.int(&["a"], 2)
            ));
        }
        out.push_str("fn f(a: Int, b: Int) -> Int\n  requires -3 <= a and a <= 3 and -3 <= b and b <= 3\n");
        for _ in 0..1 + self.below(2) {
            out.push_str(&format!("  ensures {}\n", self.clause(&["a", "b", "result"])));
        }
        out.push_str(&format!(
            "{{\nvar x = {}\nvar y = b\n{}x\n}}\n",
            self.int(&["a", "b"], 1),
            self.items(&["a", "b", "x", "y"], 2, calls, false)
        ));
        out
    }
}

/// The contract errors that running `f` gives over every input it accepts.
/// `g` alone isn't tried: its inputs have no bounds.
fn broken_when_run(source: &str) -> Vec<(Code, i64, i64)> {
    let mut interpreter = Interpreter::capturing();
    assert!(crate::run(source, &mut interpreter).is_ok());
    let mut broken = Vec::new();
    for a in -3..=3 {
        for b in -3..=3 {
            if let Err(errors) = crate::run(&format!("f({}, {})", a, b), &mut interpreter) {
                let code = errors[0].code;
                let line = source.lines().nth(errors[0].span.start.line - 1).unwrap_or("");
                let in_clause = ["requires ", "ensures ", "assert ", "invariant "]
                    .iter()
                    .any(|keyword| line.contains(keyword));
                // Overflow and division by zero stop a verified program too,
                // but never while evaluating a clause.
                if in_clause || !matches!(code, Code::E301 | Code::E302) {
                    broken.push((code, a, b));
                }
            }
        }
    }
    broken
}

/// `AURA_FUZZ=2000 AURA_SEED=7 cargo test random -- --nocapture` runs more.
#[test]
fn random_programs_behave_as_the_verifier_says() {
    let mut random = Random::new(setting("AURA_SEED", 1));
    let (mut proven, mut refuted, mut unknown) = (0, 0, 0);
    for _ in 0..setting("AURA_FUZZ", 60) {
        let source = random.program();
        let found = verify(&source);
        let broken = broken_when_run(&source);
        if found.is_empty() {
            assert!(broken.is_empty(), "proven, but running it gives {:?}:\n{}", broken, source);
            proven += 1;
        } else if found.iter().any(|d| d.code == Code::E408) {
            unknown += 1;
        } else {
            // Without loops or calls, a counterexample must be real.
            if !source.contains("while") && !source.contains("fn g") {
                assert!(!broken.is_empty(), "{}, but it always works:\n{}", found[0].message, source);
            }
            refuted += 1;
        }
    }
    println!("{} proven, {} refuted, {} unknown", proven, refuted, unknown);
    assert!(proven > 0 && refuted > 0);
}

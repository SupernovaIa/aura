//! Tests of the verifier (D20). They need `z3`.
//!
//! The last one doubts the verifier itself: it writes random programs and
//! compares each verdict with what the interpreter does for every input.

use crate::contract;
use crate::diagnostic::{Code, Diagnostic};
use crate::interpreter::Interpreter;
use crate::lexer::Lexer;
use crate::parser::Parser;
use crate::token::Token;
use crate::verifier::{self, Failure};

fn verify(source: &str) -> Vec<Diagnostic> {
    ask(source, false)
}

/// Also about what can stop the program: `aura check --stops`.
fn stops(source: &str) -> Vec<Diagnostic> {
    ask(source, true)
}

fn ask(source: &str, stops: bool) -> Vec<Diagnostic> {
    let items = match crate::compile(source, &Interpreter::new()) {
        Ok(items) => items,
        Err(e) => panic!("doesn't check: {}\n{}", e[0].message, source),
    };
    match verifier::verify(&items, stops) {
        Ok(()) => Vec::new(),
        Err(Failure::Program(diagnostics)) => diagnostics,
        Err(Failure::Tool(message)) => panic!("{}\n{}", message, source),
    }
}

#[track_caller]
fn proves(source: &str) {
    accepted(source, verify(source));
}

#[track_caller]
fn accepted(source: &str, found: Vec<Diagnostic>) {
    if let Some(error) = found.first() {
        panic!("{:?} {}\n{}", error.code, error.message, source);
    }
}

/// The program must be rejected with exactly this error.
#[track_caller]
fn rejects(source: &str, code: Code, line: usize) -> String {
    rejected(source, verify(source), code, line)
}

#[track_caller]
fn rejected(source: &str, found: Vec<Diagnostic>, code: Code, line: usize) -> String {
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

/// The same, about what can stop the program.
#[track_caller]
fn never_stops_unless(source: &str, broken: &[(&str, &str, Code, usize)]) {
    accepted(source, stops(source));
    for (from, to, code, line) in broken {
        assert_eq!(source.matches(from).count(), 1, "`{}` must appear once", from);
        let source = source.replace(from, to);
        rejected(&source, stops(&source), *code, *line);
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

// --- Lists (D23) ---

#[test]
fn the_largest_item() {
    proves_unless(
        "\
fn max(xs: [Int]) -> Int
  requires len(xs) > 0
  ensures forall x in xs: x <= result
  ensures exists x in xs: x == result
{
  var best = xs[0]
  for i, x in xs
    invariant forall k in 0..i: xs[k] <= best
    invariant exists y in xs: y == best
  {
    if x > best { best = x }
  }
  best
}
print max([1, 2])
",
        &[
            ("x > best", "x < best", Code::E406, 8),
            ("= xs[0]", "= xs[0] + 1", Code::E406, 9),
            ("invariant exists y in xs: y == best", "invariant true", Code::E404, 4),
            ("invariant forall k in 0..i: xs[k] <= best", "invariant true", Code::E404, 3),
            ("([1, 2])", "([])", Code::E403, 15),
            ("{ best = x }", "{ break }", Code::E404, 3),
        ],
    );
}

#[test]
fn building_and_changing_a_list() {
    proves_unless(
        "\
fn doubled(xs: [Int]) -> [Int]
  ensures len(result) == len(xs)
  ensures forall i in 0..len(xs): result[i] == xs[i] * 2
{
  var out: [Int] = []
  for i, x in xs
    invariant len(out) == i
    invariant forall k in 0..i: out[k] == xs[k] * 2
  {
    out = out + [x * 2]
  }
  out
}
",
        &[
            ("[x * 2]", "[x * 3]", Code::E406, 8),
            ("[x * 2]", "[x * 2, 0]", Code::E406, 7),
            ("  out\n}", "  out + [0]\n}", Code::E404, 2),
        ],
    );
    proves_unless(
        "\
fn swapped(xs: [Int], i: Int, j: Int) -> [Int]
  requires 0 <= i and i < len(xs) and 0 <= j and j < len(xs)
  ensures len(result) == len(xs)
  ensures result[i] == xs[j] and result[j] == xs[i]
  ensures forall k in 0..len(xs): k == i or k == j or result[k] == xs[k]
{
  var ys = xs
  ys[i] = xs[j]
  ys[j] = xs[i]
  ys
}
",
        &[
            ("ys[i] = xs[j]", "ys[i] = xs[i]", Code::E404, 4),
            ("ys[j] = xs[i]", "ys[j] = ys[i]", Code::E404, 4),
            ("  ys\n}", "  ys + [0]\n}", Code::E404, 3),
        ],
    );
}

#[test]
fn list_facts() {
    // A copy is independent, and changing one item leaves the rest.
    proves("fn f(xs: [Int])\n  requires len(xs) > 2\n{\n  var ys = xs\n  ys[0] = 5\n  assert ys[1] == xs[1] and ys[0] == 5 and len(ys) == len(xs)\n}");
    rejects("fn f(xs: [Int])\n  requires len(xs) > 2\n{\n  var ys = xs\n  ys[0] = 5\n  assert ys == xs\n}", Code::E407, 6);
    // Joining.
    proves("fn f(xs: [Int], ys: [Int])\n{\n  let zs = xs + ys\n  assert len(zs) == len(xs) + len(ys)\n  assert forall i in 0..len(xs): zs[i] == xs[i]\n  assert forall i in 0..len(ys): zs[len(xs) + i] == ys[i]\n  assert xs + [] == xs\n}");
    rejects("fn f(xs: [Int], ys: [Int])\n{\n  assert xs + ys == ys + xs\n}", Code::E407, 3);
    // Lists of every type.
    proves("let g = [[1, 2], [3]]\nassert g[0][1] == 2 and len(g[1]) == 1\nassert g != [[1, 2], [4]]\nassert [\"a\"] + [\"b\"] == [\"a\", \"b\"]\nassert [true] != [false]\nassert [1.5] == [1.5]");
    proves("fn f(g: [[Int]], i: Int)\n  requires len(g) == 2 and len(g[0]) == 3\n{\n  var h = g\n  h[0][1] = 7\n  assert h[0][1] == 7 and h[0][2] == g[0][2] and h[1] == g[1] and len(h[0]) == 3\n}");
    // A NaN isn't equal to itself, also in a list.
    rejects("fn f(xs: [Float])\n{\n  assert xs == xs\n}", Code::E407, 3);
    proves("fn f(xs: [Int])\n{\n  assert xs == xs\n}");
}

#[test]
fn indexes_in_code_and_in_clauses() {
    // Getting past an index means it was in range.
    proves("fn f(xs: [Int], i: Int)\n{\n  let x = xs[i]\n  assert 0 <= i and i < len(xs)\n}");
    proves("fn f(xs: [Int], i: Int)\n{\n  var ys = xs\n  ys[i] = 1\n  assert 0 <= i and i < len(xs)\n}");
    // In a clause, it must be proven, for every item.
    rejects("fn f(xs: [Int], i: Int)\n{\n  assert xs[i] == xs[i]\n}", Code::E407, 3);
    rejects("fn f(xs: [Int])\n{\n  assert forall i in 0..len(xs) + 1: xs[i] == xs[i]\n}", Code::E407, 3);
    rejects("fn f(xs: [Int])\n  requires len(xs) == 2\n{\n  assert exists i in 0..3: xs[i] == xs[0]\n}", Code::E407, 4);
    proves("fn f(xs: [Int])\n{\n  assert forall i in -5..len(xs): i < 0 or xs[i] == xs[i]\n}");
}

#[test]
fn for_positions() {
    // The verifier knows where the position can be, also with no turns.
    proves("fn f(n: Int) -> Int\n  requires n >= 0\n  ensures result == n\n{\n  var c = 0\n  for i in 0..n\n    invariant c == i\n  {\n    c = c + 1\n  }\n  c\n}");
    proves("var last = 7\nfor i in 5..2\n  invariant i == 5\n{ last = i }");
    rejects("fn f(n: Int) -> Int\n  ensures result == n\n{\n  var c = 0\n  for i in 0..n\n    invariant c == i\n  {\n    c = c + 1\n  }\n  c\n}", Code::E404, 2);
    proves("for i in 2..5 { assert 2 <= i and i < 5 }");
    rejects("for i in 2..5 { assert i < 4 }", Code::E407, 1);
    proves("fn f(xs: [Int])\n{\n  for i, x in xs { assert x == xs[i] and i < len(xs) }\n}");
    // The list is read once.
    proves("var xs = [1, 2]\nfor x in xs {\n  xs = [3]\n  assert x == 1 or x == 2\n}");
    rejects("var xs = [1, 2]\nfor i, x in xs {\n  xs = [3]\n  assert x == xs[i]\n}", Code::E407, 4);
    // `continue` goes to the next position.
    proves("var c = 0\nfor i in 0..9\n  invariant c <= i\n{\n  if i == 3 { continue }\n  c = c + 1\n}\nassert c <= 9");
}

#[test]
fn a_loop_forgets_the_lists_it_changes() {
    let source = "var xs = [1, 2]\nfor i in 0..2 { xs[i] = 5 }\nassert xs[0] == 1";
    rejects(source, Code::E407, 3);
    rejects(&source.replace("xs[i] = 5", "xs = xs + [5]"), Code::E407, 3);
    rejects(&source.replace("for i in 0..2 {", "var i = 0\nwhile i < 2 {\n  i = i + 1\n").replace("xs[i]", "xs[0]"), Code::E407, 6);
    rejects("var g = [[1], [2]]\nfor i in 0..2 { g[i][0] = 5 }\nassert g[0] == [1]", Code::E407, 3);
    // Its length too, unless an invariant keeps it.
    rejects("var xs = [1, 2]\nfor i in 0..2 { xs[i] = 5 }\nassert len(xs) == 2", Code::E407, 3);
    proves("var xs = [1, 2]\nfor i in 0..2\n  invariant len(xs) == 2\n{\n  xs[i] = 5\n}\nassert len(xs) == 2");
}

#[test]
fn a_counterexample_with_lists_is_small() {
    let message = rejects("fn f(xs: [Int], i: Int)\n  requires 0 <= i and i < len(xs)\n{\n  assert xs[i] > 0\n}", Code::E407, 4);
    assert!(message.contains("xs = [") && !message.contains("more"), "{}", message);
    let message = rejects("fn f(xs: [[Int]])\n  requires len(xs) == 9\n{\n  assert xs[0] == [1]\n}", Code::E407, 4);
    assert!(message.contains("... 3 more]"), "{}", message);
}

#[test]
fn strings_in_proofs() {
    // Only which ones are equal matters here.
    proves("fn f(a: String, b: String)\n  requires a == \"x\" and b != a\n{\n  assert b != \"x\" and a != \"y\" and \"\" != \"say \\\"hi\\\"\"\n}");
    // Here, what joining does.
    proves("fn f(a: String)\n  requires a == \"x\"\n{\n  assert a + \"y\" == \"xy\" and a + \"\" == a\n}");
    rejects("fn f(a: String, b: String)\n{\n  assert a + b != \"xy\"\n}", Code::E407, 3);
    rejects("fn f(a: String, b: String)\n{\n  assert a + b == b + a\n}", Code::E407, 3);
    proves("fn f(xs: [String], a: String)\n{\n  let ys = xs + [a + \"!\"]\n  assert ys[len(xs)] == a + \"!\"\n}");
    // A counterexample uses the strings in the program, or short ones.
    let message = rejects("fn f(a: String, b: String)\n  requires a != \"a\" and b == \"say \\\"hi\\\"\"\n{\n  assert a == b\n}", Code::E407, 4);
    assert!(message.contains("a = \"b\", b = \"say \\\"hi\\\"\""), "{}", message);
}

#[test]
fn text_functions_in_proofs() {
    proves_unless(
        "\
fn parse(s: String) -> Int
  requires is_int(s)
  ensures result == int(s)
{
  int(s)
}
",
        &[("  int(s)\n}", "  int(s) + 1\n}", Code::E404, 3)],
    );
    // Asking first is enough.
    proves("fn p(s: String)\n  requires is_int(s)\n{}\nfn f(s: String)\n{\n  if is_int(s) { p(s) }\n}");
    rejects("fn p(s: String)\n  requires is_int(s)\n{}\nfn f(s: String)\n{\n  p(s)\n}", Code::E403, 6);
    rejects("fn p(s: String)\n  requires is_int(s)\n{}\nfn f(s: String)\n{\n  if is_float(s) { p(s) }\n}", Code::E403, 6);
    // Getting past a conversion means it worked.
    proves("fn f(s: String)\n{\n  let n = int(s)\n  assert is_int(s) and n == int(s) and n <= 9223372036854775807\n}");
    proves("fn f(x: Float)\n{\n  let n = int(x)\n  assert x < 1e19 and n == int(x)\n}");
    // In a clause, it must be proven.
    rejects("fn f(s: String)\n{\n  assert int(s) == int(s)\n}", Code::E407, 3);
    rejects("fn f(x: Float)\n{\n  assert int(x) == int(x)\n}", Code::E407, 3);
    // What is known of them, in the code and inside a clause.
    proves("fn f(n: Int)\n{\n  let s = str(n)\n  assert is_int(s) and int(s) == n\n}");
    proves("fn f(n: Int)\n{\n  assert is_int(str(n)) and int(str(n)) == n\n}");
    proves("fn f(n: Int, m: Int)\n  requires str(n) == str(m)\n{\n  assert n == m\n}");
    proves("fn f(s: String, x: String)\n{\n  let parts = split(s, x)\n  assert join(parts, x) == s and (x == \"\" or len(parts) > 0)\n}");
    proves("fn f(s: String)\n{\n  assert join(split(s, \",\"), \",\") == s and len(split(s, \",\")) > 0\n}");
    rejects("fn f(s: String)\n{\n  assert len(split(s, \"\")) > 0\n}", Code::E407, 3);
    rejects("fn f(s: String)\n{\n  assert join(split(s, \",\"), \";\") == s\n}", Code::E407, 3);
    proves("let a = input()\nlet b = input()\nassert a == b and len(a) >= 0");
    // With values written in the program, the result itself.
    proves("assert is_int(\"-12\") and int(\"-12\") == -12 and not is_int(\"1.5\") and float(\"1.5\") == 1.5\nassert split(\"a b\", \" \") == [\"a\", \"b\"] and join([\"a\", \"é\\\"\"], \"-\") == \"a-é\\\"\"\nassert str(1.5) == \"1.5\" and str(true) == \"true\" and int(-2.5) == -2 and str(-3) == \"-3\"\nlet s = \"7\"\nassert int(s) + 1 == 8 and str(\"x\") == \"x\"");
    rejects("assert is_int(\"x\")", Code::E407, 1);
    // The same text always gives the same, and lists have their own `str`.
    proves("fn f(xs: [Int], ys: [Int])\n{\n  let a = str(xs)\n  assert a == str(xs)\n}");
    // It doesn't know what `str` of a list is, and says so.
    let found = verify("fn f(xs: [Int])\n{\n  assert str(xs) != \"[1]\"\n}");
    assert_eq!(found[0].code, Code::E407);
    assert!(found[0].help.as_ref().unwrap().contains("if these values can't happen"));
}

#[test]
fn counting_in_a_map() {
    proves_unless(
        "\
fn count(words: [String]) -> [String: Int]
  ensures forall w in words: w in result
  ensures forall w in keys(result): exists x in words: x == w
  ensures forall w in keys(result): result[w] > 0
{
  var counts: [String: Int] = [:]
  for i, w in words
    invariant forall k in 0..i: words[k] in counts
    invariant forall k in keys(counts): exists x in words: x == k
    invariant forall k in keys(counts): counts[k] > 0
  {
    counts[w] = if w in counts { counts[w] + 1 } else { 1 }
  }
  counts
}
",
        &[
            ("else { 1 }", "else { 0 }", Code::E406, 10),
            ("    counts[w] = ", "    let c = ", Code::E406, 8),
            ("  counts\n}", "  counts[\"\"] = 1\n  counts\n}", Code::E404, 3),
        ],
    );
}

#[test]
fn map_facts() {
    // Changing a key leaves the others, and a new one goes last.
    proves_unless(
        "\
fn put(m: [Int: Int], k: Int, v: Int) -> [Int: Int]
  ensures k in result and result[k] == v
  ensures forall o in keys(m): o in result and (o == k or result[o] == m[o])
  ensures forall o in keys(result): o == k or o in m
  ensures k in m and keys(result) == keys(m) or not (k in m) and keys(result) == keys(m) + [k]
{
  var n = m
  n[k] = v
  n
}
",
        &[
            ("n[k] = v\n", "n[k] = v + 1\n", Code::E404, 2),
            ("  n\n}", "  [k: v]\n}", Code::E404, 3),
        ],
    );
    // A key is there only once.
    proves("fn f(m: [Int: Int], i: Int, j: Int)\n  requires 0 <= i and i < j and j < len(m)\n{\n  assert keys(m)[i] != keys(m)[j]\n}");
    proves("let m = [1: 5, 2: 6, 1: 7]\nassert len(m) == 2 and m[1] == 7 and keys(m) == [1, 2]\nassert m == [2: 6, 1: 7] and m != [1: 7]");
    rejects("let m = [1: 5, 2: 6]\nassert keys(m) == [2, 1]", Code::E407, 2);
    // Equal maps can have their keys in another order.
    proves("fn f(m: [Int: Int], n: [Int: Int], k: Int)\n  requires m == n and k in m\n{\n  assert k in n and m[k] == n[k] and len(m) == len(n)\n}");
    rejects("fn f(m: [Int: Int], n: [Int: Int])\n  requires m == n\n{\n  assert keys(m) == keys(n)\n}", Code::E407, 4);
    // Every type of key and value.
    proves("let a = [\"x\": [1, 2]]\nassert a[\"x\"][1] == 2 and not (\"y\" in a)\nlet b = [true: 1.5]\nassert b == [true: 1.5] and b[true] == 1.5 and not (false in b)\nassert [1: [2: 3]][1][2] == 3");
    proves("fn f(g: [String: [Int: Int]], a: String, b: String)\n  requires a in g and b in g and a != b\n{\n  var h = g\n  h[a][5] = 7\n  assert h[a][5] == 7 and h[b] == g[b] and len(h) == len(g) and keys(h) == keys(g)\n}");
    rejects("fn f(m: [Int: Float])\n{\n  assert m == m\n}", Code::E407, 3);
}

#[test]
fn keys_in_code_and_in_clauses() {
    // Getting past a key means it was there.
    proves("fn f(m: [Int: Int], k: Int)\n{\n  let x = m[k]\n  assert k in m\n}");
    proves("fn f(m: [Int: [Int]], k: Int)\n{\n  var n = m\n  n[k][0] = 1\n  assert k in m and len(m[k]) > 0\n}");
    // But adding one says nothing about before.
    rejects("fn f(m: [Int: Int], k: Int)\n{\n  var n = m\n  n[k] = 1\n  assert k in m\n}", Code::E407, 5);
    // In a clause, it must be proven.
    rejects("fn f(m: [Int: Int], k: Int)\n{\n  assert m[k] == m[k]\n}", Code::E407, 3);
    proves("fn f(m: [Int: Int], k: Int)\n{\n  assert not (k in m) or m[k] == m[k]\n}");
    // Values have the limits of their type.
    proves("fn f(m: [Int: Int], k: Int)\n  requires k in m\n{\n  assert m[k] <= 9223372036854775807 and len(m) > 0\n}");
}

#[test]
fn a_loop_forgets_the_maps_it_changes() {
    let source = "var m = [1: 1]\nfor i in 0..2 { m[i] = 5 }\nassert m[1] == 1";
    rejects(source, Code::E407, 3);
    rejects(&source.replace("m[1] == 1", "len(m) == 1"), Code::E407, 3);
    rejects("var g = [1: [1]]\nfor i in 0..1 { g[1][i] = 5 }\nassert g[1] == [1]", Code::E407, 3);
    rejects("var x = 1\nfor i in 0..1 {\n  let m = [{\n    x = 2\n    x\n  }: 1]\n}\nassert x == 1", Code::E407, 8);
}

#[test]
fn a_counterexample_with_maps_is_small() {
    let message = rejects("fn f(m: [String: Int], k: String)\n  requires k in m\n{\n  assert m[k] > 0\n}", Code::E407, 4);
    assert!(message.contains("m = [\"") && !message.contains("more") && !message.contains('?'), "{}", message);
    let message = rejects("fn f(m: [Int: Bool], n: [Int: Bool]) -> Bool\n  requires m == n\n  ensures result\n{\n  keys(m) == keys(n)\n}", Code::E404, 3);
    assert!(message.contains("result = false") && !message.contains('?'), "{}", message);
    let message = rejects("fn f(m: [Int: Int])\n{\n  assert len(m) > 0\n}", Code::E407, 3);
    assert!(message.contains("m = [:]"), "{}", message);
}

// --- What can stop a program (D28) ---

#[test]
fn numbers_that_never_stop_it() {
    never_stops_unless(
        "\
fn mid(lo: Int, hi: Int) -> Int
  requires 0 <= lo and lo <= hi
{
  lo + (hi - lo) // 2
}
fn share(part: Int, all: Int) -> Int
  requires all > 0
{
  part // all
}
fn minus(n: Int) -> Int { if n < 0 { n } else { -n } }
print mid(1, 5)
print 7 // 2
",
        &[
            ("requires 0 <= lo and lo <= hi", "requires lo <= hi", Code::E301, 4),
            ("(hi - lo) // 2", "(hi + lo) // 2", Code::E301, 4),
            ("requires all > 0", "requires all >= 0", Code::E302, 9),
            ("requires all > 0", "requires all != 0", Code::E301, 9),
            ("n < 0", "n > 0", Code::E301, 11),
            ("7 // 2", "7 // mid(0, 5)", Code::E302, 13),
        ],
    );
}

#[test]
fn a_loop_that_never_stops_it() {
    never_stops_unless(
        "\
fn sum(xs: [Int]) -> Int
  requires len(xs) <= 1000000
  requires forall x in xs: -1000 <= x and x <= 1000
{
  var total = 0
  for i, x in xs
    invariant -1000 * i <= total and total <= 1000 * i
  {
    total = total + x
  }
  total
}
var i = 0
let xs = [3, 4]
while i < len(xs)
  invariant 0 <= i
{
  print xs[i] + sum(xs) // 2 // 2 // 2 // 2 // 2
  i = i + 1
}
",
        &[
            ("xs) <= 1000000", "xs) >= 0", Code::E301, 9),
            ("total and total <= 1000 * i", "total", Code::E301, 9),
            ("invariant 0 <= i\n", "invariant i <= 2\n", Code::E306, 18),
            ("while i < len(xs)", "while i <= len(xs)", Code::E306, 18),
        ],
    );
}

#[test]
fn lists_and_maps_that_never_stop_it() {
    never_stops_unless(
        "\
fn cell(g: [[Int]], i: Int, j: Int) -> Int
  requires 0 <= i and i < len(g)
  requires 0 <= j and j < len(g[i])
{
  g[i][j]
}
fn put(g: [[Int]], v: Int) -> [[Int]] {
  var h = g
  for i in 0..len(g)
    invariant len(h) == len(g)
  {
    if len(h[i]) > 2 { h[i][2] = v }
  }
  h
}
fn count(words: [String]) -> [String: Int]
  requires len(words) <= 1000
{
  var counts: [String: Int] = [:]
  for i, word in words
    invariant forall w in keys(counts): counts[w] <= i
  {
    counts[word] = if word in counts { counts[word] + 1 } else { 1 }
  }
  counts
}
let found = count([\"a\"])
if \"a\" in found { print found[\"a\"] }
",
        &[
            ("j < len(g[i])", "j <= len(g[i])", Code::E306, 5),
            ("    invariant len(h) == len(g)\n  {", "    invariant len(h) > 0 or i == 0\n  {", Code::E306, 12),
            ("len(h[i]) > 2", "len(h[i]) > 1", Code::E306, 12),
            ("if \"a\" in found", "if \"b\" in found", Code::E307, 28),
        ],
    );
}

#[test]
fn text_that_never_stops_it() {
    never_stops_unless(
        "\
for line in input() {
  let fields = split(line, \" \")
  if len(fields) == 2 and is_int(fields[1]) {
    let n = int(fields[1])
    if -1000 < n and n < 1000 { print n * n }
  }
}
print int(\"12\") + int(float(\"2.5\"))
",
        &[
            ("== 2 and", "== 1 and", Code::E306, 3),
            ("let n = int(fields[1])", "let n = int(fields[0])", Code::E308, 4),
            ("and n < 1000 ", "", Code::E301, 5),
            ("\"2.5\"", "\"2,5\"", Code::E308, 8),
            ("\"2.5\"", "\"1e30\"", Code::E308, 8),
        ],
    );
}

#[test]
fn floats_that_never_stop_it() {
    never_stops_unless(
        "\
fn norm(x: Float, y: Float) -> Bool
  requires -1000.0 <= x and x <= 1000.0
  requires -1000.0 <= y and y <= 1000.0
{
  x * x + y * y < 4.0
}
fn inverse(x: Float) -> Float { if x == 0.0 { 0.0 } else { 1.0 / x } }
fn average(total: Int, n: Int) -> Bool { n != 0 and total / n > 2.5 }
fn whole(x: Float) -> Int { if x == x and -1e9 < x and x < 1e9 { int(x) } else { 0 } }
print norm(1.0, 2.0)
",
        &[
            ("x == 0.0 {", "x == 1.0 {", Code::E302, 7),
            ("n != 0", "total != 0", Code::E302, 8),
            ("x == x and ", "", Code::E305, 9),
            ("x < 1e9", "x < 1e19", Code::E308, 9),
        ],
    );
}

#[test]
fn what_stops_it_comes_with_values() {
    let says = |source: &str, code| {
        let found = stops(source);
        assert_eq!(found.iter().map(|d| d.code).collect::<Vec<_>>(), [code], "{}", source);
        found[0].message.clone()
    };
    assert_eq!(
        says("let xs = [1, 2]\nlet i = 2\nprint xs[i]", Code::E306),
        "`xs[i]` can be out of range (i = 2, len(xs) = 2)"
    );
    assert_eq!(
        says("fn g(a: Int) -> Int\n  ensures result == a\n{ a }\nlet xs = [1, 2]\nlet i = 2\nprint xs[g(i)]", Code::E306),
        "`xs[g(i)]` can be out of range (i = 2, len(xs) = 2)"
    );
    assert_eq!(
        says("var g = [[1], []]\nlet i = 1\ng[i][0] = 3", Code::E306),
        "`g[i][0]` can be out of range (len(g[i]) = 0)"
    );
    assert_eq!(
        says("fn f(m: [Int: Int]) -> Int { m[4] }", Code::E307),
        "`m[4]` can ask for a missing key (m = [:])"
    );
    assert_eq!(
        says("fn g() -> Int\n  ensures result == 0\n{ 0 }\nprint 7 // g()", Code::E302),
        "`7 // g()` can divide by zero (g() = 0)"
    );
    assert_eq!(
        says("let most = 9223372036854775807\nprint most + 1", Code::E301),
        "`most + 1` can overflow (most = 9223372036854775807)"
    );
}

// --- Random programs ---

/// A small pseudo-random generator, so a failure can be repeated.
pub struct Random {
    state: u64,
    /// The lists a program can use where it is being written.
    lists: &'static [&'static str],
    maps: &'static [&'static str],
    /// The structs, with fields `n` and `k`, and the lists of them.
    structs: &'static [&'static str],
    many: &'static [&'static str],
    /// The places with an `Int?`, and the lists of them.
    maybes: &'static [&'static str],
    unsure: &'static [&'static str],
    /// Writing a clause, which can't contain an `if`.
    in_clause: bool,
}

/// A number from the environment, to run more random programs than usual.
pub fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

impl Random {
    pub fn new(seed: u64) -> Self {
        Random {
            state: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1,
            lists: &[],
            maps: &[],
            structs: &[],
            many: &[],
            maybes: &[],
            unsure: &[],
            in_clause: false,
        }
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        (self.state >> 11) % n
    }

    pub fn pick<'a>(&mut self, options: &[&'a str]) -> &'a str {
        options[self.below(options.len() as u64) as usize]
    }

    fn int(&mut self, names: &[&str], depth: u32) -> String {
        if depth == 0 || self.below(4) == 0 {
            if !self.lists.is_empty() && self.below(4) == 0 {
                let list = self.pick(self.lists);
                return match self.below(3) {
                    0 => format!("len({})", list),
                    1 => format!("{}[{}]", list, self.pick(&["0", "1", "len(xs) - 1"])),
                    _ => format!("{}[{}]", list, self.pick(names)),
                };
            }
            if !self.maps.is_empty() && self.below(4) == 0 {
                let map = self.pick(self.maps);
                return match self.below(3) {
                    0 => format!("len({})", map),
                    _ => format!("{}[{}]", map, self.pick(names)),
                };
            }
            if !self.structs.is_empty() && self.below(2) == 0 {
                return match self.below(5) {
                    0 => format!("len({})", self.pick(self.many)),
                    1 => format!("{}[{}].{}", self.pick(self.many), self.pick(&["0", "0", "1", "a"]), self.pick(&["n", "k"])),
                    _ => format!("{}.{}", self.pick(self.structs), self.pick(&["n", "k"])),
                };
            }
            if !self.maybes.is_empty() && self.below(2) == 0 {
                let (place, name) = (self.pick(self.maybes), self.pick(names));
                return match self.below(4) {
                    0 => format!("len({})", self.pick(self.unsure)),
                    _ if self.in_clause => name.to_string(),
                    1 => format!("(if {place} == nil {{ {name} }} else {{ {place} }})"),
                    _ => format!("(if {place} != nil {{ {place} }} else {{ {name} }})"),
                };
            }
            return match self.below(3) {
                0 => self.pick(&["0", "1", "2", "3", "-1", "-2"]).to_string(),
                _ => self.pick(names).to_string(),
            };
        }
        let left = self.int(names, depth - 1);
        match self.below(9) {
            0 => format!("({} // {})", left, self.int(names, 0)),
            8 => format!("({} % {})", left, self.int(names, 0)),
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
        self.in_clause = true;
        let clause = self.any_clause(names);
        self.in_clause = false;
        clause
    }

    fn any_clause(&mut self, names: &[&str]) -> String {
        if !self.lists.is_empty() && self.below(2) == 0 {
            return self.about_a_list(names);
        }
        if !self.maps.is_empty() && self.below(2) == 0 {
            return self.about_a_map(names);
        }
        if !self.structs.is_empty() && self.below(2) == 0 {
            return self.about_a_struct(names);
        }
        if !self.maybes.is_empty() && self.below(2) == 0 {
            return self.about_a_maybe(names);
        }
        let bound = self.below(30);
        let name = names[names.len() - 1];
        match self.below(4) {
            0 => format!("{} <= {}", name, bound),
            1 => format!("{} >= -{}", name, bound),
            2 => format!("{} != {} or {}", name, self.int(names, 1), self.bool(names, 0)),
            _ => self.bool(names, 1),
        }
    }

    fn about_a_list(&mut self, names: &[&str]) -> String {
        let list = self.pick(self.lists);
        let which = self.pick(&["forall", "forall", "exists"]);
        let mut inner = names.to_vec();
        match self.below(7) {
            6 => match self.below(3) {
                0 => format!("forall k in 1..len({list}): {list}[k - 1] {} {list}[k]", self.pick(&["<=", "!="])),
                1 => format!("{} == {}", list, self.list(names)),
                _ => format!("len({}) {} len(xs)", self.list(names), self.pick(&["<=", ">=", "=="])),
            },
            0 if self.lists.len() > 1 && self.below(4) > 0 => {
                self.pick(&["zs == xs", "zs != xs", "len(zs) == len(xs)", "len(zs) == 0 or len(xs) == 0 or zs[0] == xs[0]"]).to_string()
            }
            0 => format!("len({}) <= {}", list, self.below(7)),
            1 => format!("{} == {}", list, self.list(names)),
            2 => {
                inner.push("k");
                let end = self.pick(&["", "", " + 1"]);
                format!("{} k in 0..len({}){}: {}[k] {} {}", which, list, end, list, self.pick(&["<=", ">=", "!="]), self.int(&inner, 1))
            }
            3 => {
                inner.extend(["k", "v"]);
                format!("{} k, v in {}: {}", which, list, self.bool(&inner, 1))
            }
            _ => {
                inner.push("v");
                format!("{} v in {}: v {} {}", which, list, self.pick(&["<=", ">=", "!="]), self.int(&inner, 0))
            }
        }
    }

    fn about_a_map(&mut self, names: &[&str]) -> String {
        let map = self.pick(self.maps);
        let which = self.pick(&["forall", "forall", "exists"]);
        let name = self.pick(names);
        let op = self.pick(&["<=", ">=", "=="]);
        let mut inner = names.to_vec();
        inner.push("k");
        match self.below(9) {
            0 | 1 if self.maps.len() > 1 => self
                .pick(&[
                    "n == m",
                    "n != m",
                    "len(n) == len(m)",
                    "len(n) <= len(m) + 1",
                    "keys(n) == keys(m)",
                    "forall k in keys(m): k in n",
                    "forall k in keys(n): k in m",
                    "forall k in keys(m): k in n and n[k] == m[k]",
                    "forall i, k in keys(m): keys(n)[i] == k",
                ])
                .to_string(),
            2 => format!("len({}) {} {}", map, op, self.below(4)),
            3 => format!("{}{} in {}", self.pick(&["", "not "]), name, map),
            4 => format!("{} == {}", map, self.map(names)),
            5 => format!("not ({} in {}) or {}[{}] {} {}", name, map, map, name, op, self.int(names, 0)),
            6 => format!("{} in {} and {}[{}] {} {}", name, map, map, name, op, self.int(names, 0)),
            7 => format!("{} k in keys({}): k {} {}", which, map, self.pick(&["<=", ">=", "!="]), self.int(names, 0)),
            _ => format!("{} k in keys({}): {}[k] {} {}", which, map, map, self.pick(&["<=", ">=", "!="]), self.int(&inner, 0)),
        }
    }

    fn about_a_struct(&mut self, names: &[&str]) -> String {
        let (one, many) = (self.pick(self.structs), self.pick(self.many));
        let (field, other) = (self.pick(&["n", "k"]), self.pick(&["n", "k"]));
        let which = self.pick(&["forall", "forall", "exists"]);
        let op = self.pick(&["<=", ">=", "=="]);
        let mut inner = names.to_vec();
        inner.push("i");
        match self.below(13) {
            0 | 1 if self.structs.len() > 1 => self
                .pick(&["w == e", "w != e", "w.k == e.k", "w.n == e.n", "ws == es", "len(ws) == len(es)", "len(ws) >= len(es)"])
                .to_string(),
            2 => format!("{} == {}", one, self.made(names)),
            3 => format!("{} i, v in {}: v.{} {} {}", which, many, field, op, self.int(&inner, 0)),
            4 => format!("{} v in {}: v == {}", which, many, one),
            5 => format!("forall i in 1..len({many}): {many}[i - 1].{field} <= {many}[i].{field}"),
            6 => format!("sort({}, {}) == {}", many, field, many),
            7 => format!("sort(sort({many}, {field}), {other}) == sort({many}, {other})"),
            8 => format!("len({}) == 0 or sort({}, {})[0].{} {} {}", many, many, field, other, op, self.int(names, 0)),
            9 if self.structs.len() > 1 => {
                format!("len(ws) != len(es) or (forall i in 0..len(ws): ws[i].{field} == es[i].{field})")
            }
            10 => format!("{} == {}", many, self.some(names)),
            11 => format!("forall v in {many}: exists u in sort({many}, {field}): u == v"),
            _ => format!("{}.{} {} {}", one, field, op, self.int(names, 1)),
        }
    }

    fn about_a_maybe(&mut self, names: &[&str]) -> String {
        let (one, other, many) = (self.pick(self.maybes), self.pick(self.maybes), self.pick(self.unsure));
        let which = self.pick(&["forall", "forall", "exists"]);
        let op = self.pick(&["<=", ">=", "=="]);
        match self.below(17) {
            14 => format!("len({many}) == 0 or {many}[0] == nil or {many}[0] {op} {}", self.int(names, 0)),
            15 | 16 if self.maybes.len() > 1 => match self.below(5) {
                0 => format!("q {} nil", self.pick(&["==", "!="])),
                1 => "(q == nil) == (o == nil)".to_string(),
                2 => format!("q == nil or q.o == nil or q.o {op} {}", self.int(names, 0)),
                3 => "q == p or q == nil".to_string(),
                _ => format!("q == nil or q.k {op} {}", self.int(names, 0)),
            },
            0 => format!("{} {} nil", one, self.pick(&["==", "!="])),
            1 => format!("{} {} {}", one, self.pick(&["==", "!="]), other),
            2 => format!("{} == {}", one, self.maybe(names)),
            3 => format!("{one} == nil or {other} == nil or {one} {op} {other}"),
            4 => format!("{one} != nil and {one} {op} {}", self.int(names, 0)),
            5 => format!("({one} == nil) == ({other} == nil)"),
            6 => format!("not ({one} != nil and {one} {op} {}) or {one} + 1 > {}", self.int(names, 0), self.int(names, 0)),
            7 => format!("{which} v in {many}: v {} nil", self.pick(&["==", "!="])),
            8 => format!("{which} v in {many}: v == nil or v {op} {}", self.int(names, 0)),
            9 => format!("{which} v in {many}: v == {one}"),
            10 => format!("{many} == {}", self.maybe_list(names)),
            11 if self.maybes.len() > 1 => {
                self.pick(&["us == os", "len(us) == len(os)", "p == P(o: u, k: a)", "p.o == u", "u == o"]).to_string()
            }
            12 => format!("len({many}) == 0 or {many}[0] {} {one}", self.pick(&["==", "!="])),
            _ => format!("{one} == nil or {one} {op} {}", self.int(names, 1)),
        }
    }

    /// An `Int?`.
    fn maybe(&mut self, names: &[&str]) -> String {
        match self.below(7) {
            0 | 1 => "nil".to_string(),
            2 => self.pick(self.maybes).to_string(),
            3 => format!("{}[{}]", self.pick(self.unsure), self.pick(&["0", "0", "1", "a"])),
            4 if !self.in_clause => format!("(if {} {{ nil }} else {{ {} }})", self.bool(names, 0), self.int(names, 0)),
            _ => self.int(names, 1),
        }
    }

    fn maybe_list(&mut self, names: &[&str]) -> String {
        let many = self.pick(self.unsure);
        match self.below(6) {
            0 => many.to_string(),
            1 => format!("[{}, {}]", self.maybe(names), self.maybe(names)),
            2 => format!("remove({}, {})", many, self.pick(&["0", "0", "1", "a"])),
            3 => format!("{}[{}..{}]", many, self.pick(&["0", "1"]), self.pick(&["1", "len(os)"])),
            _ => format!("{} + [{}]", many, self.maybe(names)),
        }
    }

    /// Items that change `u`, `us` or `p`, or go through a list of `Int?`.
    fn maybe_item(&mut self, names: &[&str], depth: u32, calls: bool) -> String {
        let place = self.pick(&["u", "u", "p.o"]);
        let (var, name) = (self.pick(&["x", "y"]), self.pick(names));
        // Its fields can only be changed when it is there.
        if self.below(4) == 0 {
            return match self.below(6) {
                0 => "q = nil".to_string(),
                1 => "q = p".to_string(),
                2 | 3 => format!("if q != nil {{ q.o = {} }}", self.maybe(names)),
                _ => format!("if q != nil {{ q.k = {} }}", self.int(names, 1)),
            };
        }
        match self.below(if depth == 0 { 11 } else { 16 }) {
            0 | 1 => format!("{} = {}", place, self.maybe(names)),
            2 => format!("us = {}", self.maybe_list(names)),
            3 => format!("us[{}] = {}", self.pick(&["0", "0", "1", "a"]), self.maybe(names)),
            4 => format!("if {place} != nil {{ {place} = {place} + {} }}", self.int(names, 0)),
            5 => format!("if {place} == nil {{ {place} = {} }}\n{var} = {name} - {place}", self.int(names, 1)),
            6 => format!("if {place} == nil {{ return {} }}\n{var} = {place} + {name}", self.int(names, 0)),
            7 => format!("if {place} != nil and {place} > {name} {{ {var} = {place} }} else {{ {place} = nil }}"),
            8 => format!("p = P(k: {}, o: {})", self.int(names, 0), self.maybe(names)),
            9 => format!("{var} = if {place} == nil or {place} < 0 {{ {name} }} else {{ {place} * 2 }}"),
            10 => format!("{{\nlet c: Int? = {}\n{place} = if {} {{ c }} else {{ {place} }}\n}}", self.maybe(names), self.bool(names, 0)),
            kind => {
                let mut inside = names.to_vec();
                let mut in_clauses = names.to_vec();
                let mut out = if kind == 11 {
                    format!("while {place} != nil and {place} < {}", self.below(3))
                } else {
                    inside.insert(0, "i");
                    in_clauses.push("i");
                    format!("for i, v in {}", self.pick(self.unsure))
                };
                for _ in 0..self.below(3) {
                    out.push_str(&format!("\ninvariant {}", self.clause(&in_clauses)));
                }
                out.push_str(if out.contains('\n') { "\n" } else { " " });
                let first = match kind {
                    // It ends: nothing else in it makes it go back.
                    11 => return out + &format!("{{\n{place} = {place} + 1\n{var} = {place}\n}}"),
                    12 => format!("if v == nil {{ {} }}\n{var} = v", self.pick(&["continue", "break"])),
                    13 => format!("if v != nil {{ {var} = {var} + v }}"),
                    _ => format!("if v != nil and ({place} == nil or {place} < v) {{ {place} = v }}"),
                };
                out + &format!("{{\n{}\n{}}}", first, self.items(&inside, depth - 1, calls, true))
            }
        }
    }

    fn made(&mut self, names: &[&str]) -> String {
        match self.below(3) {
            0 => self.pick(self.structs).to_string(),
            1 => format!("E(k: {}, n: {})", self.int(names, 0), self.int(names, 1)),
            _ => format!("E(n: {}, k: {})", self.int(names, 0), self.int(names, 0)),
        }
    }

    fn some(&mut self, names: &[&str]) -> String {
        let many = self.pick(self.many);
        match self.below(6) {
            0 => many.to_string(),
            1 => format!("{} + [{}]", many, self.made(names)),
            2 => format!("[{}, {}]", self.made(names), self.made(names)),
            _ => format!("sort({}, {})", many, self.pick(&["n", "k"])),
        }
    }

    /// Items that change `w` or `ws`, or go through a list of structs.
    fn struct_item(&mut self, names: &[&str], depth: u32, calls: bool) -> String {
        let field = self.pick(&["n", "k"]);
        match self.below(if depth == 0 { 9 } else { 14 }) {
            0 => format!("w = {}", self.made(names)),
            1 | 2 => format!("w.{} = {}", field, self.int(names, 1)),
            3 => format!("ws = {}", self.some(names)),
            4 => format!("ws[{}].{} = {}", self.pick(&["0", "0", "1", "a"]), field, self.int(names, 0)),
            5 => format!("ws[{}] = {}", self.pick(&["0", "0", "1"]), self.made(names)),
            6 => format!("if {} {{ w.{} = {} }}", self.bool(names, 1), field, self.int(names, 0)),
            7 => format!("w = if {} {{ {} }} else {{ {} }}", self.bool(names, 1), self.made(names), self.made(names)),
            8 => format!("ws = ws + [{}]", self.made(names)),
            _ => {
                let mut inside = names.to_vec();
                inside.splice(0..0, ["i", "v.n", "v.k"]);
                let mut in_clauses = names.to_vec();
                in_clauses.push("i");
                let mut out = format!("for i, v in {}", self.pick(self.many));
                for _ in 0..self.below(3) {
                    out.push_str(&format!("\ninvariant {}", self.clause(&in_clauses)));
                }
                out.push_str(if out.contains('\n') { "\n" } else { " " });
                out + &format!("{{\n{}}}", self.items(&inside, depth - 1, calls, true))
            }
        }
    }

    fn map(&mut self, names: &[&str]) -> String {
        match self.below(4) {
            0 => self.pick(self.maps).to_string(),
            1 => format!("[{}: {}]", self.int(names, 0), self.int(names, 1)),
            _ => format!(
                "[{}: {}, {}: {}]",
                self.int(names, 0),
                self.int(names, 0),
                self.int(names, 0),
                self.int(names, 1)
            ),
        }
    }

    /// Items that change `n`, or go through the keys of a map.
    fn map_item(&mut self, names: &[&str], depth: u32, calls: bool) -> String {
        let map = self.pick(self.maps);
        let name = self.pick(names);
        if self.below(4) == 0 {
            return match self.below(4) {
                0 => format!("n = remove({map}, {name})"),
                _ => format!("if {name} in {map} {{ n = remove({map}, {name}) }}"),
            };
        }
        match self.below(if depth == 0 { 6 } else { 10 }) {
            0 => format!("n = {}", self.map(names)),
            1..=3 => format!("n[{}] = {}", self.int(names, 0), self.int(names, 1)),
            4 => format!("if {name} in n {{ n[{name}] = n[{name}] + {} }}", self.int(names, 0)),
            5 => format!("x = if {name} in {map} {{ {map}[{name}] }} else {{ {} }}", self.int(names, 0)),
            _ => {
                let mut inside = names.to_vec();
                inside.splice(0..0, ["k", "k"]);
                let mut out = format!("for k in keys({})", map);
                for _ in 0..self.below(3) {
                    out.push_str(&format!("\ninvariant {}", self.clause(names)));
                }
                out.push_str(if out.contains('\n') { "\n" } else { " " });
                out + &format!("{{\n{}}}", self.items(&inside, depth - 1, calls, true))
            }
        }
    }

    fn list(&mut self, names: &[&str]) -> String {
        let list = self.pick(self.lists);
        match self.below(8) {
            4 | 5 => format!("sort({})", list),
            6 => format!("remove({}, {})", list, self.pick(&["0", "0", "1", "len(xs) - 1", "a"])),
            7 => format!(
                "{}[{}..{}]",
                list,
                self.pick(&["0", "0", "1", "a"]),
                self.pick(&["1", "2", "len(xs)", &format!("len({})", list), "b"])
            ),
            0 => list.to_string(),
            1 => format!("{} + [{}]", list, self.int(names, 1)),
            2 => format!("[{}] + {}", self.int(names, 1), list),
            _ => format!("[{}, {}]", self.int(names, 1), self.int(names, 0)),
        }
    }

    /// Items that change `zs`, or go through a list.
    fn list_item(&mut self, names: &[&str], depth: u32, calls: bool) -> String {
        let list = self.pick(self.lists);
        match self.below(if depth == 0 { 5 } else { 9 }) {
            0 => format!("zs = {}", self.list(names)),
            1 | 2 => format!("zs = zs + [{}]", self.int(names, 1)),
            3 | 4 => format!("zs[{}] = {}", self.int(names, 0), self.int(names, 1)),
            kind => {
                let (i, v) = (format!("i{}", depth), format!("v{}", depth));
                let mut inside = names.to_vec();
                let mut in_clauses = names.to_vec();
                let header = match kind {
                    5 | 6 => {
                        inside.splice(0..0, [i.as_str(), v.as_str()]);
                        in_clauses.push(&i);
                        format!("{}, {} in {}", i, v, list)
                    }
                    7 => {
                        inside.insert(0, &v);
                        format!("{} in {}", v, list)
                    }
                    _ => {
                        inside.insert(0, &i);
                        in_clauses.push(&i);
                        format!("{} in {}..len({})", i, self.below(3), list)
                    }
                };
                let mut out = format!("for {}", header);
                for _ in 0..self.below(3) {
                    out.push_str(&format!("\ninvariant {}", self.clause(&in_clauses)));
                }
                out.push_str(if out.contains('\n') { "\n" } else { " " });
                out + &format!("{{\n{}}}", self.items(&inside, depth - 1, calls, true))
            }
        }
    }

    /// Items that may change `x` and `y`. `turn` is inside a loop.
    fn items(&mut self, names: &[&str], depth: u32, calls: bool, turn: bool) -> String {
        let mut out = String::new();
        for _ in 0..1 + self.below(3) {
            let var = self.pick(&["x", "y"]);
            if !self.lists.is_empty() && self.below(2) == 0 {
                out.push_str(&self.list_item(names, depth, calls));
                out.push('\n');
                continue;
            }
            if !self.maps.is_empty() && self.below(2) == 0 {
                out.push_str(&self.map_item(names, depth, calls));
                out.push('\n');
                continue;
            }
            if !self.structs.is_empty() && self.below(2) == 0 {
                out.push_str(&self.struct_item(names, depth, calls));
                out.push('\n');
                continue;
            }
            if !self.maybes.is_empty() && self.below(2) == 0 {
                out.push_str(&self.maybe_item(names, depth, calls));
                out.push('\n');
                continue;
            }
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
        let kind = self.below(5);
        let (lists, maps, structs, maybes) = (kind == 1, kind == 2, kind == 3, kind == 4);
        self.lists = &[];
        self.maps = &[];
        self.structs = &[];
        self.many = &[];
        self.maybes = &[];
        self.unsure = &[];
        let mut out = String::new();
        if maybes {
            out.push_str("struct P {\n  o: Int?\n  k: Int\n}\n");
        }
        if structs {
            out.push_str("struct E {\n  n: Int\n  k: Int\n}\n");
        }
        if calls {
            out.push_str(&format!(
                "fn g(a: Int) -> Int\n  requires {}\n  ensures {}\n{{\n  {}\n}}\n",
                self.clause(&["a"]),
                self.clause(&["a", "result"]),
                self.int(&["a"], 2)
            ));
        }
        if lists {
            self.lists = &["xs"];
            out.push_str("fn f(a: Int, b: Int, xs: [Int]) -> Int\n  requires len(xs) <= 2\n  requires forall x in xs: -2 <= x and x <= 2\n  requires -2 <= a and a <= 2 and -2 <= b and b <= 2\n");
        } else if maps {
            self.maps = &["m"];
            out.push_str("fn f(a: Int, b: Int, m: [Int: Int]) -> Int\n  requires len(m) <= 2\n  requires forall k in keys(m): -1 <= k and k <= 1 and -1 <= m[k] and m[k] <= 1\n  requires -1 <= a and a <= 1 and -1 <= b and b <= 1\n");
        } else if structs {
            self.structs = &["e"];
            self.many = &["es"];
            out.push_str("fn f(a: Int, b: Int, e: E, es: [E]) -> Int\n  requires len(es) <= 2\n  requires forall x in es: 0 <= x.n and x.n <= 1 and 0 <= x.k and x.k <= 1\n  requires 0 <= e.n and e.n <= 1 and 0 <= e.k and e.k <= 1\n  requires -1 <= a and a <= 1 and -1 <= b and b <= 1\n");
        } else if maybes {
            self.maybes = &["o"];
            self.unsure = &["os"];
            out.push_str("fn f(a: Int, b: Int, o: Int?, os: [Int?]) -> Int\n  requires len(os) <= 2\n  requires forall x in os: x == nil or -1 <= x and x <= 1\n  requires o == nil or -1 <= o and o <= 1\n  requires -1 <= a and a <= 1 and -1 <= b and b <= 1\n");
        } else {
            out.push_str("fn f(a: Int, b: Int) -> Int\n  requires -3 <= a and a <= 3 and -3 <= b and b <= 3\n");
        }
        for _ in 0..1 + self.below(2) {
            out.push_str(&format!("  ensures {}\n", self.clause(&["a", "b", "result"])));
        }
        let start = self.int(&["a", "b"], 1);
        let zs = match (lists, maps) {
            (true, _) => "var zs = xs\n",
            (_, true) => "var n = m\n",
            _ if structs => "var w = e\nvar ws = es\n",
            _ if maybes => "var u = o\nvar us = os\nvar p = P(o: o, k: a)\nvar q: P? = if o == nil { nil } else { p }\n",
            _ => "",
        };
        if structs {
            self.structs = &["e", "w", "w"];
            self.many = &["es", "ws", "ws"];
        }
        if maybes {
            self.maybes = &["o", "u", "u", "p.o"];
            self.unsure = &["os", "us", "us"];
        }
        if maps {
            self.maps = &["m", "n", "n"];
        }
        if lists {
            self.lists = &["xs", "zs", "zs"];
        }
        // Shorter with lists, and always with something to say about them:
        // more get proven, which is where a mistake of the verifier shows.
        let names = ["a", "b", "x", "y"];
        let mut items = match (lists, maps) {
            (true, _) => self.list_item(&names, 1, calls) + "\n",
            (_, true) => self.map_item(&names, 1, calls) + "\n",
            _ if structs => self.struct_item(&names, 1, calls) + "\n",
            _ if maybes => self.maybe_item(&names, 1, calls) + "\n",
            _ => self.items(&names, 2, calls, false),
        };
        if kind > 0 {
            if self.below(2) == 0 {
                items.push_str(&self.items(&names, 0, calls, false));
            }
            self.in_clause = true;
            let last = match (lists, maps) {
                (true, _) => self.about_a_list(&names),
                (_, true) => self.about_a_map(&names),
                _ if maybes => self.about_a_maybe(&names),
                _ => self.about_a_struct(&names),
            };
            self.in_clause = false;
            items.push_str(&format!("assert {}\n", last));
        }
        out.push_str(&format!("{{\nvar x = {}\nvar y = b\n{}{}x\n}}\n", start, zs, items));
        out
    }
}

fn is_clause(line: &str) -> bool {
    ["requires ", "ensures ", "assert ", "invariant "].iter().any(|keyword| line.contains(keyword))
}

/// The contract errors that running `f` gives over every input it accepts,
/// with the line of the clause or the call.
/// `g` alone isn't tried: its inputs have no bounds.
///
/// With `stops`, also the errors of the code itself.
fn broken_when_run(source: &str, stops: bool) -> Vec<(Code, usize, String)> {
    let mut interpreter = Interpreter::capturing();
    assert!(crate::run(source, &mut interpreter).is_ok());
    let pairs = |limit: i64| {
        (-limit..=limit).flat_map(move |a| (-limit..=limit).map(move |b| format!("{}, {}", a, b)))
    };
    let calls: Vec<String> = match source.contains("xs: [Int]") {
        _ if source.contains("es: [E]") => {
            let some: Vec<String> = (0..4).map(|i| format!("E(n: {}, k: {})", i / 2, i % 2)).collect();
            let mut many = vec!["[]".to_string()];
            many.extend(some.iter().map(|one| format!("[{}]", one)));
            many.extend(some.iter().flat_map(|one| some.iter().map(move |two| format!("[{}, {}]", one, two))));
            pairs(1)
                .flat_map(|pair| some.iter().map(move |one| format!("{}, {}", pair, one)))
                .flat_map(|first| many.iter().map(move |many| format!("f({}, {})", first, many)))
                .collect()
        }
        _ if source.contains("os: [Int?]") => {
            let some = ["nil", "-1", "0", "1"];
            let mut many = vec!["[]".to_string()];
            many.extend(some.iter().map(|one| format!("[{}]", one)));
            many.extend(some.iter().flat_map(|one| some.iter().map(move |two| format!("[{}, {}]", one, two))));
            pairs(1)
                .flat_map(|pair| some.iter().map(move |one| format!("{}, {}", pair, one)))
                .flat_map(|first| many.iter().map(move |many| format!("f({}, {})", first, many)))
                .collect()
        }
        _ if source.contains("m: [Int: Int]") => {
            let mut maps = vec!["[:]".to_string()];
            maps.extend(pairs(1).map(|pair| format!("[{}]", pair.replace(',', ":"))));
            maps.extend(pairs(1).flat_map(|one| {
                pairs(1).map(move |two| format!("[{}, {}]", one.replace(',', ":"), two.replace(',', ":")))
            }));
            pairs(1)
                .flat_map(|pair| maps.iter().map(move |map| format!("f({}, {})", pair, map)))
                .collect()
        }
        true => {
            let mut lists = vec!["[]".to_string()];
            lists.extend((-2..=2).map(|a| format!("[{}]", a)));
            lists.extend(pairs(2).map(|pair| format!("[{}]", pair)));
            pairs(2)
                .flat_map(|pair| lists.iter().map(move |list| format!("f({}, {})", pair, list)))
                .collect()
        }
        false => pairs(3).map(|pair| format!("f({})", pair)).collect(),
    };
    let mut broken = Vec::new();
    for call in calls {
        if let Err(errors) = crate::run(&call, &mut interpreter) {
            let code = errors[0].code;
            let line = source.lines().nth(errors[0].span.start.line - 1).unwrap_or("");
            // These stop a verified program too, but never while evaluating a
            // clause.
            if stops || is_clause(line) || !matches!(code, Code::E301 | Code::E302 | Code::E306 | Code::E307) {
                broken.push((code, errors[0].span.start.line, call));
            }
        }
    }
    broken
}

/// Check each case, a few at the same time: they don't depend on each other, and most of
/// the time goes in waiting for the solver.
fn check_all<T: Sync, R: Send>(cases: &[T], check: impl Fn(&T) -> R + Sync) -> Vec<R> {
    const WORKERS: usize = 4;
    let check = &check;
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..WORKERS)
            .map(|first| scope.spawn(move || cases.iter().skip(first).step_by(WORKERS).map(check).collect::<Vec<R>>()))
            .collect();
        let found = workers.into_iter().map(|worker| match worker.join() {
            Ok(found) => found,
            Err(panic) => std::panic::resume_unwind(panic),
        });
        found.collect::<Vec<_>>().into_iter().flatten().collect()
    })
}

/// What the verifier says of a random program.
#[derive(PartialEq)]
enum Said {
    Proven,
    Refuted,
    Unknown,
}

/// `AURA_FUZZ=2000 AURA_SEED=7 cargo test random -- --nocapture` runs more.
#[test]
fn random_programs_behave_as_the_verifier_says() {
    compare_random_programs(false);
}

/// The same with what can stop them.
#[test]
fn random_programs_stop_where_the_verifier_says() {
    compare_random_programs(true);
}

fn compare_random_programs(stops: bool) {
    let mut random = Random::new(setting("AURA_SEED", 1));
    let count = setting("AURA_FUZZ", if stops { 30 } else { 60 });
    let sources: Vec<String> = (0..count).map(|_| random.program()).collect();
    let said = check_all(&sources, |source| {
        let found = ask(source, stops);
        let broken = broken_when_run(source, stops);
        // The first clause that a run breaks must be one the verifier didn't
        // prove: it only relies on the ones before.
        for (code, line, call) in &broken {
            let text = source.lines().nth(line - 1).unwrap_or("");
            // An error inside a `requires` points there when it runs, and at
            // the call when it is proven.
            let reported = found.iter().any(|d| {
                let call = matches!(d.code, Code::E403 | Code::E408);
                // What stops the code itself has the same code in both.
                let same = d.code == *code || d.code == Code::E408 || is_clause(text) || code.as_str().starts_with("E4");
                d.span.start.line == *line && same || text.contains("requires ") && call
            });
            assert!(reported, "line {} is proven, but {} gives {:?}:\n{}", line, call, code, source);
        }
        if found.is_empty() {
            Said::Proven
        } else if found.iter().any(|d| d.code == Code::E408) {
            Said::Unknown
        } else {
            // Without loops or calls, a counterexample must be real.
            if !["while", "for ", "fn g"].iter().any(|loose| source.contains(loose)) {
                assert!(!broken.is_empty(), "{}, but it always works:\n{}", found[0].message, source);
            }
            Said::Refuted
        }
    });
    let count = |what: Said| said.iter().filter(|said| **said == what).count();
    let (proven, refuted, unknown) = (count(Said::Proven), count(Said::Refuted), count(Said::Unknown));
    println!("{} proven, {} refuted, {} unknown", proven, refuted, unknown);
    // A random program that never stops is rare.
    assert!((proven > 0 || stops) && refuted > 0);
}

#[test]
fn predicates_in_proofs() {
    proves_unless(
        "\
predicate ordered(xs: [Int]) {
  forall i in 0..len(xs): forall j in i..len(xs): xs[i] <= xs[j]
}
predicate at_least(xs: [Int], from: Int, x: Int) {
  forall i in from..len(xs): xs[i] >= x
}
fn add_all(xs: [Int], n: Int) -> [Int]
  requires ordered(xs) and 0 <= n
  requires at_least(xs, 0, 5)
  ensures ordered(result) and at_least(result, 0, n + 5)
{
  var out: [Int] = []
  for i, x in xs
    invariant len(out) == i and forall k in 0..i: out[k] == xs[k] + n
  {
    out = out + [x + n]
  }
  out
}
let ys = add_all([5, 7], 2)
assert at_least(ys, 1, 7)
",
        &[
            ("  requires ordered(xs) and 0 <= n", "  requires 0 <= n", Code::E404, 10),
            ("at_least(xs, 0, 5)", "at_least(xs, 1, 5)", Code::E404, 10),
            ("add_all([5, 7], 2)", "add_all([7, 5], 2)", Code::E403, 20),
            ("at_least(ys, 1, 7)", "at_least(ys, 1, 8)", Code::E407, 21),
        ],
    );
    // One inside the `forall` of another, about the item of each turn.
    let near = "predicate has(xs: [Int], x: Int) { exists i in 0..len(xs): xs[i] == x }\npredicate all_in(xs: [Int], ys: [Int]) { forall i in 0..len(xs): has(ys, xs[i]) }\n";
    proves(&format!("{near}assert all_in([1, 2], [2, 3, 1]) and not all_in([1, 2], [2, 3])"));
    rejects(&format!("{near}assert all_in([1, 4], [2, 3, 1])"), Code::E407, 3);
    // An index that can be out of range, even if what it says would be true.
    let first = "predicate first(xs: [Int]) { xs[0] == xs[0] }\n";
    rejects(&format!("{first}fn f(xs: [Int]) {{\n  assert first(xs)\n}}"), Code::E407, 3);
    proves(&format!("{first}fn f(xs: [Int]) {{\n  assert len(xs) == 0 or first(xs)\n}}"));
    // The same in what it is given, even if it says nothing about it.
    let any = "predicate any(x: Int) { x == x }\n";
    rejects(&format!("{any}fn f(xs: [Int]) {{\n  assert any(xs[0])\n}}"), Code::E407, 3);
    proves(&format!("{any}fn f(xs: [Int]) {{\n  assert len(xs) == 0 or any(xs[0])\n}}"));
    // What is known of `sort` is known inside, too, and of what it is given.
    proves("predicate up(xs: [Int]) { forall i in 1..len(xs): xs[i - 1] <= xs[i] }\nfn f(xs: [Int]) {\n  assert up(sort(xs))\n}");
    proves("predicate sorted(xs: [Int], ys: [Int]) { ys == sort(xs) }\nfn f(xs: [Int], ys: [Int])\n  requires sorted(xs, ys)\n{\n  assert forall i in 1..len(ys): ys[i - 1] <= ys[i]\n}");
    let found = verify("predicate small(x: Int) { x < 10 }\nfn f(a: Int) {\n  assert small(a + 1)\n}");
    assert_eq!(found[0].message, "This `assert small(a + 1)` can fail (a = 9)");
    assert_eq!(found[0].help.as_deref(), Some("fix the code before it, or the `assert`; `small(x)` means `x < 10`"));
}

/// The same program with some clauses, or what a `forall` says about each item,
/// moved to a predicate whose parameters have other names.
fn with_predicates(source: &str, random: &mut Random) -> String {
    let mut declared = String::new();
    let mut count = 0;
    let mut lines = Vec::new();
    for line in source.lines() {
        let start = ["requires ", "ensures ", "assert ", "invariant "]
            .iter()
            .filter_map(|keyword| Some(line.find(keyword)? + keyword.len()))
            .min();
        let Some(mut start) = start else {
            lines.push(line.to_string());
            continue;
        };
        let mut end = line.trim_end_matches('{').trim_end().len();
        if let Some(body) = line[start..end].find(": ")
            && ["forall", "exists"].iter().any(|word| line[start..].starts_with(word))
            && random.below(2) == 0
        {
            start += body + 2;
        }
        // Half of a condition, to have predicates next to other things.
        if let Some(and) = line[start..end].find(" and ")
            && !line[start..end].contains(['(', ':'])
            // The first half may be what lets the second one read it.
            && !line[start..end].contains("nil")
            && random.below(2) == 0
        {
            end = start + and;
        }
        let text = &line[start..end];
        let tokens = Lexer::new(text).tokenize().expect("it is a clause");
        let structs = "struct E {\n  n: Int\n}\nstruct P {\n  k: Int\n}\n";
        let with_structs = Lexer::new(&format!("{}{}", structs, text)).tokenize().expect("the same");
        let Ok(items) = Parser::new(with_structs).parse() else {
            panic!("not a clause: {}", text);
        };
        let names = contract::names(&items[2]);
        if names.is_empty() || random.below(4) == 0 {
            lines.push(line.to_string());
            continue;
        }
        count += 1;
        let maybes = source.contains("struct P");
        let ty = |name: &str| match name {
            "os" | "us" => "[Int?]",
            "p" => "P",
            "q" => "P?",
            "o" | "u" | "v" if maybes => "Int?",
            "x" if text.contains("x == nil") => "Int?",
            "xs" | "zs" => "[Int]",
            "m" | "n" => "[Int: Int]",
            "es" | "ws" => "[E]",
            "e" | "w" => "E",
            "v" | "u" if source.contains("struct E") => "E",
            "x" if text.contains("x.n") => "E",
            _ => "Int",
        };
        let params: Vec<String> = names.iter().map(|name| format!("p_{}: {}", name, ty(name))).collect();
        // The names in the text, but not those of the fields.
        let mut body = String::new();
        let mut last = 0;
        for (i, token) in tokens.iter().enumerate() {
            let Token::Ident(name) = &token.token else { continue };
            let is_field = i > 0 && tokens[i - 1].token == Token::Dot
                || maybes
                    && i > 0
                    && matches!(tokens[i - 1].token, Token::LParen | Token::Comma)
                    && tokens.get(i + 1).is_some_and(|next| next.token == Token::Colon)
                || source.contains("struct E") && matches!(name.as_str(), "n" | "k");
            if !is_field && names.contains(&name.as_str()) {
                body.push_str(&text[last..token.span.start.column - 1]);
                body.push_str("p_");
                last = token.span.start.column - 1;
            }
        }
        body.push_str(&text[last..]);
        declared.push_str(&format!("predicate c{}({}) {{ {} }}\n", count, params.join(", "), body));
        lines.push(format!("{}c{}({}){}", &line[..start], count, names.join(", "), &line[end..]));
    }
    lines.join("\n") + "\n" + &declared
}

/// A clause means the same with a name (D32): for the verifier, and when running.
#[test]
fn random_programs_mean_the_same_with_predicates() {
    let mut random = Random::new(setting("AURA_SEED", 1));
    let (mut same, mut unknown) = (0, 0);
    for _ in 0..setting("AURA_FUZZ", 15) {
        let source = random.program();
        let named = with_predicates(&source, &mut random);
        let places = |found: &[Diagnostic]| -> Vec<(Code, usize)> {
            found.iter().map(|error| (error.code, error.span.start.line)).collect()
        };
        let (one, other) = (places(&verify(&source)), places(&verify(&named)));
        if one.iter().chain(&other).any(|(code, _)| *code == Code::E408) {
            unknown += 1;
        } else {
            assert_eq!(one, other, "\n{}\nand with predicates\n{}", source, named);
            same += 1;
        }
        assert_eq!(broken_when_run(&source, false), broken_when_run(&named, false), "\n{}\nand with predicates\n{}", source, named);
    }
    println!("{} the same, {} unknown", same, unknown);
    assert!(same > unknown);
}

/// Clauses about the order of three strings, and how many characters they have.
/// What is proven must be so for every string of a few, and every counterexample
/// must be real.
#[test]
fn random_clauses_about_strings() {
    const SOME: [&str; 8] = ["", "a", "b", "ab", "B", "é", "a b", "1"];
    let mut random = Random::new(setting("AURA_SEED", 1));
    let side = |random: &mut Random| match random.below(3) {
        0 => format!("{:?}", SOME[random.below(6) as usize]),
        _ => random.pick(&["s", "t", "u"]).to_string(),
    };
    let one = |random: &mut Random| match random.below(8) {
        0 => {
            let text = side(random);
            random
                .pick(&["len(split(X, \"\")) > 0", "forall c in split(X, \"\"): c != \"\"", "len(split(X, \"\")) == 0", "len(split(X, \"b\")) > 0"])
                .replace('X', &text)
        }
        1 => format!("exists x in sort([s, t, u]): x {} {}", random.pick(&["<", "==", ">"]), side(random)),
        2 => format!("sort([s, t, u])[{}] {} {}", random.below(3), random.pick(&["<=", ">=", "!="]), side(random)),
        _ => format!("{} {} {}", side(random), random.pick(&["<", "<=", ">", ">=", "==", "!="]), side(random)),
    };
    let sources: Vec<String> = (0..setting("AURA_FUZZ", 150))
        .map(|_| {
            let (a, b, c, d) = (one(&mut random), one(&mut random), one(&mut random), one(&mut random));
            format!(
                "fn f(s: String, t: String, u: String)\n  requires {}\n  requires {} or {}\n{{\n  assert {}\n}}",
                a, b, c, d
            )
        })
        .collect();
    let said = check_all(&sources, |source| {
        let found = verify(source);
        let mut interpreter = Interpreter::capturing();
        assert!(crate::run(source, &mut interpreter).is_ok());
        let mut fails = |s: &str, t: &str, u: &str| {
            let result = crate::run(&format!("f({}, {}, {})", s, t, u), &mut interpreter);
            result.is_err_and(|errors| errors[0].code == Code::E407)
        };
        let Some(error) = found.first() else {
            for (i, s) in SOME.iter().enumerate() {
                for (t, u) in SOME.iter().flat_map(|t| SOME.iter().map(move |u| (t, u))) {
                    let [s, t, u] = [s, t, u].map(|text| format!("{:?}", text));
                    assert!(!fails(&s, &t, &u), "proven, but {} {} {} ({}) breaks it:\n{}", s, t, u, i, source);
                }
            }
            return Said::Proven;
        };
        // Splitting is only known by some of what it does, and the error says so.
        if error.code == Code::E408 || is_loose(error) {
            return Said::Unknown;
        }
        let value = |name: &str| {
            let (_, rest) = error.message.rsplit_once(&format!("{} = ", name)).expect("it shows every parameter");
            let end = rest[1..].find('"').expect("it is a string") + 2;
            rest[..end].to_string()
        };
        let (s, t, u) = (value("s"), value("t"), value("u"));
        assert!(fails(&s, &t, &u), "{}, but it works:\n{}", error.message, source);
        Said::Refuted
    });
    let count = |what: Said| said.iter().filter(|said| **said == what).count();
    let (proven, refuted) = (count(Said::Proven), count(Said::Refuted));
    println!("{} proven, {} refuted", proven, refuted);
    assert!(proven > 0 && refuted > 0);
}

/// Whether the error says that its case may be impossible.
fn is_loose(error: &Diagnostic) -> bool {
    error.help.as_ref().is_some_and(|help| help.contains("if these values can't happen"))
}

/// Clauses about the numbers and the parts of two strings (D36). What is proven must be so for
/// every string of a few, and every counterexample must be real, unless the error says
/// that it may not be.
#[test]
fn random_clauses_about_numbers_in_strings() {
    const SOME: [&str; 15] =
        ["", "a", "0", "7", "-1", "12", "-0", "007", "1.5", "a b", "3 4", "-5 a", "1000000", "99999999999999999999", "-"];
    let mut random = Random::new(setting("AURA_SEED", 1));
    let one = |random: &mut Random| {
        let text = random.pick(&["s", "t", "split(s, \" \")[0]"]);
        let compare = random.pick(&["<", "<=", ">", ">=", "==", "!="]);
        match random.below(8) {
            0 => format!("is_int({text})"),
            1 => format!("not is_int({text})"),
            2 => format!("is_float({text})"),
            3 => format!("len(split({text}, \"\")) {compare} {}", random.below(4)),
            4 => format!("len(split({text}, \" \")) {compare} {}", random.below(3)),
            5 => format!("{text} {compare} \"{}\"", random.pick(&["", "a", "0", "12"])),
            _ => format!("(is_int({text}) and int({text}) {compare} {})", random.pick(&["-1", "0", "9", "10", "99", "999"])),
        }
    };
    let sources: Vec<String> = (0..setting("AURA_FUZZ", 100))
        .map(|_| {
            let (a, b, c, d) = (one(&mut random), one(&mut random), one(&mut random), one(&mut random));
            format!("fn f(s: String, t: String)\n  requires {a}\n  requires {b} or {c}\n{{\n  assert {d}\n}}")
        })
        .collect();
    let said = check_all(&sources, |source| {
        let found = verify(source);
        let mut interpreter = Interpreter::capturing();
        assert!(crate::run(source, &mut interpreter).is_ok());
        let mut fails = |s: &str, t: &str| {
            let result = crate::run(&format!("f({}, {})", s, t), &mut interpreter);
            result.is_err_and(|errors| errors[0].code == Code::E407)
        };
        let Some(error) = found.first() else {
            for (s, t) in SOME.iter().flat_map(|s| SOME.iter().map(move |t| (s, t))) {
                let [s, t] = [s, t].map(|text| format!("{:?}", text));
                assert!(!fails(&s, &t), "proven, but {} {} breaks it:\n{}", s, t, source);
            }
            return Said::Proven;
        };
        if error.code == Code::E408 || is_loose(error) {
            return Said::Unknown;
        }
        let value = |name: &str| {
            let (_, rest) = error.message.rsplit_once(&format!("{} = ", name)).expect("it shows every parameter");
            let end = rest[1..].find('"').expect("it is a string") + 2;
            rest[..end].to_string()
        };
        assert!(fails(&value("s"), &value("t")), "{}, but it works:\n{}", error.message, source);
        Said::Refuted
    });
    let count = |what: Said| said.iter().filter(|said| **said == what).count();
    let (proven, refuted, unknown) = (count(Said::Proven), count(Said::Refuted), count(Said::Unknown));
    println!("{} proven, {} refuted, {} unknown", proven, refuted, unknown);
    assert!(proven > 0 && refuted > unknown);
}

#[test]
fn numbers_in_strings() {
    let limit = "fn price(text: String) -> Int?\n  ensures result == nil or result <= 999999\n{\n  if not is_int(text) or len(split(text, \"\")) > 6 { return nil }\n  int(text)\n}";
    proves(limit);
    let wrong = limit.replace("> 6", "> 7");
    let message = rejects(&wrong, Code::E404, 2);
    assert!(message.contains("(result = 1000000) when text = \"1000000\""), "{}", message);
    assert_eq!(help(&wrong), "fix the value it returns on line 5");

    // Digits, read one by one.
    proves_unless(
        "\
fn number(text: String) -> Int?
  ensures result == nil or 0 <= result and result <= 999999999
{
  let chars = split(text, \"\")
  if len(chars) == 0 or len(chars) > 9 { return nil }
  for i, c in chars
    invariant forall j in 0..i: \"0\" <= chars[j] and chars[j] <= \"9\"
  {
    if c < \"0\" or c > \"9\" { return nil }
  }
  assert is_int(text)
  int(text)
}",
        &[("> 9 {", "> 10 {", Code::E404, 2), ("chars[j] <= \"9\"", "chars[j] <= \"a\"", Code::E407, 11)],
    );
    proves("fn f(text: String) -> Bool\n  ensures not result\n{ is_int(text) and not is_float(text) }");
    proves("fn f(text: String) -> Bool\n  requires is_int(text)\n  ensures not result\n{ text == \"\" }");

    // The text of a case is made from its parts.
    let command = "fn f(line: String) -> Int\n  ensures result == 0\n{\n  let parts = split(line, \" \")\n  if len(parts) == 2 and parts[0] == \"add\" and is_int(parts[1]) { return int(parts[1]) }\n  0\n}";
    let message = rejects(command, Code::E404, 2);
    assert!(message.contains("when line = \"add "), "{}", message);

    // The solver doesn't know it, and no text breaks it.
    let true_but = "fn f(text: String) -> Int\n  requires text == \"12\" and is_int(text)\n  ensures result == 12\n{ int(text) }";
    rejects(true_but, Code::E408, 3);
    assert_eq!(
        help(true_but),
        "the solver knows little about what `is_int` and `int` can give, and every case it found is impossible: if it always holds, check it in an `if`, and it will be known from there on"
    );
}

#[test]
fn what_is_known_about_floats_is_true() {
    // A wrong fact about them would prove things that aren't so.
    let code = |source: &str| stops(source).iter().map(|d| d.code).collect::<Vec<_>>();
    for product in ["0.0 * x", "x * 0.0"] {
        let source = format!("fn f(x: Float) -> Bool\n  requires x == x\n{{\n  {} < 1.0\n}}", product);
        assert_eq!(code(&source), [Code::E305], "{}", source);
    }
    // An Int as a Float reaches 2^63, on both sides.
    for reached in ["x * 1.0 > 9.0e18", "x * 1.0 < -9.0e18"] {
        let source = format!("fn f(x: Int, y: Int) -> Int {{\n  if {} {{ 7 // y }} else {{ 0 }}\n}}", reached);
        let found = code(&source);
        assert!(found.contains(&Code::E302), "{:?}: {}", found, source);
    }
}

// --- Remainders, order, sorting, removing and slices (D30) ---

#[test]
fn remainders_in_proofs() {
    proves_unless(
        "\
fn wrap(i: Int, n: Int) -> Int
  requires n > 0
  ensures 0 <= result and result < n
  ensures i == i // n * n + result
{
  i % n
}
",
        &[
            ("n > 0", "n != 0", Code::E404, 3),
            ("result < n", "result < n - 1", Code::E404, 3),
            ("i % n", "(i + 1) % n", Code::E404, 4),
        ],
    );
    // The sign is the one of the divisor.
    proves("assert -7 % 3 == 2 and 7 % -3 == -2 and -7 % -3 == -1 and 6 % -3 == 0");
    proves("fn f(a: Int, b: Int)\n  requires b < 0\n{\n  assert b < a % b and a % b <= 0\n}");
    proves("fn f(a: Int)\n{\n  assert a % 2 == 0 or a % 2 == 1\n}");
    rejects("fn f(a: Int)\n{\n  assert a % 2 == 0\n}", Code::E407, 3);
    // Getting past it means the divisor isn't zero; in a clause, it must be proven.
    proves("fn f(a: Int, b: Int)\n{\n  let r = a % b\n  assert b != 0\n}");
    rejects("fn f(a: Int, b: Int)\n{\n  assert a % b == a % b\n}", Code::E407, 3);
}

#[test]
fn the_order_of_strings() {
    proves("assert \"B\" < \"a\" and \"a\" < \"ab\" and \"\" < \"a\" and \"z\" < \"é\" and not (\"a\" < \"a\") and \"a\" <= \"a\"");
    rejects("assert \"a\" < \"B\"", Code::E407, 1);
    proves("fn f(a: String, b: String, c: String)\n  requires a < b and b < c\n{\n  assert a < c and a != c and not (c <= a) and c > b\n}");
    proves("fn f(a: String, b: String)\n{\n  assert a < b or b < a or a == b\n  assert \"\" <= a\n}");
    rejects("fn f(a: String, b: String)\n{\n  assert a < b or b < a\n}", Code::E407, 3);
    // The strings of a counterexample are in the order it says.
    let message = rejects("fn f(a: String)\n  requires a > \"m\" and a != \"n\"\n{\n  assert a > \"n\"\n}", Code::E407, 4);
    let shown = message.split("a = \"").nth(1).and_then(|rest| rest.split('"').next()).expect("a value");
    assert!("m" < shown && shown < "n", "{}", message);
}

#[test]
fn slices_in_proofs() {
    proves_unless(
        "\
fn middle(xs: [Int]) -> [Int]
  requires len(xs) >= 2
  ensures len(result) == len(xs) - 2
  ensures forall i in 0..len(result): result[i] == xs[i + 1]
{
  xs[1..len(xs) - 1]
}
",
        &[
            ("xs[1..len(xs) - 1]", "xs[1..len(xs)]", Code::E404, 3),
            ("xs[1..len(xs) - 1]", "xs[0..len(xs) - 2]", Code::E404, 4),
        ],
    );
    proves("fn f(xs: [Int], i: Int)\n{\n  let a = xs[0..i]\n  assert 0 <= i and i <= len(xs)\n  assert a + xs[i..len(xs)] == xs\n}");
    proves("assert [1, 2, 3][1..3] == [2, 3] and [1, 2][1..1] == []");
    // In a clause, the ends must be proven too: each of the three ways to be wrong.
    rejects("fn f(xs: [Int])\n{\n  assert len(xs[0..1]) == 1\n}", Code::E407, 3);
    rejects("fn f(xs: [Int], i: Int)\n  requires i <= len(xs)\n{\n  assert len(xs[i..len(xs)]) == len(xs) - i\n}", Code::E407, 4);
    rejects("fn f(xs: [Int], i: Int)\n  requires 0 <= i\n{\n  assert len(xs[i..len(xs)]) == len(xs) - i\n}", Code::E407, 4);
    proves("fn f(xs: [Int])\n{\n  assert forall i in 0..len(xs): len(xs[0..i]) == i\n}");
}

#[test]
fn removing_in_proofs() {
    proves_unless(
        "\
fn without(m: [String: Int], k: String) -> [String: Int]
  requires k in m
  ensures not (k in result)
  ensures len(result) == len(m) - 1
  ensures forall other in keys(m): other == k or other in result and result[other] == m[other]
  ensures forall other in keys(result): other in m
{
  remove(m, k)
}
",
        &[
            ("  remove(m, k)", "  m", Code::E404, 3),
            ("result[other] == m[other]", "result[other] == m[k]", Code::E404, 5),
        ],
    );
    proves_unless(
        "\
fn drop(xs: [Int], at: Int) -> [Int]
  requires 0 <= at and at < len(xs)
  ensures len(result) == len(xs) - 1
  ensures forall i in 0..at: result[i] == xs[i]
  ensures forall i in at..len(result): result[i] == xs[i + 1]
{
  remove(xs, at)
}
",
        &[
            ("  remove(xs, at)", "  remove(xs, 0)", Code::E404, 4),
            ("xs[i + 1]", "xs[i]", Code::E404, 5),
        ],
    );
    // The other keys keep their order, and getting past it means that the key was there.
    proves("fn f(m: [Int: Int])\n  requires keys(m) == [1, 2, 3]\n{\n  assert keys(remove(m, 2)) == [1, 3]\n}");
    proves("fn f(m: [Int: Int], k: Int)\n{\n  let n = remove(m, k)\n  assert k in m\n}");
    proves("fn f(xs: [Int], i: Int)\n{\n  let ys = remove(xs, i)\n  assert 0 <= i and i < len(xs)\n}");
    rejects("fn f(m: [Int: Int], k: Int)\n{\n  assert len(remove(m, k)) == len(m) - 1\n}", Code::E407, 3);
    rejects("fn f(xs: [Int], i: Int)\n{\n  assert len(remove(xs, i)) == len(xs) - 1\n}", Code::E407, 3);
    // Also when what is removed depends on the item of a `forall`.
    proves("fn f(m: [Int: Int])\n{\n  assert forall k in keys(m): not (k in remove(m, k))\n}");
    // Emptying a map, one key at a time.
    proves("fn f(m: [String: Int]) -> [String: Int]\n  ensures len(result) == 0\n{\n  var left = m\n  while len(left) > 0 { left = remove(left, keys(left)[0]) }\n  left\n}");
}

#[test]
fn sorting_in_proofs() {
    proves_unless(
        "\
fn ordered(xs: [Int]) -> [Int]
  ensures len(result) == len(xs)
  ensures forall i in 1..len(result): result[i - 1] <= result[i]
  ensures forall x in xs: exists y in result: x == y
  ensures forall y in result: exists x in xs: x == y
{
  sort(xs)
}
",
        &[
            ("result[i - 1] <= result[i]", "result[i - 1] < result[i]", Code::E404, 3),
            ("  sort(xs)", "  xs", Code::E404, 3),
        ],
    );
    // The first one is the smallest, also far from its neighbours.
    proves("fn least(xs: [Int]) -> Int\n  requires len(xs) > 0\n  ensures forall x in xs: result <= x\n  ensures exists x in xs: x == result\n{\n  sort(xs)[0]\n}");
    proves("fn last(xs: [String]) -> String\n  requires len(xs) > 0\n  ensures forall x in xs: x <= result\n{\n  sort(xs)[len(xs) - 1]\n}");
    // The same list always gives the same.
    proves("fn f(xs: [Int])\n{\n  let ys = sort(xs)\n  assert ys == sort(xs)\n}");
    rejects("fn f(xs: [Int])\n{\n  assert sort(xs) == xs\n}", Code::E407, 3);
    // Getting past it means that there is no NaN; a clause has to prove it.
    proves("fn f(xs: [Float])\n{\n  let ys = sort(xs)\n  assert forall x in xs: x == x\n}");
    rejects("fn f(xs: [Float])\n{\n  assert len(sort(xs)) == len(xs)\n}", Code::E407, 3);
    proves("fn f(xs: [Float])\n  requires forall x in xs: x == x\n{\n  assert len(sort(xs)) == len(xs)\n}");
    // What is known of it doesn't contradict a list with a NaN.
    rejects("fn f(xs: [Float])\n{\n  assert len(xs) == 0 or len(sort(xs)) >= 0 or 1 == 2\n}", Code::E407, 3);
}

#[test]
fn the_new_ways_to_stop() {
    never_stops_unless(
        "\
fn f(xs: [Int], m: [Int: Int], a: Int)
  requires a in m and 0 < a and a < len(xs)
{
  let r = len(xs) % a
  let s = xs[a..len(xs)]
  let rest = remove(xs, a)
  let n = remove(m, a)
  let o = sort(xs)
}
",
        &[
            ("len(xs) % a", "len(xs) % (a - 1)", Code::E302, 4),
            ("xs[a..len(xs)]", "xs[a..len(xs) + 1]", Code::E306, 5),
            ("xs[a..len(xs)]", "xs[a..0]", Code::E306, 5),
            ("xs[a..len(xs)]", "xs[0 - a..a]", Code::E306, 5),
            ("remove(xs, a)", "remove(xs, a + 1)", Code::E306, 6),
            ("remove(m, a)", "remove(m, a + 1)", Code::E307, 7),
        ],
    );
    let floats = "fn f(xs: [Float])\n  requires forall x in xs: x == x\n{\n  let o = sort(xs)\n}";
    accepted(floats, stops(floats));
    let floats = floats.replace("x == x", "true");
    rejected(&floats, stops(&floats), Code::E305, 4);
    // No list is long enough for this to overflow.
    accepted("", stops("fn f(xs: [Int])\n{\n  let n = len(xs) * 2 + 1\n}"));
    // When it can't decide, it says that it may be real.
    let source = "fn f(a: Int, b: Int, c: Int)\n  requires a > 1 and b > 1 and c > 1 and a < 1000 and b < 1000 and c < 1000\n{\n  let r = 1 // (a * a * a + b * b * b - c * c * c)\n}";
    let found = stops(source);
    assert_eq!(found[0].code, Code::E408);
    assert!(found[0].help.as_ref().unwrap().contains("it may really happen"));
}

#[test]
fn the_characters_of_a_string() {
    proves("fn f(s: String)\n{\n  let cs = split(s, \"\")\n  assert s == \"\" or len(cs) > 0\n}");
    // No part is empty.
    proves("fn f(s: String)\n{\n  assert forall c in split(s, \"\"): c != \"\"\n}");
    rejects("fn f(s: String)\n{\n  assert forall c in split(s, \"\"): c != \"a\"\n}", Code::E407, 3);
}

// --- Structs (D31) ---

/// Z3 calls the list of keys of a map ambiguous if it first meets it among other lists.
#[test]
fn maps_and_other_lists_together() {
    for (fields, ty) in [
        ("  n: [Int]\n  sales: [String: [Take]]\n", "Shop"),
        ("  sales: [Int: [Take]]\n  n: [String]\n", "Shop"),
        ("  sales: [Bool: Int]\n  n: [[String]]\n", "Shop?"),
        ("  n: [Int]\n  sales: [Bool: [String: [Take]]]\n", "Shop?"),
    ] {
        let source = format!(
            "struct Take {{\n  units: Int\n}}\nstruct Shop {{\n{}}}\n\
             fn f(shop: {}, n: Int) -> Int\n  ensures result > 5\n{{\n  n\n}}",
            fields, ty
        );
        rejects(&source, Code::E404, 9);
        proves(&source.replace("  n\n}", "  6\n}"));
    }
}

#[test]
fn structs_in_proofs() {
    proves_unless(
        "\
struct Account {
  owner: String
  money: Int
}
struct Bank {
  accounts: [Account]
  moves: Int
}
fn pay(b: Bank, from: Int, to: Int, n: Int) -> Bank
  requires 0 <= from and from < len(b.accounts) and 0 <= to and to < len(b.accounts)
  requires from != to and 0 <= n and n <= b.accounts[from].money
  ensures len(result.accounts) == len(b.accounts)
  ensures result.accounts[from].money == b.accounts[from].money - n
  ensures result.accounts[to].money == b.accounts[to].money + n
  ensures forall i in 0..len(b.accounts): result.accounts[i].owner == b.accounts[i].owner
  ensures result.moves == b.moves + 1
{
  var new = b
  new.accounts[from].money = new.accounts[from].money - n
  new.accounts[to].money = new.accounts[to].money + n
  new.moves = new.moves + 1
  new
}
",
        &[
            ("money + n\n  new.moves", "money + n + 1\n  new.moves", Code::E404, 14),
            ("money - n\n  new.acc", "money\n  new.acc", Code::E404, 13),
            ("from != to and ", "", Code::E404, 13),
            ("  new.moves = new.moves + 1\n", "", Code::E404, 16),
            ("new.accounts[to].money = new", "new.accounts[to].owner = \"x\"\n  new.accounts[to].money = new", Code::E404, 15),
        ],
    );
    let p = "struct P {\n  x: Int\n  y: Float\n}\n";
    // One is equal to itself unless a field isn't.
    proves(&format!("{}fn f(p: P)\n  requires p.y == p.y\n{{\n  assert p == p and p == P(y: p.y, x: p.x) and P(x: 1, y: 2.0).x == 1\n}}", p));
    rejects(&format!("{}fn f(p: P)\n{{\n  assert p == p\n}}", p), Code::E407, 7);
    // A counterexample writes them as the program does.
    let message = rejects(&format!("{}fn f(ps: [P])\n  requires len(ps) == 1 and ps[0].y == 2.0\n{{\n  assert ps[0].x != 3\n}}", p), Code::E407, 8);
    assert_eq!(message, "This `assert ps[0].x != 3` can fail (ps = [P(x: 3, y: 2.0)])");
    // The fields go by their name, in the program and in the clauses.
    let two = "struct P {\n  x: Int\n  y: Int\n}\n";
    proves(&format!("{}let p = P(y: 1, x: 2)\nassert p.x == 2 and p.y == 1 and p == P(y: 1, x: 2)", two));
    // Every field has the limits of its type.
    let max = i64::MAX;
    proves(&format!("{}fn f(p: P)\n{{\n  assert p.x <= {max} and p.y <= {max}\n}}", two));
    // An Int that doesn't fit in a field.
    rejects(&format!("{}fn f(n: Int)\n{{\n  assert P(x: n + 1, y: 0.0).x == n + 1\n}}", p), Code::E407, 7);
}

/// What a counterexample shows can have more than the clause talks about.
#[test]
fn a_clause_about_one_field_shows_all_of_them() {
    for (ty, value, text) in [
        ("Float", "-0.5", "-0.5"),
        ("String", "\"hi\"", "\"hi\""),
        ("[Int]", "[x]", "[1]"),
        ("[String: Int]", "[\"a\": x]", "[\"a\": 1]"),
        ("[String: Int]", "remove([\"a\": x], \"a\")", "[:]"),
        ("[Int]", "sort([x])", "[1]"),
        ("T", "T(y: x)", "T(y: 1)"),
    ] {
        let source = format!(
            "struct S {{\n  n: Int\n  other: {ty}\n}}\nstruct T {{\n  y: Int\n}}\nfn f(x: Int) -> S\n  requires x == 1\n  ensures result.n == 0\n{{\n  S(n: x, other: {value})\n}}"
        );
        let message = rejects(&source, Code::E404, 10);
        assert!(message.contains(&format!("(result = S(n: 1, other: {}))", text)), "{}", message);
    }
}

#[test]
fn a_loop_forgets_only_the_fields_it_changes() {
    proves_unless(
        "\
struct Inner {
  n: Int
  kept: Int
}
struct Outer {
  inner: Inner
  name: String
  items: [Int]
}
fn f(o: Outer) -> Outer
  ensures result.name == o.name and result.inner.kept == o.inner.kept
  ensures len(result.items) == 1
{
  var x = o
  x.items = [0]
  for i in 0..10 {
    x.inner.n = x.inner.n + i
    if i == 5 { continue }
  }
  x
}
",
        &[
            ("x.inner.n = x.inner.n + i", "x.inner = Inner(n: 0, kept: i)", Code::E404, 11),
            ("x.inner.n = x.inner.n + i", "x.items = x.items + [i]", Code::E404, 12),
        ],
    );
    // What it does change, it forgets.
    rejects("struct P {\n  x: Int\n}\nvar p = P(x: 1)\nfor i in 0..3 { p.x = i }\nassert p.x == 1", Code::E407, 6);
    // Changing a field and then all of it forgets all of it.
    rejects("struct P {\n  x: Int\n  y: Int\n}\nvar p = P(x: 1, y: 1)\nfor i in 0..3 {\n  p.x = i\n  p = P(x: i, y: i)\n}\nassert p.y == 1", Code::E407, 10);
    // The branches of an `if`, too.
    proves("struct P {\n  x: Int\n  y: Int\n}\nfn f(p: P, c: Bool)\n{\n  var q = p\n  if c { q.x = 1 } else { q.x = 2 }\n  assert q.y == p.y and (q.x == 1 or q.x == 2)\n}");
}

#[test]
fn sorting_by_a_field_in_proofs() {
    let p = "struct P {\n  name: String\n  age: Int\n  size: Float\n}\n";
    proves(&format!("{}fn oldest(ps: [P]) -> P\n  requires len(ps) > 0\n  ensures forall p in ps: p.age <= result.age\n{{\n  sort(ps, age)[len(ps) - 1]\n}}", p));
    let two = p.replace("  size: Float\n", "");
    rejects(&format!("{}fn oldest(ps: [P]) -> P\n  requires len(ps) > 0\n  ensures forall p in ps: p.age <= result.age\n{{\n  sort(ps, name)[len(ps) - 1]\n}}", two), Code::E404, 7);
    // Those with the same value keep their order.
    proves(&format!("{}fn f(a: P, b: P)\n  requires a.age == b.age\n{{\n  let ps = sort([a, b], age)\n  assert ps[0].name == a.name and ps[1].name == b.name\n}}", p));
    rejects(&format!("{}fn f(a: P, b: P)\n{{\n  let ps = sort([a, b], age)\n  assert ps[0].name == a.name\n}}", p), Code::E407, 9);
    // In a clause, a NaN has to be left out.
    rejects(&format!("{}fn f(ps: [P])\n{{\n  assert len(sort(ps, size)) == len(ps)\n}}", p), Code::E407, 8);
    proves(&format!("{}fn f(ps: [P])\n  requires forall p in ps: p.size == p.size\n{{\n  assert len(sort(ps, size)) == len(ps)\n}}", p));
    let found = stops(&format!("{}fn f(ps: [P]) -> [P] {{ sort(ps, size) }}\nfn g(ps: [P]) -> [P] {{ sort(ps, name) }}", p));
    assert!(found.len() == 1 && found[0].code == Code::E305, "{:?}", found.iter().map(|d| &d.message).collect::<Vec<_>>());
}

/// The help of the only error of a program.
#[track_caller]
fn help(source: &str) -> String {
    let found = verify(source);
    assert_eq!(found.len(), 1, "{:?}\n{}", found.iter().map(|d| &d.message).collect::<Vec<_>>(), source);
    found[0].help.clone().unwrap_or_default()
}

#[test]
fn an_invariant_that_breaks_shows_the_turn() {
    let source = "fn f(xs: [Int]) -> Int\n  requires len(xs) == 1 and xs[0] == 5\n{\n  var total = 0\n  var turns = 0\n  for i, x in xs\n    invariant total == 0\n    invariant turns >= 0\n  {\n    total = total + x\n    turns = turns + 1\n  }\n  total\n}";
    // `turns` has nothing to do with it.
    let message = rejects(source, Code::E406, 7);
    assert_eq!(
        message,
        "This invariant can be false after a turn of the loop (total = 5) when xs = [5]; before that turn, i = 0, x = 5, total = 0"
    );
    let source = "var best = 5\nvar i = 0\nwhile i < 4\n  invariant best == 5\n{\n  if i == 3 { best = 9 }\n  i = i + 1\n}";
    let message = rejects(source, Code::E406, 4);
    assert_eq!(message, "This invariant can be false after a turn of the loop (best = 9); before that turn, best = 5, i = 3");
    // The same value isn't shown twice.
    let source = "var a = 1\nvar b = 1\nwhile a < 4\n  invariant a == b and b < 4\n{\n  a = a + 1\n  if a > 3 { continue }\n  b = b + 1\n}";
    let message = rejects(source, Code::E406, 4);
    assert!(message.ends_with("(a = 4, b = 3); before that turn, a = 3"), "{}", message);
    // Before the first turn there is nothing.
    let source = "var i = 7\nwhile i < 10\n  invariant i == 8\n{\n  i = 8\n}";
    assert_eq!(rejects(source, Code::E406, 3), "This invariant can be false when the loop starts (i = 7)");
}

#[test]
fn an_impossible_case_says_which_contract_to_look_at() {
    let one = "fn give(n: Int) -> Int\n  ensures n >= 0\n{\n  n\n}";
    assert!(!help(one).contains("can't happen"), "{}", help(one));

    let call = "fn give() -> Int { 1 }\nlet x = give()\nassert x == 1";
    assert!(
        help(call).ends_with("if these values can't happen, say why in an `ensures` of 'give' (it has none about its result)"),
        "{}",
        help(call)
    );
    let told = "fn give() -> Int\n  ensures result > 0\n{\n  1\n}\nlet x = give()\nassert x == 1";
    assert!(help(told).ends_with("say why in an `ensures` of 'give'"), "{}", help(told));

    let looped = "var i = 0\nvar n = 0\nwhile i < 3\n  invariant i <= 3\n{\n  i = i + 1\n  n = n + 1\n}\nassert n == i";
    assert!(
        help(looped).ends_with("say why in an `invariant` of the loop on line 3 (it has none about `n`)"),
        "{}",
        help(looped)
    );
    // First the one that says nothing, and what a value was made from too.
    let both = "fn next(x: Int) -> Int { x }\nvar i = 0\nwhile i < 3\n  invariant i <= 3\n{\n  i = i + 1\n}\nlet x = next(i) * 2\nassert x == 6";
    assert!(
        help(both).ends_with(
            "say why in an `ensures` of 'next' (it has none about its result), or an `invariant` of the loop on line 3"
        ),
        "{}",
        help(both)
    );
}

#[test]
fn giving_up_says_where_and_what_may_be_missing() {
    let clause = "a * a * a + b * b * b != c * c * c";
    let alone = format!("fn f(a: Int, b: Int, c: Int)\n  requires a > 1 and b > 1 and c > 1\n{{\n  assert {}\n}}", clause);
    let found = verify(&alone);
    assert_eq!(
        found[0].help.as_deref(),
        Some("the solver gave up: add an `assert` with a simpler step before this point")
    );
    let message = rejected(&alone, found, Code::E408, 4);
    assert_eq!(message, format!("Can't prove `{}` here, or find a case where it fails", clause));
}

#[test]
fn giving_up_on_an_exists_asks_where_the_item_is() {
    let some = "fn f(xs: [Int], at: Int) -> [Int]\n  requires 0 <= at and at < len(xs)\n  ensures forall i in 0..len(xs): i == at or exists x in result: x == xs[i]\n{\n  remove(xs, at)\n}";
    let found = verify(some);
    assert_eq!(
        found[0].help.as_deref(),
        Some("the solver gave up: say where the item is instead of `exists`, such as `xs[i - 1] == x`")
    );
    rejected(some, found, Code::E408, 3);
    proves(&some.replace("i == at or exists x in result: x == xs[i]", "i == at or i < at and result[i] == xs[i] or i > at and result[i - 1] == xs[i]"));
}

#[test]
fn giving_up_says_which_call_may_say_too_little() {
    let clause = "a * a * a + b * b * b != c * c * c";
    let returned = format!(
        "fn cube(n: Int) -> Int\n  ensures result > 1\n{{\n  7\n}}\nfn f(b: Int, c: Int) -> Int\n  requires b > 1 and c > 1\n  ensures {}\n{{\n  cube(b)\n}}",
        clause.replace('a', "result")
    );
    let found = verify(&returned);
    assert_eq!(
        found[0].help.as_deref(),
        Some("the solver gave up: if a fact is missing, say it in an `ensures` of 'cube'; if not, add an `assert` with a simpler step before this point")
    );
    let message = rejected(&returned, found, Code::E408, 8);
    assert!(message.contains("for what 'f' returns on line 10, or find"), "{}", message);
}

#[test]
fn a_clause_that_is_known_holds_wherever_it_is_written() {
    // Nobody can prove it, so it is reported only the first time.
    let clause = "forall a in 2..n: forall b in 2..n: forall c in 2..n: a * a * a + b * b * b != c * c * c";
    let source = format!("fn f(n: Int)\n  ensures {clause}\n{{\n  assert {clause}\n}}");
    rejects(&source, Code::E408, 4);

    // They only look like the same one.
    for (known, other) in [
        ("forall i in 0..2: forall j in 0..2: xs[i][j] <= i", "forall i in 0..2: forall j in 0..2: xs[i][j] <= j"),
        ("forall i in 0..1: xs[i][0] == 0", "forall i in 0..2: xs[i][0] == 0"),
        ("exists i in 0..2: xs[i][0] == 0", "forall i in 0..2: xs[i][0] == 0"),
    ] {
        let source = format!(
            "fn f(xs: [[Int]])\n  requires len(xs) == 2 and len(xs[0]) == 2 and len(xs[1]) == 2\n  requires {known}\n{{\n  assert {other}\n}}"
        );
        rejects(&source, Code::E407, 5);
    }
    // What a text says isn't the name of a position.
    let source = "fn f(xs: [String])\n  requires forall x in xs: x == \"i_1\"\n{\n  assert forall x in xs: x == \"i_2\"\n}";
    rejects(source, Code::E407, 4);
    let source = "fn f(xs: [String])\n  requires forall x in xs: x == \" i_1 \"\n{\n  assert forall x in xs: x == \" i_2 \"\n}";
    rejects(source, Code::E407, 4);
}

/// The solver gives up on two of these when it is asked in only one way (D34).
#[test]
fn a_proof_that_needs_another_way_to_look_for_it() {
    proves(
        r#"fn insert(names: [String], name: String, totals: [String: Int]) -> [String]
  requires name in totals
  requires forall n in names: n in totals
  requires forall i in 1..len(names): totals[names[i - 1]] >= totals[names[i]]
  ensures len(result) == len(names) + 1
  ensures exists n in result: n == name
  ensures forall m in names: exists n in result: n == m
  ensures forall n in result: n in totals
  ensures forall i in 1..len(result): totals[result[i - 1]] >= totals[result[i]]
{
  var out: [String] = []
  var placed = false
  for i, other in names
    invariant placed or len(out) == i
    invariant not placed or len(out) == i + 1
    invariant not placed or i > 0
    invariant forall n in out: n in totals
    invariant not placed or exists n in out: n == name
    invariant forall j in 0..i: out[j] == names[j] or placed and out[j + 1] == names[j]
    invariant i == 0 or out[len(out) - 1] == names[i - 1]
    invariant placed or i == 0 or totals[names[i - 1]] >= totals[name]
    invariant forall j in 1..len(out): totals[out[j - 1]] >= totals[out[j]]
  {
    if not placed and totals[other] < totals[name] {
      out = out + [name]
      placed = true
    }
    out = out + [other]
  }
  if placed { out } else { out + [name] }
}"#,
    );
}

#[test]
fn items_that_may_be_missing_in_clauses() {
    proves_unless(
        "\
struct Section {
  name: String
  parent: Int?
}
predicate above(sections: [Section]) {
  forall i in 0..len(sections): sections[i].parent == nil or 0 <= sections[i].parent and sections[i].parent < i
}
fn parent(sections: [Section], at: Int) -> Int?
  requires above(sections) and 0 <= at and at < len(sections)
  ensures result == nil or 0 <= result and result < at
{
  sections[at].parent
}
fn boss(bosses: [String: String?], k: String) -> String
  requires forall b in keys(bosses): bosses[b] == nil or bosses[b] in bosses
  requires k in bosses and bosses[k] != nil
  requires bosses[k] != \"root\"
  ensures result in bosses and result != \"root\"
{
  let boss = bosses[k]
  if boss == nil { return \"\" }
  boss
}",
        &[
            ("sections[i].parent < i", "sections[i].parent <= i", Code::E404, 10),
            ("  requires bosses[k] != \"root\"\n", "", Code::E404, 17),
            ("or bosses[b] in bosses", "or bosses[b] != b", Code::E404, 18),
        ],
    );
}

#[test]
fn changing_what_may_be_missing_in_proofs() {
    // The loop only changes `now` when it is there, so it is there after it if it was before.
    proves_unless(
        "\
struct Lot {
  name: String
  bids: [Int]
  last: Int?
}
fn bid(lot: Lot?, amounts: [Int]) -> Lot?
  ensures (result == nil) == (lot == nil)
  ensures lot == nil or result == nil or result.name == lot.name
  ensures lot == nil or result == nil or len(result.bids) == len(lot.bids) + len(amounts)
{
  var now = lot
  for i, a in amounts
    invariant now == nil or lot == nil or now.name == lot.name
    invariant now == nil or lot == nil or len(now.bids) == len(lot.bids) + i
  {
    if now != nil {
      now.bids = now.bids + [a]
      now.last = a
      assert now.last == a
    }
  }
  now
}",
        &[
            ("now.last = a\n      assert now.last == a\n", "now.name = \"\"\n", Code::E406, 13),
            ("now.last = a\n      assert now.last == a\n", "if a == 3 { now = nil }\n", Code::E404, 7),
        ],
    );
}

#[test]
fn missing_values_in_proofs() {
    proves_unless(
        "\
fn find(names: [String], name: String) -> Int?
  ensures result == nil or 0 <= result and result < len(names) and names[result] == name
  ensures result != nil or forall x in names: x != name
{
  for i, other in names
    invariant forall j in 0..i: names[j] != name
  {
    if other == name { return i }
  }
  nil
}
fn best(xs: [Int]) -> Int?
  ensures (result == nil) == (len(xs) == 0)
  ensures result == nil or forall x in xs: x <= result
{
  var most: Int? = nil
  for i, x in xs
    invariant (most == nil) == (i == 0)
    invariant most == nil or forall j in 0..i: xs[j] <= most
  {
    if most == nil or x > most { most = x }
  }
  most
}
let names = [\"ana\", \"luis\"]
let at = find(names, \"luis\")
if at != nil { print names[at] }",
        &[
            ("return i }", "return i + 1 }", Code::E404, 2),
            ("  nil\n}\nfn best", "  0\n}\nfn best", Code::E404, 2),
            ("return i }", "return nil }", Code::E404, 3),
            ("x > most", "x < most", Code::E406, 19),
            ("  most\n}", "  nil\n}", Code::E404, 13),
        ],
    );
    proves_unless(
        "\
struct S {
  o: Int?
  xs: [Int?]
}
fn f(s: S, m: [String: Int?], t: String?) -> S
  requires s.o == nil or s.o > 1
  requires \"a\" in m
  ensures result.o != nil and result.o > 0
  ensures len(result.xs) == len(s.xs) + 1 and result.xs[len(s.xs)] == m[\"a\"]
  ensures t == nil or t <= t + \"a\"
{
  var new = s
  new.o = if s.o != nil { s.o - 1 } else { 1 }
  new.xs = new.xs + [m[\"a\"]]
  new
}
fn g(n: Int) -> Int?
  ensures n > 0 or result == nil
  ensures n <= 0 or result == n
{
  if n > 0 { n } else { nil }
}
let x = g(3)
assert x == 3
let z = g(-1)
assert z == nil
var y: Int? = 1
y = nil
assert y == nil and y != 1",
        &[
            ("s.o - 1", "s.o - 2", Code::E404, 8),
            ("else { 1 }", "else { 0 }", Code::E404, 8),
            ("+ [m[\"a\"]]", "+ [nil]", Code::E404, 9),
            ("n > 0 { n }", "n > 0 { nil }", Code::E404, 19),
            ("else { nil }\n}", "else { 0 }\n}", Code::E404, 18),
            ("assert x == 3", "assert x == nil", Code::E407, 24),
            ("y != 1", "y == 1", Code::E407, 29),
        ],
    );
    proves_unless(
        "\
fn same(a: [Int]?, b: [Int]?, x: Float?) -> Bool
  ensures result == (a == b)
  ensures not result or a != nil or b == nil
  ensures not result or a == nil or b != nil and len(a) == len(b)
{
  a == b
}
let one = same([1], [1], 0.5)
let other = same(nil, [], nil)
assert one and not other",
        &[
            ("  a == b\n", "  a != b\n", Code::E404, 2),
            ("or b == nil", "or b != nil", Code::E404, 3),
            ("same(nil, [], nil)", "same(nil, nil, nil)", Code::E407, 10),
        ],
    );
    // The values that break it, as they are written.
    let found = ask("fn f(x: Int?) -> Int?\n  ensures result != nil\n{ x }", false);
    assert!(found[0].message.ends_with("(result = nil) when x = nil"), "{}", found[0].message);
    let found = ask("fn f(xs: [Int?])\n  requires len(xs) == 1\n{ assert xs[0] == nil }", false);
    assert!(found[0].message.contains("xs = ["), "{}", found[0].message);
}

// --- Loops that end (D37) ---

/// The loops that may not end, by line, with the help of each error.
fn endless(source: &str) -> Vec<(usize, String)> {
    let found = stops(source).into_iter().filter(|error| error.code == Code::E411);
    found.map(|error| (error.span.start.line, error.help.unwrap_or_default())).collect()
}

#[test]
fn loops_that_end() {
    let fine = [
        "var i = 0\nwhile i < 9 { i = i + 2 }",
        "var i = 9\nwhile i >= 3 { i = i - 1 }",
        "var i = 9\nwhile not (i < 3) { i = i - 1 }",
        // Without the invariant it could start below zero.
        "fn f(n: Int) requires n >= 0 {\n  var i = n\n  while i != 0 invariant i >= 0 { i = i - 1 }\n}",
        "fn f(n: Int) requires n >= 0 {\n  var i = 0\n  while i != n invariant i <= n { i = i + 1 }\n}",
        // What is left of a list, that the condition looks at.
        "fn f(xs: [String]) {\n  var i = 0\n  while xs[i] == \"-\" { i = i + 1 }\n}",
        "fn f(xs: [String]) {\n  var i = len(xs)\n  while i > 0 and xs[i - 1] == \" \" { i = i - 1 }\n}",
        "fn f(xs: [Int]) {\n  var left = xs\n  while len(left) > 0 { left = remove(left, 0) }\n}",
        // The two ends get closer, each turn from one of them.
        "fn f(n: Int) {\n  var lo = 0\n  var hi = n\n  while lo < hi {\n    let mid = lo + (hi - lo) // 2\n    if mid * mid < n { lo = mid + 1 } else { hi = mid }\n  }\n}",
        // Two lists at once: each turn moves on in one of them.
        "fn f(a: Int, b: Int) requires a >= 0 and b >= 0 {\n  var i = 0\n  var j = 0\n  while i < a or j < b\n    invariant i <= a and j <= b\n  {\n    if i < a { i = i + 1 } else { j = j + 1 }\n  }\n}",
        // It goes back, but only some times.
        "fn f(n: Int, to: Int) requires to >= 0 {\n  var at = 0\n  var jumps = 0\n  while at < n\n    invariant at >= 0 and jumps <= 10\n  {\n    if jumps < 10 and at == 5 {\n      jumps = jumps + 1\n      at = to\n    } else {\n      at = at + 1\n    }\n  }\n}",
        // A Bool goes from true to false once.
        "var again = true\nwhile again { again = false }",
        "var done = false\nwhile not done { done = true }",
        // No turn ends for another one to start.
        "fn f(n: Int) -> Int {\n  while true { return n }\n  0\n}",
        "while true { break }",
        // An inner loop, and one that is only known through a contract.
        "var i = 0\nwhile i < 5 {\n  var j = 0\n  while j < i { j = j + 1 }\n  i = i + 1\n}",
        "fn after(i: Int) -> Int ensures result > i { i + 1 }\nfn f(n: Int) {\n  var i = 0\n  while i < n { i = after(i) }\n}",
        "fn f(m: [Int: Int]) {\n  for k in keys(m) { print k }\n}",
        "struct S {\n  at: Int\n}\nfn f(xs: [Int]) {\n  var s = S(at: 0)\n  while s.at < len(xs) { s.at = s.at + 1 }\n}",
    ];
    for source in fine {
        assert_eq!(endless(source), [], "{}", source);
        // Nobody asks for it without `--stops`.
        accepted(source, verify(source));
    }
}

#[test]
fn loops_that_may_not_end() {
    let cases = [
        ("var n = 5\nwhile n != 0 { print n }", 2, "`n` may not go down each turn"),
        ("while true { print 1 }", 1, "no number of its condition"),
        // The classic one: a `continue` that forgets to move on.
        (
            "fn f(xs: [Int]) {\n  var i = 0\n  while i < len(xs) {\n    if xs[i] == 0 {\n      continue\n    }\n    i = i + 1\n  }\n}",
            3,
            "`len(xs) - i` may not go down in a turn that ends on line 5",
        ),
        ("fn f(n: Int) {\n  var i = n\n  while i != 0 { i = i - 1 }\n}", 3, "`i` goes down every turn, but it may go below zero"),
        (
            "fn next(i: Int) -> Int { i + 1 }\nfn f(n: Int) {\n  var i = 0\n  while i < n { i = next(i) }\n}",
            4,
            "`n - i` may not go down each turn",
        ),
        // Both sides move at the same time.
        ("fn f(n: Int) {\n  var i = 0\n  var end = n\n  while i < end {\n    i = i + 1\n    end = end + 1\n  }\n}", 4, "`end - i`"),
        // It goes up in a turn and down in the next one.
        (
            "var x = 5\nvar up = true\nwhile x > 0 {\n  if up {\n    x = x + 1\n    up = false\n    continue\n  }\n  x = x - 1\n  up = true\n}",
            3,
            "`x` may not go down in a turn that ends on line 7",
        ),
        // The condition undoes what the turn does.
        (
            "var n = 5\nwhile {\n  n = n + 1\n  n > 0\n}\n  invariant n >= 0\n{\n  n = n - 1\n}",
            2,
            "no number of its condition",
        ),
        // Each boss has another one.
        (
            "fn f(bosses: [String: String?], name: String) requires name in bosses {\n  var boss = bosses[name]\n  while boss != nil {\n    boss = if boss in bosses { bosses[boss] } else { nil }\n  }\n}",
            3,
            "`for _ in 0..limit { ... }`",
        ),
        // The number that would do is a `T?`, which can be `nil` later.
        (
            "fn f(n: Int?) {\n  var i = n\n  while i != nil and i > 0 { i = if i == 7 { nil } else { i - 1 } }\n}",
            3,
            "no number of its condition",
        ),
    ];
    for (source, line, help) in cases {
        let found = endless(source);
        assert_eq!(found.iter().map(|(line, _)| *line).collect::<Vec<_>>(), [line], "{}", source);
        assert!(found[0].1.contains(help), "{}\n{}", found[0].1, source);
        accepted(source, verify(source));
    }
}

/// Loops that change a few small numbers in any way, some of which never end.
struct Looper {
    random: Random,
}

impl Looper {
    fn number(&mut self) -> String {
        match self.random.below(5) {
            0 => self.random.below(4).to_string(),
            1 => self.random.pick(&["a", "b"]).to_string(),
            _ => self.random.pick(&["x", "y"]).to_string(),
        }
    }

    fn condition(&mut self) -> String {
        let text = match self.random.below(9) {
            0 => return "p".to_string(),
            1 => return "not p".to_string(),
            2 => format!("xs[{}] > 0", self.random.pick(&["x", "y"])),
            _ => {
                let how = self.random.pick(&["<", "<=", ">", ">=", "!="]);
                format!("{} {} {}", self.number(), how, self.number())
            }
        };
        match self.random.below(6) {
            0 => format!("{} and {}", text, self.condition()),
            1 => format!("{} or {}", text, self.condition()),
            2 => format!("not ({})", text),
            _ => text,
        }
    }

    fn change(&mut self) -> String {
        let name = self.random.pick(&["x", "y"]);
        match self.random.below(8) {
            0 => format!("{} = {}", name, self.number()),
            1 => format!("p = {}", self.condition()),
            2 => format!("{} = {} // 2", name, name),
            3 => format!("if {} {{ {} }}", self.condition(), self.random.pick(&["break", "continue"])),
            4 => {
                let (condition, change, other) = (self.condition(), self.change(), self.change());
                format!("if {} {{\n{}\n}} else {{\n{}\n}}", condition, change, other)
            }
            _ => format!("{} = {} {} {}", name, name, self.random.pick(&["+", "-"]), 1 + self.random.below(2)),
        }
    }

    /// `# turn` marks where each turn starts.
    fn repeat(&mut self, depth: usize) -> String {
        // An invariant that isn't true says nothing about the loop, and most aren't.
        let invariants = self.random.below(5).saturating_sub(3);
        // Half of them move on in some way, or almost none would end.
        let name = self.random.pick(&["x", "y"]);
        let (how, step) = if self.random.below(2) == 0 { ("<", "+") } else { (">", "-") };
        let (condition, step) = match self.random.below(4) {
            0 => (format!("{} {} {}", name, how, self.number()), format!("{} = {} {} 1\n", name, name, step)),
            1 => (format!("{} {} 0 and {}", name, how, self.condition()), format!("{} = {} {} 2\n", name, name, step)),
            _ => (self.condition(), String::new()),
        };
        let mut out = format!("while {}{}", condition, if invariants > 0 { "\n" } else { " " });
        for _ in 0..invariants {
            let how = self.random.pick(&["<=", ">="]);
            out.push_str(&format!("invariant {} {} {}\n", self.random.pick(&["x", "y"]), how, self.number()));
        }
        out.push_str("{\n# turn\n");
        for _ in 0..1 + self.random.below(3) {
            let item = if depth > 0 && self.random.below(4) == 0 { self.repeat(depth - 1) } else { self.change() };
            out.push_str(&item);
            out.push('\n');
        }
        out + &step + "}"
    }

    fn program(&mut self) -> String {
        format!(
            "fn f(a: Int, b: Int, xs: [Int]) -> Int\n  requires -3 <= a and a <= 3 and -3 <= b and b <= 3\n{{\nvar x = a\nvar y = b\nvar p = a < b\n{}\n0\n}}\n",
            self.repeat(1)
        )
    }
}

/// A loop that is proven to end does it with every small input.
/// `AURA_FUZZ=2000 AURA_SEED=7 cargo test random_loops -- --nocapture` runs more.
#[test]
fn random_loops_that_are_proven_to_end_do() {
    // More turns than any of these needs, and many fewer than an overflow does.
    const TURNS: usize = 3000;
    let mut looper = Looper { random: Random::new(setting("AURA_SEED", 1)) };
    let sources: Vec<String> = (0..setting("AURA_FUZZ", 300)).map(|_| looper.program()).collect();
    let said = check_all(&sources, |source| {
        let found = stops(source);
        // The proof relies on the invariants, which have an error of their own.
        if found.iter().any(|error| matches!(error.code, Code::E406 | Code::E408)) {
            return None;
        }
        let proven = found.iter().all(|error| error.code != Code::E411);
        let counted = source
            .replace("var p =", "var turns = 0\nvar p =")
            .replace("# turn", &format!("turns = turns + 1\nif turns > {} {{ return 1 }}", TURNS));
        let mut interpreter = Interpreter::capturing();
        assert!(crate::run(&counted, &mut interpreter).is_ok(), "{}", counted);
        let small = (-3..=3).flat_map(|a| (-3..=3).map(move |b| (a, b)));
        let calls = small.flat_map(|(a, b)| {
            ["[]", "[1]", "[1, 1, 0, 1]", "[1, 1, 1, 1, 1]"].map(|xs| format!("if f({}, {}, {}) == 1 {{ assert false }}", a, b, xs))
        });
        // Any other error stops it, so it ends too.
        let endless = calls.into_iter().find(|call| {
            crate::run(call, &mut interpreter).is_err_and(|errors| errors[0].code == Code::E407)
        });
        if let (true, Some(call)) = (proven, &endless) {
            panic!("it is proven to end, but {} doesn't:\n{}", call, source);
        }
        Some((proven, endless.is_none()))
    });
    let count = |what: (bool, bool)| said.iter().filter(|said| **said == Some(what)).count();
    let (proven, unsure, endless) = (count((true, true)), count((false, true)), count((false, false)));
    println!("{} proven, {} that end without a proof, {} that don't end", proven, unsure, endless);
    assert!(proven > 0 && endless > 0);
}

// --- Sums (D38) ---

#[test]
fn sums_in_loops() {
    proves_unless(
        "\
struct Lot {
  item: String
  units: Int
}
fn units_in_stock(lots: [Lot], item: String) -> Int
  ensures result == sum(lot.units for lot in lots if lot.item == item)
{
  var total = 0
  for i, lot in lots
    invariant total == sum(lots[k].units for k in 0..i if lots[k].item == item)
  {
    if lot.item == item { total = total + lot.units }
  }
  total
}
",
        &[
            ("if lot.item == item { total", "if true { total", Code::E406, 10),
            ("total + lot.units }", "total + lot.units + 1 }", Code::E406, 10),
            ("total = 0", "total = 1", Code::E406, 10),
            ("  total\n}", "  total + 1\n}", Code::E404, 6),
        ],
    );
}

#[test]
fn a_sum_after_changing_one_item() {
    proves_unless(
        "\
struct Lot {
  item: String
  units: Int
}
fn take(lots: [Lot], item: String, qty: Int) -> [Lot]
  requires forall lot in lots: lot.units >= 0
  requires 0 <= qty and qty <= sum(lot.units for lot in lots if lot.item == item)
  ensures len(result) == len(lots)
  ensures sum(lot.units for lot in result if lot.item == item) == sum(lot.units for lot in lots if lot.item == item) - qty
{
  var left = qty
  var after = lots
  for i, lot in lots
    invariant len(after) == len(lots)
    invariant forall k in i..len(lots): after[k] == lots[k]
    invariant 0 <= left
    invariant sum(l.units for l in after if l.item == item) == sum(l.units for l in lots if l.item == item) - (qty - left)
    invariant left == 0 or sum(after[k].units for k in 0..i if after[k].item == item) == 0
  {
    if lot.item == item {
      let used = if lot.units < left { lot.units } else { left }
      after[i].units = lot.units - used
      left = left - used
    }
  }
  after
}
",
        &[
            ("if lot.item == item {", "if true {", Code::E406, 17),
            ("left = left - used", "left = 0", Code::E406, 17),
            ("0 <= qty and qty <=", "0 <= qty and 0 <=", Code::E404, 9),
        ],
    );
}

#[test]
fn a_sum_after_adding_one_item() {
    proves_unless(
        "\
struct Lot {
  item: String
  units: Int
}
fn arrive(lots: [Lot], item: String, units: Int) -> [Lot]
  ensures sum(lot.units for lot in result if lot.item == item) == units + sum(lot.units for lot in lots if lot.item == item)
  ensures forall lot in lots: lot.item == item or sum(l.units for l in result if l.item == lot.item) == sum(l.units for l in lots if l.item == lot.item)
{
  lots + [Lot(item: item, units: units)]
}
",
        &[
            ("lots + [Lot(item: item, units: units)]", "lots + [Lot(item: item, units: units + 1)]", Code::E404, 6),
            ("lots + [Lot(item: item, units: units)]", "lots + [Lot(item: item, units: 0)]", Code::E404, 6),
        ],
    );
}

#[test]
fn sums_inside_a_forall() {
    proves_unless(
        "\
struct Tool {
  holder: String?
  queue: [String]
}
predicate has_room(tools: [Tool], who: String, slots: Int) {
  sum(1 for tool in tools if tool.holder == who) < slots
}
fn has(tools: [Tool], who: String) -> Int
  ensures result == sum(1 for tool in tools if tool.holder == who)
{
  var n = 0
  for i, tool in tools
    invariant n == sum(1 for k in 0..i if tools[k].holder == who)
  {
    if tool.holder == who { n = n + 1 }
  }
  n
}
fn share_out(tools: [Tool], slots: Int) -> [Tool]
  ensures len(result) == len(tools)
  ensures forall tool in result: tool.holder != nil or forall who in tool.queue: not has_room(result, who, slots)
{
  var after = tools
  for i, tool in tools
    invariant len(after) == len(tools)
    invariant forall k in i..len(tools): after[k] == tools[k]
    invariant forall k in 0..i: after[k].holder != nil or forall who in after[k].queue: not has_room(after, who, slots)
  {
    if tool.holder == nil {
      for j, who in tool.queue
        invariant after[i] == tool
        invariant forall q in 0..j: not has_room(after, tool.queue[q], slots)
        invariant len(after) == len(tools)
        invariant forall k in i..len(tools): after[k] == tools[k]
        invariant forall k in 0..i: after[k].holder != nil or forall who in after[k].queue: not has_room(after, who, slots)
      {
        if has(after, who) < slots {
          after[i].holder = who
          break
        }
      }
    }
  }
  after
}
",
        &[
            ("if tool.holder == who { n", "if tool.holder != nil { n", Code::E406, 13),
            ("has(after, who) < slots", "has(after, who) + 1 < slots", Code::E406, 32),
            ("has(after, who) < slots", "has(tools, who) < slots", Code::E406, 32),
        ],
    );
}

#[test]
fn sums_of_lists_of_lists_maps_and_ranges() {
    proves_unless(
        "\
fn total(xs: [Int]) -> Int
  ensures result == sum(x for x in xs)
{
  var t = 0
  for i, x in xs
    invariant t == sum(x for x in xs[0..i])
  {
    t = t + x
  }
  t
}
fn all_of(lists: [[Int]]) -> Int
  ensures result == sum(sum(x for x in xs) for xs in lists)
{
  var t = 0
  for i, xs in lists
    invariant t == sum(sum(x for x in lists[k]) for k in 0..i)
  {
    t = t + total(xs)
  }
  t
}
fn count(words: [String]) -> [String: Int]
  ensures sum(result[w] for w in keys(result)) == len(words)
{
  var m: [String: Int] = [:]
  for i, w in words
    invariant sum(m[k] for k in keys(m)) == i
  {
    m[w] = if w in m { m[w] + 1 } else { 1 }
  }
  m
}
fn how_many(words: [String]) -> [String: Int]
  ensures forall w in keys(result): result[w] == sum(1 for other in words if other == w)
{
  var m: [String: Int] = [:]
  for i, w in words
    invariant forall j in 0..i: words[j] in m
    invariant forall k in keys(m): m[k] == sum(1 for j in 0..i if words[j] == k)
  {
    m[w] = if w in m { m[w] + 1 } else { 1 }
  }
  m
}
fn triangle(n: Int) -> Int
  requires n >= 0
  ensures result == sum(k for k in 0..n + 1)
{
  var t = 0
  var i = 0
  while i < n
    invariant 0 <= i and i <= n
    invariant t == sum(k for k in 0..i + 1) and t * 2 == i * (i + 1)
  {
    i = i + 1
    t = t + i
  }
  assert t == n * (n + 1) // 2
  t
}
",
        &[
            ("t = t + total(xs)", "t = t + len(xs)", Code::E406, 17),
            ("t = t + x\n", "t = t + 1\n", Code::E406, 6),
            ("i = i + 1\n    t = t + i", "t = t + i\n    i = i + 1", Code::E406, 54),
            ("assert t == n * (n + 1) // 2", "assert t == n * n", Code::E407, 59),
        ],
    );
}

#[test]
fn the_same_sum_written_in_two_ways() {
    proves_unless(
        "\
struct Lot {
  item: String
  units: Int
}
fn stock(lots: [Lot], item: String) -> Int
  ensures result == sum(lot.units for lot in lots if lot.item == item and lot.units > 0)
{
  var t = 0
  for i, lot in lots
    invariant t == sum(lots[k].units for k in 0..i if 0 < lots[k].units and item == lots[k].item)
  {
    if lot.units > 0 and lot.item == item { t = t + lot.units }
  }
  t
}
fn most(lots: [Lot], item: String) -> Int
  ensures result <= sum(lot.units for lot in lots if lot.units > 0)
{
  stock(lots, item)
}
",
        &[
            ("  stock(lots, item)", "  stock(lots, item) + 1", Code::E404, 17),
            ("if lot.units > 0 and", "if lot.units > 1 and", Code::E406, 10),
        ],
    );
}

#[test]
fn sums_after_every_operation() {
    proves_unless(
        "\
struct Lot {
  item: String
  units: Int
}
struct Slot {
  due: Int?
}
fn over(xs: [Int], limit: Int) -> Int
  ensures result == sum(1 for x in xs if x > limit)
{
  var n = 0
  for i, x in xs
    invariant n == sum(1 for k in 0..i if xs[k] > limit)
  {
    if x > limit { n = n + 1 }
  }
  n
}
fn take_out(xs: [Int], at: Int) -> [Int]
  requires 0 <= at and at < len(xs)
  ensures sum(x for x in result) == sum(x for x in xs) - xs[at]
{
  remove(xs, at)
}
fn remove_if(lots: [Lot], at: Int) -> [Lot]
  requires 0 <= at and at < len(lots)
  ensures sum(l.units for l in result if l.item != \"tea\") == sum(l.units for l in lots if l.item != \"tea\") - lots[at].units or lots[at].item == \"tea\"
{
  remove(lots, at)
}
fn both(xs: [Int], ys: [Int]) -> [Int]
  ensures sum(x for x in result) == sum(x for x in xs) + sum(x for x in ys)
{
  xs + ys
}
fn insert(xs: [Int], at: Int, x: Int) -> [Int]
  requires 0 <= at and at <= len(xs)
  ensures sum(y for y in result) == sum(y for y in xs) + x
{
  xs[0..at] + [x] + xs[at..len(xs)]
}
fn front(xs: [Int], x: Int) -> [Int]
  ensures sum(y for y in result) == sum(y for y in xs) + x
{
  [x] + xs
}
fn slice(xs: [Int]) -> [Int]
  requires len(xs) > 0
  ensures sum(x for x in result) == sum(x for x in xs) - xs[0]
{
  xs[1..len(xs)]
}
fn halves(xs: [Int], at: Int) -> Int
  requires 0 <= at and at <= len(xs)
  ensures sum(x for x in xs) == sum(x for x in xs[0..at]) + sum(x for x in xs[at..len(xs)])
{
  0
}
fn in_order(xs: [Int]) -> [Int]
  ensures sum(x for x in result) == sum(x for x in xs)
{
  sort(xs)
}
fn sort_by(lots: [Lot], item: String) -> [Lot]
  ensures sum(l.units for l in result if l.item == item) == sum(l.units for l in lots if l.item == item)
{
  sort(lots, units)
}
fn map_remove(m: [String: Int], k: String) -> [String: Int]
  requires k in m
  ensures sum(result[x] for x in keys(result)) == sum(m[x] for x in keys(m)) - m[k]
{
  remove(m, k)
}
fn map_change(m: [String: Int], k: String, n: Int) -> [String: Int]
  requires k in m
  ensures sum(result[x] for x in keys(result)) == sum(m[x] for x in keys(m)) - m[k] + n
{
  var out = m
  out[k] = n
  out
}
fn backwards(xs: [Int]) -> Int
  ensures result == sum(x for x in xs)
{
  var t = 0
  var i = len(xs)
  while i > 0
    invariant 0 <= i and i <= len(xs)
    invariant t == sum(xs[k] for k in i..len(xs))
  {
    i = i - 1
    t = t + xs[i]
  }
  t
}
fn rest(xs: [Int]) -> Int
  ensures result == sum(x for x in xs)
{
  var left = xs
  var t = 0
  while len(left) > 0
    invariant t + sum(x for x in left) == sum(x for x in xs)
  {
    t = t + left[0]
    left = remove(left, 0)
  }
  t
}
fn swap(xs: [Int], i: Int, j: Int) -> [Int]
  requires 0 <= i and i < len(xs) and 0 <= j and j < len(xs)
  ensures sum(x for x in result) == sum(x for x in xs)
{
  var out = xs
  out[i] = xs[j]
  assert sum(x for x in out) == sum(x for x in xs) - xs[i] + xs[j]
  out[j] = xs[i]
  out
}
fn two(lots: [Lot]) -> Int
  ensures result == sum(l.units for l in lots)
{
  var tea = 0
  var rest = 0
  for i, l in lots
    invariant tea == sum(lots[k].units for k in 0..i if lots[k].item == \"tea\")
    invariant rest == sum(lots[k].units for k in 0..i if lots[k].item != \"tea\")
    invariant tea + rest == sum(lots[k].units for k in 0..i)
  {
    if l.item == \"tea\" { tea = tea + l.units } else { rest = rest + l.units }
  }
  tea + rest
}
fn filter(xs: [Int]) -> [Int]
  ensures sum(x for x in result) == sum(x for x in xs if x > 0)
  ensures len(result) == sum(1 for x in xs if x > 0)
{
  var out: [Int] = []
  for i, x in xs
    invariant sum(y for y in out) == sum(xs[k] for k in 0..i if xs[k] > 0)
    invariant len(out) == sum(1 for k in 0..i if xs[k] > 0)
  {
    if x > 0 { out = out + [x] }
  }
  out
}
fn some(xs: [Int]) -> Bool
  ensures result == (sum(1 for x in xs if x == 0) > 0)
{
  for i, x in xs
    invariant sum(1 for k in 0..i if xs[k] == 0) == 0
  {
    if x == 0 { return true }
  }
  false
}
fn at_most(lots: [Lot], item: String) -> Int
  requires forall l in lots: l.units >= 0
  ensures forall l in lots: l.item != item or l.units <= result
  ensures result >= 0
{
  var t = 0
  for i, l in lots
    invariant t == sum(lots[k].units for k in 0..i if lots[k].item == item)
  {
    if l.item == item { t = t + l.units }
  }
  t
}
fn maybe(xs: [Slot]) -> Int
  ensures result == sum(x.due for x in xs if x.due != nil)
{
  var t = 0
  for i, x in xs
    invariant t == sum(xs[k].due for k in 0..i if xs[k].due != nil)
  {
    let due = x.due
    if due != nil { t = t + due }
  }
  t
}
fn literal(xs: [Int]) -> Int
  ensures result == sum(1 for x in xs if x > 5)
{
  over(xs, 5)
}
assert sum(x for x in [1, 2]) == 3
",
        &[
            ("  remove(xs, at)", "  remove(xs, 0)", Code::E404, 21),
            ("  xs + ys\n", "  xs + ys + ys\n", Code::E404, 32),
            ("[x] + xs[at..len(xs)]", "[x, x] + xs[at..len(xs)]", Code::E404, 38),
            ("  xs[1..len(xs)]", "  xs[0..len(xs) - 1]", Code::E404, 49),
            ("  remove(m, k)", "  m", Code::E404, 71),
            ("  sort(lots, units)", "  sort(lots, units) + lots", Code::E404, 65),
            ("  out[j] = xs[i]", "  out[j] = xs[j]", Code::E404, 112),
            ("  over(xs, 5)", "  over(xs, 6)", Code::E404, 183),
        ],
    );
}

/// Random functions that change a list, with a random clause about sums.
struct Adder {
    random: Random,
}

impl Adder {
    fn sum(&mut self, lists: &[&str]) -> String {
        let value = self.random.pick(&["x", "x", "1", "0 - x", "x * 2", "x * x", "x % 2"]);
        let condition = self.random.pick(&["", " if x > 0", " if x == b", " if x != b", " if x > b", " if x == 1 or x == b"]);
        format!("sum({} for x in {}{})", value, self.random.pick(lists), condition)
    }

    fn clause(&mut self) -> String {
        let lists = ["result", "xs", "xs", "xs[0..a]", "xs[a..len(xs)]", "xs[0..a + 1]"];
        let mut clause = self.sum(&["result"]);
        clause.push_str(&format!(" {} ", self.random.pick(&["==", "==", "<=", ">="])));
        // Often the same sum before: if not, almost none would be true.
        let before = clause[..clause.find(')').expect("it has a sum") + 1].replace("in result", "in xs");
        clause.push_str(&if self.random.below(3) > 0 { before } else { self.sum(&lists) });
        if self.random.below(4) == 0 {
            clause.push_str(&format!(" + {}", self.sum(&lists)));
        }
        clause + self.random.pick(&["", "", " + b", " - xs[a]", " + b - xs[a]", " + 1", " + len(xs)"])
    }

    fn steps(&mut self) -> String {
        let mut steps = String::new();
        for _ in 0..1 + self.random.below(2) {
            let step = self.random.pick(&[
                "out[a] = b",
                "out[a] = out[a] + 1",
                "if xs[a] > b { out[a] = 0 }",
                "out = out + [b]",
                "out = [b] + out",
                "out = xs + out",
                "out = sort(out)",
                "out = remove(out, a)",
                "out = out[0..a]",
                "out = out[a..len(out)]",
                "out = out[0..a] + out[a + 1..len(out)]",
            ]);
            steps.push_str(&format!("  {}\n", step));
        }
        steps
    }
}

/// What the solver is told of sums (D38) is written by hand, and with something false it would
/// prove anything: no clause that it proves can be broken by any small input.
/// `AURA_FUZZ=2000 AURA_SEED=7 cargo test random_sums -- --nocapture` runs more.
#[test]
fn random_sums_that_are_proven_are_true() {
    let mut adder = Adder { random: Random::new(setting("AURA_SEED", 1)) };
    let lists = ["[0]", "[1]", "[-2]", "[1, 1]", "[2, -1]", "[0, 3]", "[-1, 2, 1]", "[3, 0, -2]", "[1, 2, 3]", "[2, 2, 1, -3]"];
    let calls: Vec<String> = lists
        .iter()
        .flat_map(|xs| (0..xs.split(',').count()).flat_map(move |a| (-2..=3).map(move |b| format!("f({}, {}, {})", a, b, xs))))
        .collect();
    let broken = |source: &str, step: usize| {
        let mut interpreter = Interpreter::capturing();
        assert!(crate::run(source, &mut interpreter).is_ok(), "{}", source);
        // What stops the code itself isn't about the clause.
        let breaks = |call: &&String| {
            crate::run(call, &mut interpreter).is_err_and(|errors| matches!(errors[0].code, Code::E403 | Code::E404))
        };
        calls.iter().step_by(step).find(breaks).cloned()
    };
    let sources: Vec<String> = (0..setting("AURA_FUZZ", 16))
        .map(|i| {
            let steps = adder.steps();
            let mut source = String::new();
            // Most clauses are false, which takes a few calls to see: some of each.
            for _ in 0..if i % 4 == 0 { 1 } else { 60 } {
                source = format!(
                    "fn f(a: Int, b: Int, xs: [Int]) -> [Int]\n  requires 0 <= a and a < len(xs)\n  ensures {}\n{{\n  var out = xs\n{}  out\n}}\n",
                    adder.clause(),
                    steps
                );
                if broken(&source, 9).is_none() {
                    break;
                }
            }
            source
        })
        .collect();
    let said = check_all(&sources, |source| {
        let found = verify(source);
        let broken = broken(source, 1);
        if let (true, Some(call)) = (found.is_empty(), &broken) {
            panic!("it is proven, but {} breaks it:\n{}", call, source);
        }
        (found.first().map(|error| error.code), broken.is_none())
    });
    let count = |what: (Option<Code>, bool)| said.iter().filter(|said| **said == what).count();
    let (proven, refuted) = (count((None, true)), count((Some(Code::E404), false)));
    println!("{} proven and {} refuted, of {}", proven, refuted, said.len());
    assert!(proven > 0 && refuted > 0);
}

//! Tests of the compiler and the VM (D22): they must do exactly what the
//! tree-walker does, down to where each error points.
//!
//! Every program in `tests.rs` runs in both (see `same_in_the_vm`). Here is
//! what depends on how the compiler works, random programs, and a benchmark.

use crate::ast::Expr;
use crate::diagnostic::{Code, Diagnostic};
use crate::interpreter::Interpreter;
use crate::verifier_tests::{Random, setting};
#[cfg(native)]
use crate::native;
use crate::bytecode::Program;
use crate::{compiler, runtime, vm};
use std::io::{Read, Write};
use std::rc::Rc;

/// What `input` reads in every program here.
pub const INPUT: &str = "3 x\r\n\n-4.5\né";

/// What a program prints, and the error that stops it.
type Outcome = (String, Option<Diagnostic>);

/// How a compiled program runs: in the VM, or as machine code.
type Runner = fn(&Program, &mut dyn Read, &mut dyn Write) -> Result<(), runtime::Stop>;

const RUNNERS: &[(&str, Runner)] = &[
    ("the VM", vm::run),
    #[cfg(native)]
    ("machine code", |program, input, out| {
        native::Code::new(program).expect("it fits").run(program, input, out)
    }),
    #[cfg(native)]
    ("machine code with few registers", |program, input, out| {
        native::Code::small(program).expect("it fits").run(program, input, out)
    }),
];

fn compiled(program: &Program, runner: Runner) -> Outcome {
    let mut out = Vec::new();
    let error = match runner(program, &mut INPUT.as_bytes(), &mut out) {
        Ok(()) => None,
        Err(runtime::Stop::Error(diagnostic)) => Some(diagnostic),
        Err(runtime::Stop::Output(e)) => panic!("{}", e),
    };
    // Machine code counts the owners of each object itself. One too many
    // is memory that is never freed, and one too few is freed while in use.
    for text in &program.constants {
        assert_eq!(Rc::strong_count(text), 1, "owners of {:?} at the end", text);
    }
    (String::from_utf8(out).unwrap(), error)
}

/// What a program does compiled, which must be the same however it runs.
#[track_caller]
fn in_every_way(items: &[Expr]) -> Outcome {
    let program = compiler::compile(items);
    let mut runners = RUNNERS.iter();
    let expected = compiled(&program, runners.next().unwrap().1);
    for (name, runner) in runners {
        assert_eq!(compiled(&program, *runner), expected, "({}, then the VM)", name);
    }
    expected
}

fn in_the_tree_walker(items: &[Expr]) -> Outcome {
    // Without contracts: the VM leaves them to the verifier.
    let mut interpreter = Interpreter::trusting();
    let error = interpreter.run(items).err();
    (interpreter.output().to_string(), error)
}

/// Run a program in both and compare. Returns what happened.
#[track_caller]
pub fn same_in_the_vm(source: &str) -> Outcome {
    let items = match crate::compile(source, &Interpreter::new()) {
        Ok(items) => items,
        Err(e) => panic!("doesn't check: {}\n{}", e[0].message, source),
    };
    let expected = in_the_tree_walker(&items);
    let program = compiler::compile(&items);
    for (name, runner) in RUNNERS {
        let got = compiled(&program, *runner);
        assert_eq!(got, expected, "({}, then tree-walker)\n{}", name, source);
    }
    expected
}

#[track_caller]
fn prints(source: &str, expected: &str) {
    assert_eq!(same_in_the_vm(source), (expected.to_string(), None));
}

/// The same, for what needs more stack than the tree-walker has in a test.
#[track_caller]
fn prints_compiled(source: &str, expected: &str) {
    let items = crate::compile(source, &Interpreter::new()).ok().unwrap();
    assert_eq!(in_every_way(&items), (expected.to_string(), None));
}

#[test]
fn a_left_side_keeps_its_value_when_the_right_one_assigns() {
    prints("var x = 1\nprint x + {\n  x = 5\n  x\n}\nprint x", "6\n5\n");
    prints("var x = 1\nx = x * 10 + {\n  x = 5\n  x\n} * x\nprint x", "35\n");
    prints("var s = \"a\"\nprint s + {\n  s = \"b\"\n  s\n} + s", "abb\n");
    prints("fn f(a: Int, b: Int) -> Int { a * 10 + b }\nvar x = 1\nprint f(x, {\n  x = 2\n  x\n})", "12\n");
    prints("var x = 1\nif x < { \n  x = 0\n  x + 1\n} { print \"less\" } else { print \"not\" }", "not\n");
}

#[test]
fn values_move_between_registers() {
    prints("var a = 1\nvar b = 2\nlet t = a\na = b\nb = t\nprint a\nprint b", "2\n1\n");
    prints("let a = 1\nvar b = a\nb = b + 1\nprint a\nprint b", "1\n2\n");
    prints("let a = {\n  let b = 2\n  let c = 3\n  c\n}\nlet d = 4\nprint a\nprint d", "3\n4\n");
    prints("var x = 1\nx = { x }\nx = if true { x } else { 0 }\nx = (x)\nprint x", "1\n");
    prints("let n = nil\nlet m = { let k = n }\nprint n\nprint n == m\nprint n != nil", "nil\ntrue\nfalse\n");
    prints("print if 1 < 2 { \"a\" } else { \"b\" }\nlet s = if 1 > 2 { \"a\" } else { \"b\" }\nprint s", "a\nb\n");
}

#[test]
fn calls_mix_every_type() {
    prints(
        "fn f(a: Int, s: String, x: Float, n: Nil, c: Bool, t: String) -> String {\n  if c { return t + s }\n  let u = f(a - 1, t, x, n, a < 2, s + \".\")\n  print a\n  print x\n  u\n}\nprint 1 + 2 * 3\nprint f(3, \"x\", 0.5, nil, false, \"y\") + \"!\"",
        "7\n1\n0.5\n2\n0.5\n3\n0.5\nx..y.!\n",
    );
}

#[test]
fn jumps_inside_expressions() {
    prints("fn f(x: Int) -> Int {\n  let y = 1 + if x > 0 { x } else { return -1 }\n  y * 2\n}\nprint f(3)\nprint f(0)", "8\n-1\n");
    prints("fn f(c: Bool) -> Int {\n  let d = c and { return 1 }\n  if d { 2 } else { 3 }\n}\nprint f(true)\nprint f(false)", "1\n3\n");
    prints("fn f(c: Bool) -> Int {\n  if c or { return 1 } { 2 } else { 3 }\n}\nprint f(true)\nprint f(false)", "2\n1\n");
    prints("fn f() -> Int {\n  while { return 7 } {}\n  8\n}\nprint f()", "7\n");
    prints("var i = 0\nwhile true {\n  i = i + 1\n  let j = i * if i == 2 { continue } else if i > 3 { break } else { 10 }\n  print j\n}\nprint i", "10\n30\n4\n");
}

#[test]
fn a_value_is_safe_when_the_other_branch_jumps_away() {
    prints("fn f(c: Bool) -> Int {\n  0 - if c { 2 } else { return 1 }\n}\nprint f(true)\nprint f(false)", "-2\n1\n");
    prints("fn f(c: Bool) -> Int {\n  0 - if c { return 1 } else { 2 }\n}\nprint f(true)\nprint f(false)", "1\n-2\n");
    prints("fn f(c: Bool) -> String {\n  let s = if c { \"a\" } else { return \"b\" }\n  let t = \"c\"\n  s + t\n}\nprint f(true)\nprint f(false)", "ac\nb\n");
}

#[test]
fn numbers_at_the_limits() {
    let (max, min) = (i64::MAX, "(-9223372036854775807 - 1)");
    for source in [
        format!("print {max} + 1"),
        format!("var x = {max}\nprint x - -1"),
        format!("let m = {min}\nprint m\nprint m // -1"),
        format!("let m = {min}\nprint m // 2\nprint -m"),
        format!("let m = {min}\nprint m - 1"),
        format!("print {max} * 2"),
        "print 3000000000 * 3000000000\nprint 3000000000 * 4000000000".to_string(),
        "let a = 1\nprint a - -2147483648\nprint a + 2147483648\nprint a < 2147483648\nprint 2147483648 < a".to_string(),
        "let z = 0\nprint 1 // z".to_string(),
        "let z = 0\nprint 1 / z".to_string(),
        "let z = 0.0\nprint 1 // z".to_string(),
        "let h = 1e308 * 10.0\nprint h\nprint h - h\nprint h - h == h - h\nif h - h < 1.0 { print 1 }".to_string(),
        "let h = 1e308 * 10.0\nprint h <= h\nif h - h <= 1.0 { print 1 }".to_string(),
        "let h = 1e308 * 10.0\nprint 1.0 <= h - h".to_string(),
        "print -0.0\nprint 0.0 == -0.0\nprint -7 // 2\nprint 7 // -2\nprint -7.5 // 2\nprint 1 == 1.0".to_string(),
    ] {
        same_in_the_vm(&source);
    }
}

#[test]
fn deep_calls_stop_at_the_same_place() {
    let source = "fn down(n: Int) -> Int {\n  if n == 0 { 0 } else { 1 + down(n - 1) }\n}\nprint down(9999)";
    let items = crate::compile(source, &Interpreter::new()).unwrap();
    assert_eq!(in_every_way(&items), ("9999\n".to_string(), None));
    let items = crate::compile(&source.replace("9999", "10000"), &Interpreter::new()).unwrap();
    assert_eq!(in_every_way(&items).1.unwrap().code, Code::E304);
}

/// More registers than fit in one instruction, or in the pages of one.
#[test]
fn a_function_can_be_large() {
    let numbers: Vec<String> = (0..6000).map(|n| n.to_string()).collect();
    let texts: Vec<String> = numbers.iter().map(|n| format!("\"{}\"", n)).collect();
    let source = format!(
        "fn f(n: Int) -> Int {{\n  let xs = [{}]\n  let ys = [{}]\n  if n > 0 {{ xs[n] + f(n - 1) }} else {{ len(ys) + int(ys[5999]) }}\n}}\nprint f(20)",
        numbers.join(", "),
        texts.join(", ")
    );
    prints_compiled(&source, "12209\n");
}

/// On Arm, jumps with a condition reach 1 MB. The program still runs, in the VM.
#[test]
#[cfg(all(native, target_arch = "aarch64"))]
fn code_that_is_too_long_is_left_to_the_vm() {
    let source = |lines| {
        format!("var n = 0\nfor i in 0..2 {{\n{}}}\nprint n", "  n = n * 3 // 7 + i\n".repeat(lines))
    };
    let code = |lines| {
        let items = crate::compile(&source(lines), &Interpreter::new()).ok().unwrap();
        native::Code::new(&compiler::compile(&items))
    };
    assert!(code(100).is_some());
    assert!(code(50_000).is_none());
}

/// A call must leave the caller's numbers as they were, and find its own.
#[test]
fn calls_keep_the_numbers_of_the_caller() {
    prints(
        "\
fn many(a: Int, b: Float, c: Int, d: Float, e: Int, f: Float, g: Int, h: Float, i: Int, j: Float, k: Int) -> Float {
  if a == 0 { return b + d + f + h + j + c + e + g + i + k }
  let below = many(a - 1, b + 0.5, c, d, e + 1, f, g, h, i, j * 2.0, k - 1)
  below + a * 1000 + b * 100 + c * 10 + d + e + f + g + h + i + j + k
}
print many(3, 0.5, 1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5)",
        "6486.5\n",
    );
    // Deep enough for the objects of the calls to need more room.
    let source = "fn last(n: Int, x: Float, s: String) -> String {\n  if n == 0 { s + str(x) } else { last(n - 1, x + 0.5, s) }\n}\nprint last(5000, 0.0, \"at \")";
    prints_compiled(source, "at 2500.0\n");
}

/// Changing a list never changes another one that was the same.
#[test]
fn a_shared_list_is_copied_to_change_it() {
    prints(
        "\
fn changed(xs: [Int]) -> [Int] {
  var ys = xs
  ys[0] = 9
  ys = ys + [8]
  ys
}
var a = [1, 2] + [3]
let b = a
a[1] = 7
print a
print b
print changed(a)
print a
var g = [b, b]
g[0][0] = 5
g = g + [a]
let h = g
g[1] = a
print g
print h
print b",
        "[1, 7, 3]\n[1, 2, 3]\n[9, 7, 3, 8]\n[1, 7, 3]\n[[5, 2, 3], [1, 7, 3], [1, 7, 3]]\n[[5, 2, 3], [1, 2, 3], [1, 7, 3]]\n[1, 2, 3]\n",
    );
}

#[test]
fn lists_and_registers() {
    // A list read before the right side changes its variable.
    prints("var xs = [1]\nprint xs + {\n  xs = [2]\n  xs\n}\nprint xs", "[1, 2]\n[2]\n");
    prints("var xs = [1, 2]\nprint xs[{\n  xs = [3]\n  1\n}]", "2\n");
    prints("var xs = [1, 2]\nvar i = 0\nxs[i] = {\n  i = 1\n  xs = [5, 6]\n  9\n}\nprint xs", "[9, 6]\n");
    prints("var g = [[1], [2]]\ng[0] = g[1]\ng[0] = g[0] + g[1]\nprint g", "[[2, 2], [2]]\n");
    prints("var xs = [\"a\"]\nxs = xs + { let ys = xs + xs\n ys }\nprint xs", "[\"a\", \"a\", \"a\"]\n");
    prints("fn f(c: Bool) -> [Int] {\n  var xs = [1]\n  xs = xs + [if c { return xs } else { 2 }]\n  xs\n}\nprint f(true)\nprint f(false)", "[1]\n[1, 2]\n");
    prints("for row in [[1, 2], [3]] {\n  for x in row {\n    if x == 2 { break }\n    print x\n  }\n}", "1\n3\n");
}

/// Adding an item must not copy the list, whatever happens around it. With a
/// copy each time, this would copy 20,000 million items. The tree-walker
/// does copy it, so this runs only in the VM.
#[test]
fn a_list_grows_where_it_is() {
    let source = "\
fn total(xs: [Int]) -> Int { len(xs) }
fn same(xs: [Int]) -> [Int] { xs }
var xs: [Int] = []
var g = [[0], [0]]
for i in 0..200000 {
  xs = xs + [i]
  g[1] = g[1] + [i]
  g[0][0] = g[0][0] + len(g[1])
  let n = total(xs) + len(same(xs)) + len({
    let ys = xs
    ys
  })
  if xs == [n] or g[1] == [n] { print n }
  xs[i] = xs[i] + 1
}
print len(xs)
print xs[199999]
print g[0][0]
";
    let items = crate::compile(source, &Interpreter::new()).ok().unwrap();
    let expected = "200000\n200000\n20000300000\n".to_string();
    assert_eq!(in_every_way(&items), (expected, None));
}

#[test]
fn text_and_registers() {
    prints("print input()\nprint input() == input()", "[\"3 x\", \"\", \"-4.5\", \"é\"]\ntrue\n");
    prints("var lines = input()\nlines[0] = \"new\"\nprint lines[0] + input()[0]", "new3 x\n");
    prints("var s = \"a b\"\nvar n = 0\ns = str(split(s, \" \"))\nn = len(split(s, \"\"))\nprint s + str(n)", "[\"a\", \"b\"]10\n");
    prints("var s = \"a-b\"\nprint split(s, {\n  s = \"b\"\n  \"-\"\n})\nprint s", "[\"a\", \"b\"]\nb\n");
    prints("var s = \"1\"\nlet t = str(s)\ns = s + str(t)\nprint t + s", "111\n");
    prints("fn f(s: String) -> Int { int(s) + 1 }\nprint f(\"4\") + f(str(5))", "11\n");
    prints("fn f() -> Int {\n  let s = str({ return 7 })\n  8\n}\nprint f()", "7\n");
}

#[test]
fn maps_and_registers() {
    // A map read before the right side changes its variable.
    prints("var m = [1: 1]\nprint m == {\n  m = [2: 2]\n  m\n}\nprint m", "false\n[2: 2]\n");
    prints("var m = [1: 1, 2: 2]\nprint m[{\n  m = [3: 3]\n  1\n}]", "1\n");
    prints("var m = [1: 1]\nvar k = 1\nm[k] = {\n  k = 2\n  m = [5: 5]\n  9\n}\nprint m", "[5: 5, 1: 9]\n");
    prints("var m = [1: [1], 2: [2]]\nm[1] = m[2]\nm[1] = m[1] + m[2]\nprint m", "[1: [2, 2], 2: [2]]\n");
    prints("var m = [1: 2]\nm = [1: m[1] + 1, 2: m[1]]\nprint m", "[1: 3, 2: 2]\n");
    prints("var s = \"a\"\nprint [s: {\n  s = \"b\"\n  s\n}, s: s]", "[\"a\": \"b\", \"b\": \"b\"]\n");
    // A pair that jumps away: there is never a map.
    prints("fn f() -> Int {\n  let m = [1: 2, 3: { return 7 }]\n  8\n}\nprint f()", "7\n");
    prints("fn f(c: Bool) -> [Int: Int] {\n  [1: if c { return [:] } else { 2 }]\n}\nprint f(true)\nprint f(false)", "[:]\n[1: 2]\n");
    prints("print if 1 in [1: 2] and not 3 in [1: 2] { \"yes\" } else { \"no\" }", "yes\n");
}

/// Sorting, removing and slices, when the result goes where the list was and
/// when someone else has it.
#[test]
fn sorting_and_removing_in_registers() {
    prints("var xs = [3, 1, 2]\nlet old = xs\nxs = sort(xs)\nprint xs\nxs = remove(xs, 0)\nprint xs + old", "[1, 2, 3]\n[2, 3, 3, 1, 2]\n");
    prints("var xs = [\"b\", \"a\"]\nprint sort(xs) + xs[1..2] + remove(xs, 0)", "[\"a\", \"b\", \"a\", \"a\"]\n");
    prints("print sort([0.5, -0.0, 0.0, -1.0])", "[-1.0, -0.0, 0.0, 0.5]\n");
    prints("var xs = [1, 2, 3]\nprint xs[{\n  xs = [4]\n  1\n}..{\n  xs = []\n  3\n}]", "[2, 3]\n");
    prints("var i = 1\nprint [1, 2, 3][i..{\n  i = 0\n  2\n}]", "[2]\n");
    prints("var xs = [[1], [2]]\nxs[0] = remove(xs[1], 0)\nprint xs[0..2]", "[[], [2]]\n");
    prints("var m = [1: 10, 2: 20, 3: 30]\nlet old = m\nm = remove(m, 1)\nm[1] = 11\nm[3] = m[3] + 1\nprint m\nprint old", "[2: 20, 3: 31, 1: 11]\n[1: 10, 2: 20, 3: 30]\n");
    prints("var m = [\"a\": [1], \"b\": [2]]\nm = remove(m, \"a\")\nprint m[\"b\"]\nprint \"a\" in m\nprint len(remove(m, \"b\"))", "[2]\nfalse\n0\n");
    prints("var m = [true: 1, false: 2]\nlet ks = keys(m)\nm = remove(m, true)\nprint ks\nprint keys(m)", "[true, false]\n[false]\n");
    prints("fn f() -> [Int] {\n  let xs = [1, 2][0..{ return [7] }]\n  xs\n}\nprint f()", "[7]\n");
}

/// A queue and a map that lose what they have, one by one, without copies.
#[test]
fn removing_makes_no_copies() {
    let source = "\
var q: [Int] = []
var m: [Int: Int] = [:]
for i in 0..60000 {
  q = q + [i]
  m[i] = i
}
var total = 0
for i in 0..60000 {
  q = remove(q, len(q) - 1)
  if i % 100 == 0 { m = remove(m, 59999 - i) }
  total = total + len(q) + len(m)
}
print total
";
    let items = crate::compile(source, &Interpreter::new()).ok().unwrap();
    assert_eq!(in_every_way(&items).1, None);
}

/// Like lists, a map changes where it is, whatever happens around it.
#[test]
fn a_map_grows_where_it_is() {
    let source = "\
fn total(m: [Int: Int]) -> Int { len(m) }
var m: [Int: Int] = [:]
var g = [\"a\": [0: 0], \"b\": [0: 0]]
var rows = [\"a\": [0]]
for i in 0..100000 {
  m[i] = i
  m[i] = m[i] + total(m)
  g[\"a\"][i] = i
  g[\"b\"][0] = g[\"b\"][0] + len(g[\"a\"])
  rows[\"a\"] = rows[\"a\"] + [i]
  let n = {
    let copy = m
    len(copy)
  }
  if n < 0 or i in g[\"b\"] and i > 0 { print n }
}
print len(m)
print m[99999]
print g[\"b\"]
print len(rows[\"a\"])
";
    let items = crate::compile(source, &Interpreter::new()).ok().unwrap();
    let expected = "100000\n199999\n[0: 5000050000]\n100001\n".to_string();
    assert_eq!(in_every_way(&items), (expected, None));
}

#[test]
fn a_struct_changes_where_it_is() {
    // A copy on each turn would take forever: each struct holds a long list.
    let source = "\
struct Row {
  items: [Int]
  total: Int
}
struct Table {
  rows: [Row]
  last: Row
}
fn total(t: Table) -> Int { t.last.total }
var row = Row(items: [], total: 0)
for i in 0..200000 {
  row.items = row.items + [i]
  row.items[i] = row.items[i] + 1
  row.total = row.total + row.items[i]
}
var t = Table(rows: [row, row], last: row)
row.items = []
for i in 0..200000 {
  t.last.items[i] = 0
  t.last.total = t.last.total - 1
  t.rows[1].items[i] = t.last.items[i] + total(t) % 2
  t.rows[1].total = i
}
print t.rows[0].total
print t.last.total
print t.rows[1].total + len(t.last.items) + t.rows[1].items[7]
";
    prints_compiled(source, "20000100000\n19999900000\n399999\n");
    // Adding to another field isn't adding to this one.
    let source = "\
struct S {
  a: [Int]
  b: [Int]
}
var s = S(a: [1], b: [2, 3])
s.a = s.b + [4]
print s
";
    prints_compiled(source, "S(a: [2, 3, 4], b: [2, 3])\n");
}

#[test]
fn changing_what_may_be_missing_in_place() {
    let source = "\
struct Lot {
  name: String
  bids: [Int]
  next: Point?
  tags: [String: Int]?
}
struct Point {
  x: Int
  y: Int
}
fn bid(lot: Lot?, amount: Int) -> Lot? {
  var now = lot
  if now != nil {
    let before = now
    now.bids = now.bids + [amount]
    now.bids[0] = 7
    if now.next != nil {
      let point = now.next
      now.next.x = now.next.x + 1
      print point
    }
    if now.tags == nil { now.tags = [:] }
    if now.tags != nil { now.tags[now.name] = amount }
    print before
  }
  now
}
let lot = Lot(name: \"x\", bids: [1], next: Point(x: 5, y: 6), tags: nil)
print bid(lot, 3)
print bid(Lot(name: \"\", bids: [1, 2], next: nil, tags: [\"a\": 1]), 4)
print bid(nil, 3)
print lot
var top: Lot? = nil
for i in 0..3 {
  if top == nil { top = Lot(name: \"top\", bids: [], next: nil, tags: nil) }
  top.bids = top.bids + [i, i]
}
print top
";
    assert_eq!(same_in_the_vm(source).1, None);
    let (output, _) = same_in_the_vm(source);
    assert!(output.contains("Lot(name: \"x\", bids: [7, 3], next: Point(x: 6, y: 6), tags: [\"x\": 3])"), "{}", output);
    assert!(output.ends_with("\nLot(name: \"top\", bids: [0, 0, 1, 1, 2, 2], next: nil, tags: nil)\n"), "{}", output);
}

#[test]
fn values_that_may_be_missing() {
    // Of every type, in a variable, a field, a list, a map, a parameter and a result.
    let source = "\
struct All {
  i: Int?
  f: Float?
  b: Bool?
  t: String?
  xs: [Int]?
  m: [String: Int?]
}
fn same(a: All?) -> All? { a }
fn first(xs: [Int?], n: Int, x: Float?) -> Int? { if n < len(xs) { xs[n] } else { nil } }
let none = All(i: nil, f: nil, b: nil, t: nil, xs: nil, m: [:])
var all = All(i: -3, f: 2.5, b: false, t: \"nil\", xs: [], m: [\"a\": nil, \"b\": 1])
print [none, all]
print same(nil)
print same(all) == all
print all.i == none.i
print none.i == none.i
print all.f == 2.5
print all.b == false
print none.b == false
print all.t == \"nil\"
print all == none
print first([4, nil], 0, 1.5)
print first([4, nil], 1, nil)
print first([4, nil], 2, nil)
print [all.i, nil] == [-3, nil]
print all.m == [\"b\": 1, \"a\": nil]
print all.m == [\"b\": 1, \"a\": 0]
let nan: Float? = 1e308 * 10.0 - 1e308 * 10.0
print nan == nan
all.xs = nil
all.m[\"a\"] = 7
all.i = if all.i != nil { all.i * 2 } else { 0 }
print all
let shown: [Int?] = [all.i, nil]
print str(shown)
";
    let expected = "\
[All(i: nil, f: nil, b: nil, t: nil, xs: nil, m: [:]), All(i: -3, f: 2.5, b: false, t: \"nil\", xs: [], m: [\"a\": nil, \"b\": 1])]
nil
true
false
true
true
true
false
true
false
4
nil
nil
true
true
false
false
All(i: -6, f: 2.5, b: false, t: \"nil\", xs: nil, m: [\"a\": 7, \"b\": 1])
[-6, nil]
";
    prints(source, expected);
    // A copy on each turn would take forever.
    let source = "\
struct S {
  xs: [Int]?
}
var xs: [Int]? = []
var s = S(xs: [])
var last: Int? = nil
for i in 0..200000 {
  if xs != nil { xs = xs + [i] }
  if s.xs != nil { s.xs = s.xs + [i] }
  last = if last == nil { i } else { last + 1 }
}
if xs != nil and s.xs != nil { print len(xs) + len(s.xs) }
print last
";
    prints_compiled(source, "400000\n199999\n");
}

// --- Random programs ---

/// A list's type comes `LIST` after the one of its items. Then come the maps, the
/// structs and a list of one of them and, last, what can be `nil` or holds it.
const TYPES: [&str; 26] = [
    "Int",
    "Float",
    "Bool",
    "String",
    "[Int]",
    "[Float]",
    "[Bool]",
    "[String]",
    "[[Int]]",
    "[Int: Int]",
    "[String: Int]",
    "[Bool: String]",
    "[String: [Int]]",
    "[Int: [Int: Int]]",
    "[String: S]",
    "S",
    "T",
    "[S]",
    "Int?",
    "Float?",
    "Bool?",
    "String?",
    "[Int]?",
    "S?",
    "[Int?]",
    "[String: Int?]",
];
const LIST: usize = 4;
const MAP: usize = 9;
/// The types of the keys and the values of each map.
const PAIRS: [(usize, usize); 6] = [(0, 0), (3, 0), (2, 3), (3, 4), (0, 9), (3, STRUCT)];
const STRUCT: usize = 15;
const STRUCTS: usize = 17;
const MAYBE: usize = 18;
/// The type of each one without its `?`.
const SURE: [usize; 6] = [0, 1, 2, 3, 4, STRUCT];
const LIST_OF_MAYBES: usize = 24;
const MAP_OF_MAYBES: usize = 25;
/// The fields of each struct.
const FIELDS: [&[(&str, usize)]; 2] = [
    &[("n", 0), ("x", 1), ("t", 3), ("xs", 4), ("b", 2), ("o", MAYBE), ("os", MAYBE + 4)],
    &[("s", 15), ("b", 2), ("m", 9), ("ss", 17), ("n", 0), ("o", MAYBE + 1), ("s2", MAYBE + 5)],
];

/// Writes programs that use every type, with blocks, assignments and jumps
/// in the middle of expressions.
struct Writer {
    random: Random,
    /// The variables in scope: name, type and whether they can change.
    names: Vec<(String, usize, bool)>,
    count: usize,
    /// How many functions can be called: only earlier ones, so calls end.
    functions: Vec<(Vec<usize>, usize)>,
    returns: Option<usize>,
    in_loop: bool,
}

impl Writer {
    fn name(&mut self, ty: usize, mutable: bool) -> String {
        self.count += 1;
        let name = format!("v{}", self.count);
        self.names.push((name.clone(), ty, mutable));
        name
    }

    fn known(&mut self, ty: usize, mutable: bool) -> Option<String> {
        let names: Vec<&str> = self
            .names
            .iter()
            .filter(|(_, other, can_change)| *other == ty && (*can_change || !mutable))
            .map(|(name, _, _)| name.as_str())
            .collect();
        (!names.is_empty()).then(|| self.random.pick(&names).to_string())
    }

    fn literal(&mut self, ty: usize) -> String {
        let options: &[&str] = match ty {
            0 => &["0", "1", "2", "-1", "7", "-3", "5000000000", "9223372036854775807"],
            1 => &["0.0", "0.5", "-2.0", "3.25", "1e300"],
            2 => &["true", "false"],
            MAYBE.. => return self.maybe(ty, 0),
            STRUCT.. => return self.made(ty, 0),
            MAP.. => return self.map(ty, 0),
            LIST.. => return self.list(ty, 0),
            _ => &["\"\"", "\"a\"", "\"é\\n\"", "\"12\"", "\"-3.5\"", "\"a b\""],
        };
        self.random.pick(options).to_string()
    }

    fn list(&mut self, ty: usize, depth: u32) -> String {
        let items: Vec<String> = (0..self.random.below(4))
            .map(|_| self.expr(ty - LIST, depth))
            .collect();
        format!("[{}]", items.join(", "))
    }

    fn map(&mut self, ty: usize, depth: u32) -> String {
        let (_, value) = PAIRS[ty - MAP];
        let pairs: Vec<String> = (0..self.random.below(4))
            .map(|_| format!("{}: {}", self.key(ty, depth), self.expr(value, depth)))
            .collect();
        match pairs.is_empty() {
            true => "[:]".to_string(),
            false => format!("[{}]", pairs.join(", ")),
        }
    }

    /// What can be `nil`, or a list or a map of that.
    fn maybe(&mut self, ty: usize, depth: u32) -> String {
        let count = self.random.below(4);
        if ty == LIST_OF_MAYBES {
            let items: Vec<String> = (0..count).map(|_| self.expr(MAYBE, depth)).collect();
            return format!("[{}]", items.join(", "));
        }
        if ty == MAP_OF_MAYBES {
            // Its keys are those of `[String: Int]`.
            let pairs: Vec<String> =
                (0..count).map(|_| format!("{}: {}", self.key(MAP + 1, 0), self.expr(MAYBE, depth))).collect();
            return if pairs.is_empty() { "[:]".to_string() } else { format!("[{}]", pairs.join(", ")) };
        }
        match count {
            0 => "nil".to_string(),
            _ => self.expr(SURE[ty - MAYBE], depth),
        }
    }

    /// A value of this type that comes from something that could be `nil`.
    fn checked(&mut self, ty: usize, depth: u32) -> Option<String> {
        let at = SURE.iter().position(|sure| *sure == ty)?;
        let name = match self.random.below(4) {
            0 if ty == 0 => format!("{}.o", self.known(STRUCT, false)?),
            0 if ty == 4 => format!("{}.os", self.known(STRUCT, false)?),
            0 if ty == STRUCT => format!("{}.s2", self.known(STRUCT + 1, false)?),
            _ => self.known(MAYBE + at, false)?,
        };
        let other = self.expr(ty, depth);
        Some(match self.random.below(4) {
            0 => format!("(if {name} == nil {{ {other} }} else {{ {name} }})"),
            1 if ty == 0 => format!("(if {name} != nil and {name} > 1 {{ {name} - 1 }} else {{ {other} }})"),
            2 if ty == 4 => format!("(if nil == {name} or len({name}) == 0 {{ {other} }} else {{ {name} + [{name}[0]] }})"),
            _ => format!("(if {name} != nil {{ {name} }} else {{ {other} }})"),
        })
    }

    /// Something of a type with `?`.
    fn uncertain(&mut self, ty: usize, depth: u32) -> Option<String> {
        Some(match (ty, self.random.below(6)) {
            (MAYBE, 0) => format!("{}[{}]", self.known(LIST_OF_MAYBES, false)?, self.index(depth)),
            (MAYBE, 1) => {
                let (map, key) = (self.known(MAP_OF_MAYBES, false)?, self.key(MAP + 1, 0));
                format!("(if {key} in {map} {{ {map}[{key}] }} else {{ nil }})")
            }
            (LIST_OF_MAYBES, 0 | 1) => format!("{} + {}", self.known(ty, false)?, self.maybe(ty, depth)),
            (LIST_OF_MAYBES, 2) => format!("remove({}, {})", self.known(ty, false)?, self.index(depth)),
            (LIST_OF_MAYBES, 3) => format!("{}[{}..1]", self.known(ty, false)?, self.index(depth)),
            (MAP_OF_MAYBES, 0) => {
                let (map, key) = (self.known(ty, false)?, self.key(MAP + 1, 0));
                format!("(if {key} in {map} {{ remove({map}, {key}) }} else {{ {map} }})")
            }
            _ => self.maybe(ty, depth),
        })
    }

    /// A change of something with `?`, or something that checks it first.
    fn change_maybe(&mut self, depth: u32) -> Option<String> {
        Some(match self.random.below(6) {
            0 => format!("{}[{}] = {}", self.known(LIST_OF_MAYBES, true)?, self.index(depth), self.expr(MAYBE, depth)),
            1 => {
                let name = self.known(LIST_OF_MAYBES, true)?;
                format!("{name} = {name} + [{}]", self.expr(MAYBE, depth))
            }
            2 => {
                format!("{}[{}] = {}", self.known(MAP_OF_MAYBES, true)?, self.key(MAP + 1, 0), self.expr(MAYBE, depth))
            }
            3 => {
                // Adding to a list that could be `nil`, where it is.
                let name = match self.random.below(2) {
                    0 => format!("{}.os", self.known(STRUCT, true)?),
                    _ => self.known(MAYBE + 4, true)?,
                };
                format!("if {name} != nil {{ {name} = {name} + {} }} else {{ {name} = [1] }}", self.list(4, 0))
            }
            _ => {
                // Inside, it is one more name that never changes.
                let at = self.random.below(SURE.len() as u64) as usize;
                let name = self.known(MAYBE + at, false)?;
                let i = self.names.iter().position(|(other, ..)| *other == name)?;
                let was = std::mem::replace(&mut self.names[i], (name.clone(), SURE[at], false));
                let block = self.block(depth);
                self.names[i] = was;
                format!("if {name} != nil {block}")
            }
        })
    }

    /// A struct, with its fields in any order, or a list of them.
    fn made(&mut self, ty: usize, depth: u32) -> String {
        if ty == STRUCTS {
            let count = self.random.below(4);
            let items: Vec<String> = (0..count).map(|_| self.expr(STRUCT, depth)).collect();
            return format!("[{}]", items.join(", "));
        }
        let fields = FIELDS[ty - STRUCT];
        let first = self.random.below(fields.len() as u64) as usize;
        let fields: Vec<String> = (0..fields.len())
            .map(|i| fields[(first + i) % fields.len()])
            .map(|(name, ty)| format!("{}: {}", name, self.expr(ty, depth)))
            .collect();
        format!("{}({})", TYPES[ty], fields.join(", "))
    }

    /// A struct, or something inside one, that has a field of this type.
    fn field(&mut self, ty: usize, depth: u32) -> Option<String> {
        let all = (0..2).flat_map(|of| FIELDS[of].iter().map(move |field| (STRUCT + of, *field)));
        let fine: Vec<_> = all.filter(|(_, (_, other))| *other == ty).collect();
        if fine.is_empty() {
            return None;
        }
        let (of, (field, _)) = fine[self.random.below(fine.len() as u64) as usize];
        let from = match self.random.below(6) {
            0 if depth > 0 => self.expr(of, depth - 1),
            1 if of == STRUCT => format!("{}[{}]", self.known(STRUCTS, false)?, self.index(0)),
            2 if of == STRUCT => format!("{}.s", self.known(STRUCT + 1, false)?),
            3 if of == STRUCT => format!("{}.ss[{}]", self.known(STRUCT + 1, false)?, self.index(0)),
            _ => self.known(of, false)?,
        };
        Some(format!("{}.{}", from, field))
    }

    /// `e.f = v` in its different forms.
    fn change_struct(&mut self, depth: u32) -> Option<String> {
        let mut place = match self.random.below(3) {
            0 => format!("{}[{}]", self.known(STRUCTS, true)?, self.index(depth)),
            1 => self.known(STRUCT, true)?,
            _ => {
                let name = self.known(STRUCT + 1, true)?;
                let (field, ty) = FIELDS[1][self.random.below(7) as usize];
                match (field, self.random.below(4)) {
                    ("s", 1..) => format!("{}.s", name),
                    ("ss", 0) => return Some(format!("{name}.ss = {name}.ss + {}", self.made(STRUCTS, 0))),
                    ("ss", 1..) => format!("{}.ss[{}]", name, self.index(depth)),
                    ("m", 1..) => {
                        return Some(format!("{}.m[{}] = {}", name, self.key(MAP, depth), self.expr(0, depth)));
                    }
                    _ => return Some(format!("{}.{} = {}", name, field, self.expr(ty, depth))),
                }
            }
        };
        let (field, ty) = FIELDS[0][self.random.below(7) as usize];
        place = format!("{}.{}", place, field);
        Some(match (field, self.random.below(4)) {
            ("n", 0) => format!("{place} = {place} - {}", self.expr(0, 0)),
            ("xs", 0) => format!("{}[{}] = {}", place, self.index(depth), self.expr(0, depth)),
            ("xs", 1 | 2) => format!("{place} = {place} + {}", self.list(4, depth)),
            _ => format!("{} = {}", place, self.expr(ty, depth)),
        })
    }

    /// One of a few keys, so they are often in the map.
    fn key(&mut self, map: usize, depth: u32) -> String {
        let (ty, _) = PAIRS[map - MAP];
        if depth > 0 && self.random.below(8) == 0 {
            return self.expr(ty, depth - 1);
        }
        let options: &[&str] = match ty {
            0 => &["0", "1", "2", "-1"],
            2 => &["true", "false"],
            _ => &["\"\"", "\"a\"", "\"b\"", "(\"\" + \"a\")"],
        };
        self.random.pick(options).to_string()
    }

    /// A map in scope whose keys or values pass a test.
    fn known_map(&mut self, mutable: bool, test: impl Fn((usize, usize)) -> bool) -> Option<(String, usize)> {
        let types: Vec<usize> = (0..PAIRS.len()).filter(|&i| test(PAIRS[i])).collect();
        if types.is_empty() {
            return None;
        }
        let ty = MAP + types[self.random.below(types.len() as u64) as usize];
        Some((self.known(ty, mutable)?, ty))
    }

    /// `m[k]`, mostly after making sure that it is there.
    fn value(&mut self, ty: usize, depth: u32) -> Option<String> {
        let (name, map) = self.known_map(false, |(_, value)| value == ty)?;
        let key = self.key(map, depth);
        Some(match self.random.below(4) {
            0 => format!("{}[{}]", name, key),
            _ => format!("(if {key} in {name} {{ {name}[{key}] }} else {{ {} }})", self.expr(ty, depth)),
        })
    }

    /// A call to one of the functions about text that gives this type.
    fn text(&mut self, ty: usize, d: u32) -> Option<String> {
        let any = self.random.below(TYPES.len() as u64) as usize;
        let separator = self.random.pick(&["\"\"", "\" \"", "\"a\"", "\"2\""]);
        Some(match (ty, self.random.below(3)) {
            (0, 0) => format!("int({})", self.expr(1, d)),
            (0, 1) => format!("int(str({}))", self.expr(0, d)),
            (0, _) => {
                let text = self.known(3, false)?;
                format!("(if is_int({text}) {{ int({text}) }} else {{ {} }})", self.expr(0, d))
            }
            (1, 0) => format!("float({})", self.expr(0, d)),
            (1, 1) => format!("float(str({}))", self.expr(1, d)),
            (1, _) => {
                let text = self.known(3, false)?;
                format!("(if is_float({text}) {{ float({text}) }} else {{ {} }})", self.expr(1, d))
            }
            (2, 0) => format!("is_int({})", self.expr(3, d)),
            (2, _) => format!("is_float({})", self.expr(3, d)),
            (3, 0) => format!("join({}, {})", self.expr(7, d), self.expr(3, d)),
            (3, _) if (MAYBE..LIST_OF_MAYBES).contains(&any) => return None,
            (3, _) => format!("str({})", self.known(any, false)?),
            (7, 0) => "input()".to_string(),
            (7, _) => format!("split({}, {})", self.expr(3, d), separator),
            _ => return None,
        })
    }

    /// `m[k] = v` in its different forms.
    fn change_map(&mut self, depth: u32) -> Option<String> {
        let (name, map) = self.known_map(true, |_| true)?;
        let (_, value) = PAIRS[map - MAP];
        let key = self.key(map, depth);
        let guard = match self.random.below(4) {
            0 => format!("{} = {{ {}\n {} }}\n", name, "print 0", name),
            _ => format!("if not ({} in {}) {{ {}[{}] = {} }}\n", key, name, name, key, self.expr(value, depth)),
        };
        Some(match (value, self.random.below(3)) {
            (_, 0) => format!("{}[{}] = {}", name, key, self.expr(value, depth)),
            (0, _) => format!("{guard}{name}[{key}] = {name}[{key}] - {}", self.expr(0, 0)),
            (3, _) => format!("{guard}{name}[{key}] = {name}[{key}] + {}", self.expr(3, 0)),
            (4, 1) => format!("{guard}{name}[{key}][{}] = {}", self.index(depth), self.expr(0, depth)),
            (4, _) => format!("{guard}{name}[{key}] = {name}[{key}] + {}", self.list(4, depth)),
            (9, _) => format!("{guard}{name}[{key}][{}] = {}", self.key(MAP, depth), self.expr(0, depth)),
            (_, 1) => format!("{guard}{name}[{key}].n = {}", self.expr(0, depth)),
            _ => format!("{guard}{name}[{key}].xs = {name}[{key}].xs + {}", self.list(4, depth)),
        })
    }

    /// Mostly in range: a list has around three items.
    fn index(&mut self, depth: u32) -> String {
        match self.random.below(12) {
            0 if depth > 0 => self.expr(0, depth - 1),
            1 => "2".to_string(),
            2..=4 => "1".to_string(),
            _ => "0".to_string(),
        }
    }

    fn expr(&mut self, ty: usize, depth: u32) -> String {
        if depth == 0 || self.random.below(5) == 0 {
            return match self.known(ty, false) {
                Some(name) if self.random.below(4) > 0 => name,
                _ => self.literal(ty),
            };
        }
        let d = depth - 1;
        if self.random.below(8) == 0
            && let Some(field) = self.field(ty, d)
        {
            return field;
        }
        if self.random.below(10) == 0
            && let Some(value) = self.checked(ty, d)
        {
            return value;
        }
        match self.random.below(12) {
            0 | 1 => {
                let condition = self.expr(2, d);
                let (a, b) = (self.branch(ty, d), self.branch(ty, d));
                format!("(if {} {} else {})", condition, a, b)
            }
            2 => format!("({})", self.branch(ty, d)),
            3 | 4 => {
                let callable: Vec<usize> = (0..self.functions.len())
                    .filter(|&i| self.functions[i].1 == ty)
                    .collect();
                if callable.is_empty() {
                    return self.expr(ty, d);
                }
                let i = callable[self.random.below(callable.len() as u64) as usize];
                let params = self.functions[i].0.clone();
                let args: Vec<String> = params.into_iter().map(|ty| self.expr(ty, d)).collect();
                format!("f{}({})", i, args.join(", "))
            }
            6 if self.random.below(2) == 0 => match self.text(ty, d) {
                Some(call) => call,
                None => self.expr(ty, d),
            },
            5 if self.random.below(2) == 0 => match self.value(ty, d) {
                Some(value) => value,
                None => self.expr(ty, d),
            },
            5 | 6 if ty + LIST < MAP => {
                // `[]` alone has no type to index.
                match self.known(ty + LIST, false) {
                    Some(list) => format!("{}[{}]", list, self.index(d)),
                    None => self.expr(ty, d),
                }
            }
            _ => match ty {
                0 => {
                    let op = self.random.pick(&["+", "-", "*", "//", "%", "+", "-"]);
                    let list = LIST + self.random.below(10) as usize;
                    match self.random.below(8) {
                        0 => format!("(-{})", self.expr(0, d)),
                        1 => match self.known(list, false) {
                            Some(list) => format!("len({})", list),
                            None => format!("len([{}])", self.expr(0, d)),
                        },
                        _ => format!("({} {} {})", self.expr(0, d), op, self.expr(0, d)),
                    }
                }
                1 => {
                    let op = self.random.pick(&["+", "-", "*", "/", "//"]);
                    let (a, b) = match self.random.below(3) {
                        0 => (0, 1),
                        1 => (1, 0),
                        _ => (1, 1),
                    };
                    format!("({} {} {})", self.expr(a, d), op, self.expr(b, d))
                }
                2 => match self.random.below(7) {
                    0 => format!("(not {})", self.expr(2, d)),
                    1 | 2 => {
                        let op = self.random.pick(&["and", "or"]);
                        format!("({} {} {})", self.expr(2, d), op, self.expr(2, d))
                    }
                    3 => {
                        let ty = self.random.below(TYPES.len() as u64) as usize;
                        let op = self.random.pick(&["==", "!="]);
                        match self.known(ty, false) {
                            Some(name) => format!("({} {} {})", name, op, self.expr(ty, d)),
                            None => self.expr(2, d),
                        }
                    }
                    4 => match self.known_map(false, |_| true) {
                        Some((name, map)) => format!("({} in {})", self.key(map, d), name),
                        None => self.expr(2, d),
                    },
                    _ => {
                        let op = self.random.pick(&["<", "<=", ">", ">=", "==", "!="]);
                        let (a, b) = match self.random.below(5) {
                            0 => (0, 1),
                            1 => (1, 1),
                            2 => (3, 3),
                            _ => (0, 0),
                        };
                        format!("({} {} {})", self.expr(a, d), op, self.expr(b, d))
                    }
                },
                MAYBE.. => match self.uncertain(ty, d) {
                    Some(value) => value,
                    None => self.maybe(ty, d),
                },
                STRUCTS => match (self.random.below(6), self.known(ty, false)) {
                    (0 | 1, Some(name)) => {
                        format!("sort({}, {})", name, self.random.pick(&["n", "n", "x", "t"]))
                    }
                    (2, Some(name)) => format!("({} + {})", name, self.made(ty, d)),
                    (3, Some(name)) => format!("remove({}, {})", name, self.index(d)),
                    (4, Some(name)) => format!("{}[{}..len({})]", name, self.index(d), name),
                    _ => self.made(ty, d),
                },
                STRUCT.. => self.made(ty, d),
                MAP.. => match (self.random.below(3), self.known(ty, false)) {
                    (0, Some(name)) => {
                        let key = self.key(ty, d);
                        match self.random.below(4) {
                            0 => format!("remove({}, {})", name, key),
                            _ => format!("(if {key} in {name} {{ remove({name}, {key}) }} else {{ {name} }})"),
                        }
                    }
                    _ => self.map(ty, d),
                },
                LIST.. => match (self.random.below(7), self.known(ty, false)) {
                    (4, Some(name)) => format!("remove({}, {})", name, self.index(d)),
                    (5, Some(name)) => {
                        let end = self.random.pick(&["1", "1", "2", "len(NAME)", "len(NAME)", "-1"]);
                        format!("{}[{}..{}]", name, self.index(d), end.replace("NAME", &name))
                    }
                    (6, Some(name)) if [0, 1, 3].contains(&(ty - LIST)) => format!("sort({})", name),
                    (3, _) => match self.known_map(false, |(key, _)| key + LIST == ty) {
                        Some((name, _)) => format!("keys({})", name),
                        None => self.list(ty, d),
                    },
                    // Not the same list twice in a loop: one that doubles on
                    // each turn, with a turn for each item, never ends.
                    (0, Some(name)) if self.in_loop => format!("({} + {})", name, self.list(ty, d)),
                    (0, Some(name)) => format!("({} + {})", name, self.expr(ty, d)),
                    (1, Some(name)) if !self.in_loop => format!("({} + {})", self.expr(ty, d), name),
                    _ => self.list(ty, d),
                },
                _ => format!("({} + {})", self.expr(3, d), self.expr(3, d)),
            },
        }
    }

    /// `{ ... value }`, or sometimes a branch that jumps away.
    fn branch(&mut self, ty: usize, depth: u32) -> String {
        let scope = self.names.len();
        let mut out = String::from("{\n");
        if self.random.below(2) == 0 {
            out.push_str(&self.items(1, depth));
        }
        match (self.random.below(12), self.returns) {
            (0, Some(result)) => out.push_str(&format!("return {}", self.expr(result, depth))),
            (1, _) if self.in_loop => out.push_str(self.random.pick(&["break", "continue"])),
            _ => out.push_str(&self.expr(ty, depth)),
        }
        self.names.truncate(scope);
        out + "\n}"
    }

    fn items(&mut self, count: u64, depth: u32) -> String {
        let mut out = String::new();
        for _ in 0..count {
            let ty = self.random.below(TYPES.len() as u64) as usize;
            let item = match self.random.below(if depth == 0 { 9 } else { 14 }) {
                0 | 1 => {
                    let value = self.expr(ty, depth);
                    let mutable = self.random.below(3) > 0;
                    let keyword = if mutable { "var" } else { "let" };
                    format!("{} {}: {} = {}", keyword, self.name(ty, mutable), TYPES[ty], value)
                }
                2..=4 => match self.known(ty, true) {
                    Some(name) => format!("{} = {}", name, self.expr(ty, depth)),
                    None => self.print(ty, depth),
                },
                5 if self.random.below(2) == 0 => match self.change_struct(depth) {
                    Some(change) => change,
                    None => self.print(ty, depth),
                },
                5 => match self.change_maybe(depth.saturating_sub(1)) {
                    Some(change) => change,
                    None => self.print(ty, depth),
                },
                6 | 8 if self.random.below(2) == 0 => match self.change_map(depth) {
                    Some(change) => change,
                    None => self.print(ty, depth),
                },
                6 | 7 => {
                    let list = LIST + self.random.below(5) as usize;
                    match self.known(list, true) {
                        Some(name) if list == 8 && self.random.below(3) > 0 => format!(
                            "{}[{}][{}] = {}",
                            name,
                            self.index(depth),
                            self.index(depth),
                            self.expr(0, depth)
                        ),
                        Some(name) => {
                            format!("{}[{}] = {}", name, self.index(depth), self.expr(list - LIST, depth))
                        }
                        None => self.print(ty, depth),
                    }
                }
                8 => {
                    let list = LIST + self.random.below(5) as usize;
                    match self.known(list, true) {
                        Some(name) if list == 8 => {
                            let i = self.index(0);
                            format!("{}[{}] = {}[{}] + {}", name, i, name, i, self.list(4, depth))
                        }
                        Some(name) => format!("{} = {} + {}", name, name, self.list(list, depth)),
                        None => self.print(ty, depth),
                    }
                }
                9..=11 => self.for_each(depth - 1),
                12 => format!("if {} {}", self.expr(2, depth - 1), self.block(depth - 1)),
                13 if self.random.below(2) == 0 => format!(
                    "if {} {} else {}",
                    self.expr(2, depth - 1),
                    self.block(depth - 1),
                    self.block(depth - 1)
                ),
                _ => {
                    // The counter can't be assigned by anything else.
                    self.count += 1;
                    let i = format!("i{}", self.count);
                    self.names.push((i.clone(), 0, false));
                    let was_in_loop = std::mem::replace(&mut self.in_loop, true);
                    let body = self.block(depth - 1);
                    self.in_loop = was_in_loop;
                    self.names.pop();
                    let and = match self.random.below(3) {
                        0 => format!(" and {}", self.expr(2, depth - 1)),
                        _ => String::new(),
                    };
                    let body = body.replacen('{', &format!("{{\n{i} = {i} + 1"), 1);
                    format!("var {i} = 0\nwhile {i} < {}{and} {body}", self.random.below(4))
                }
            };
            out.push_str(&item);
            out.push('\n');
        }
        out
    }

    fn print(&mut self, ty: usize, depth: u32) -> String {
        match self.known(ty, false) {
            Some(name) if ty >= LIST => format!("print {}", name),
            _ => format!("print {}", self.expr(ty % LIST, depth)),
        }
    }

    fn for_each(&mut self, depth: u32) -> String {
        let scope = self.names.len();
        let (list, item) = match self.random.below(7) {
            5 => (STRUCTS, STRUCT),
            6 => (LIST_OF_MAYBES, MAYBE),
            item => (LIST + item as usize, item as usize),
        };
        let name = self.known(list, false);
        let header = match (self.random.below(3), name) {
            (0, Some(name)) => format!("{} in {}", self.name(item, false), name),
            (1, Some(name)) => {
                let i = self.name(0, false);
                format!("{}, {} in {}", i, self.name(item, false), name)
            }
            (2, _) if let Some((name, map)) = self.known_map(false, |_| true) => {
                format!("{} in keys({})", self.name(PAIRS[map - MAP].0, false), name)
            }
            _ => {
                let start = self.random.below(3);
                let end = match self.random.below(4) {
                    0 => format!("({} // 1000000000000000000)", self.expr(0, depth)),
                    _ => self.random.below(5).to_string(),
                };
                format!("{} in {}..{}", self.name(0, false), start, end)
            }
        };
        let was_in_loop = std::mem::replace(&mut self.in_loop, true);
        let body = self.block(depth);
        self.in_loop = was_in_loop;
        self.names.truncate(scope);
        format!("for {} {}", header, body)
    }

    fn block(&mut self, depth: u32) -> String {
        let scope = self.names.len();
        let count = 1 + self.random.below(2);
        let items = self.items(count, depth);
        self.names.truncate(scope);
        format!("{{\n{}}}", items)
    }

    fn program(&mut self) -> String {
        let mut out = String::new();
        for (of, fields) in FIELDS.iter().enumerate() {
            let fields: Vec<String> =
                fields.iter().map(|(name, ty)| format!("  {}: {}\n", name, TYPES[*ty])).collect();
            out.push_str(&format!("struct {} {{\n{}}}\n", TYPES[STRUCT + of], fields.concat()));
        }
        self.functions.clear();
        for i in 0..self.random.below(4) as usize {
            // Sometimes more than fit in the registers for arguments.
            let count = if self.random.below(4) == 0 { 12 } else { 3 };
            // Then, most are numbers: the first types.
            let params: Vec<usize> = (0..count)
                .map(|p| match count > 3 && p % 4 != 0 {
                    true => self.random.below(3) as usize,
                    false => self.random.below(TYPES.len() as u64) as usize,
                })
                .collect();
            let result = self.random.below(TYPES.len() as u64) as usize;
            self.names = (0..count).map(|p| (format!("p{}", p), params[p], false)).collect();
            let signature: Vec<String> =
                (0..count).map(|p| format!("p{}: {}", p, TYPES[params[p]])).collect();
            self.returns = Some(result);
            let (items, value) = (self.items(2, 2), self.expr(result, 2));
            out.push_str(&format!(
                "fn f{}({}) -> {} {{\n{}{}\n}}\n",
                i, signature.join(", "), TYPES[result], items, value
            ));
            self.functions.push((params, result));
        }
        self.names.clear();
        self.returns = None;
        out.push_str(&self.items(6, 3));
        // Every variable, to see any register written by mistake.
        for (name, _, _) in std::mem::take(&mut self.names) {
            out.push_str(&format!("print {}\n", name));
        }
        out
    }
}

/// `AURA_FUZZ=100000 AURA_SEED=7 cargo test --release random_programs_run -- --nocapture`
/// runs more.
#[test]
fn random_programs_run_the_same() {
    let mut writer = Writer {
        random: Random::new(setting("AURA_SEED", 1)),
        names: Vec::new(),
        count: 0,
        functions: Vec::new(),
        returns: None,
        in_loop: false,
    };
    let (mut whole, mut stopped) = (0, 0);
    for _ in 0..setting("AURA_FUZZ", 1000) {
        writer.count = 0;
        match same_in_the_vm(&writer.program()).1 {
            None => whole += 1,
            Some(_) => stopped += 1,
        }
    }
    println!("{} ran to the end, {} stopped with an error", whole, stopped);
    assert!(whole > 0 && stopped > 0);
}

/// Programs that use things that could be `nil` wherever they like. The checker
/// takes only some, and in those it has to be right: nothing is `nil` when it is used.
struct Doubter {
    random: Random,
    out: String,
    uses: u64,
}

impl Doubter {
    fn place(&mut self) -> &'static str {
        self.random.pick(&["a", "b", "s.o"])
    }

    fn condition(&mut self, depth: u32) -> String {
        let place = self.place();
        let d = depth.saturating_sub(1);
        match self.random.below(if depth == 0 { 7 } else { 14 }) {
            12 => "w != nil".to_string(),
            13 => "(w != nil and w.o != nil)".to_string(),
            0 | 1 => format!("{} != nil", place),
            2 | 3 => format!("nil == {}", place),
            4 => format!("n % {} == 0", 2 + self.random.below(2)),
            5 | 6 if depth == 0 => format!("w {} nil", self.random.pick(&["==", "!="])),
            5 | 6 => format!("({} and {})", self.condition(d), self.condition(d)),
            7 | 8 => format!("({} or {})", self.condition(d), self.condition(d)),
            9 => format!("not ({})", self.condition(d)),
            10 => format!("{{\n{}\n{}\n}}", self.assignment(d), self.condition(d)),
            _ => match self.used() {
                // One side is run before the other, whichever is checked first.
                Some(place) => match self.random.below(4) {
                    0 => format!("({{\n{}\nlet e: [Int] = []\ne\n}} == [{} + 1])", self.assignment(d), place),
                    1 => format!("([{} + 1] == {{\n{}\n[]\n}})", place, self.assignment(d)),
                    2 => format!("({{\n{}\nnil\n}} == {})", self.assignment(d), place),
                    _ => format!("{} + 1 > {}", place, self.random.below(3)),
                },
                None => format!("a == {}", place),
            },
        }
    }

    /// What a contract can say, which stops the program if it isn't true.
    fn clause(&mut self) -> String {
        let (place, other) = (self.place(), self.place());
        // An item, which only a clause can check. `t` changes in the loops.
        let (item, another) = (self.item(), self.item());
        match self.random.below(9) {
            4 => format!("{} != nil", item),
            5 => format!("{item} == nil or {item} < 99"),
            6 if self.uses > 0 => {
                self.uses -= 1;
                match self.random.below(3) {
                    0 => format!("{item} == nil or {another} < 99"),
                    1 => format!("{item} != nil and {another} < 99"),
                    _ => format!("{item} < 99"),
                }
            }
            7 => "w != nil".to_string(),
            8 => "w == nil or w.o == nil or w.o < 99".to_string(),
            0 => format!("{} == nil", place),
            1 => format!("{} != nil and {} != nil", place, other),
            2 => format!("{} != nil or {} == nil", place, other),
            _ => format!("{} != nil", place),
        }
    }

    fn item(&mut self) -> String {
        format!("xs[{}]", self.random.pick(&["0", "1", "t % 2", "n % 2"]))
    }

    /// Only a few in each program, or the checker would hardly take any.
    fn used(&mut self) -> Option<&'static str> {
        self.uses = self.uses.checked_sub(1)?;
        Some(self.place())
    }

    fn assignment(&mut self, depth: u32) -> String {
        let place = self.place();
        let value = match self.random.below(8) {
            0..=2 => "nil".to_string(),
            3 => "maybe(n)".to_string(),
            4 => self.place().to_string(),
            5 => format!("if {} {{ {} }} else {{ {} }}", self.condition(depth), self.place(), self.place()),
            _ => "n".to_string(),
        };
        match self.random.below(12) {
            8 => self.random.pick(&["w = nil", "w = s"]).to_string(),
            9 => format!("{} = {}", self.item(), value),
            10 => format!("xs = [{}, b]", value),
            // Inside something that may not be there.
            11 if self.uses > 0 => {
                self.uses -= 1;
                match self.random.below(2) {
                    0 => "w.k = 3".to_string(),
                    _ => format!("w.o = {}", value),
                }
            }
            0 => format!("s = S(o: {}, k: n)", value),
            1 => "s.k = 3".to_string(),
            _ => format!("{} = {}", place, value),
        }
    }

    fn items(&mut self, depth: u32, in_loop: bool) {
        for _ in 0..1 + self.random.below(3) {
            let d = depth.saturating_sub(1);
            match self.random.below(if depth == 0 { 6 } else { 12 }) {
                5 => {
                    let clause = self.clause();
                    self.out.push_str(&format!("assert {}", clause));
                }
                0..=2 => {
                    let item = self.assignment(d);
                    self.out.push_str(&item);
                }
                3 => match self.used() {
                    Some(place) => self.out.push_str(&format!("print {} + 1", place)),
                    None => self.out.push_str("print n"),
                },
                4 => {
                    let jump = if in_loop { self.random.pick(&["break", "continue", "return 1"]) } else { "return 1" };
                    let condition = self.condition(d);
                    self.out.push_str(&format!("if {} {{ {} }}", condition, jump));
                }
                6 | 7 => {
                    let condition = self.condition(d);
                    self.out.push_str(&format!("if {} {{\n", condition));
                    self.items(d, in_loop);
                    self.out.push('}');
                    if self.random.below(2) == 0 {
                        self.out.push_str(" else {\n");
                        self.items(d, in_loop);
                        self.out.push('}');
                    }
                }
                8 => {
                    let header = match self.random.below(3) {
                        0 => format!("for i in 0..n\ninvariant {}\n{{\n", self.clause()),
                        _ => "for i in 0..n {\n".to_string(),
                    };
                    self.out.push_str(&header);
                    self.items(d, true);
                    self.out.push('}');
                }
                9 => {
                    // It counts so that it always ends.
                    let condition = self.condition(d);
                    let invariant = match self.random.below(3) {
                        0 => format!("\ninvariant {}\n", self.clause()),
                        _ => String::new(),
                    };
                    self.out.push_str(&format!("while t < 9 and {condition}{invariant} {{\nt = t + 1\n"));
                    self.items(d, true);
                    self.out.push('}');
                }
                _ => {
                    self.out.push_str("{\nvar a: Int? = b\n");
                    self.items(d, in_loop);
                    self.out.push('}');
                }
            }
            self.out.push('\n');
        }
    }

    fn program(&mut self) -> String {
        self.out = "\
struct S {
  o: Int?
  k: Int
}
fn maybe(n: Int) -> Int? { if n % 2 == 0 { n } else { nil } }
fn f(n: Int, p: Int?) -> Int
CLAUSES{
var a: Int? = p
var b: Int? = nil
var s = S(o: p, k: 0)
var w: S? = if n % 2 == 0 { s } else { nil }
var xs: [Int?] = [p, nil]
var t = 0
"
        .replace("CLAUSES", self.random.pick(&["", "", "requires p != nil\n", "ensures p != nil\n"]));
        self.uses = 1 + self.random.below(2);
        self.items(3, false);
        if let Some(place) = self.used() {
            self.out.push_str(&format!("print {} + 1\n", place));
        }
        self.out.push_str("print [a, b, s.o]\nprint xs\nprint w\nn\n}\n");
        std::mem::take(&mut self.out)
    }
}

/// `AURA_FUZZ=100000 cargo test --release nothing_is_nil -- --nocapture` runs more.
#[test]
fn nothing_is_nil_where_the_checker_says_so() {
    let mut doubter = Doubter {
        random: Random::new(setting("AURA_SEED", 1)),
        out: String::new(),
        uses: 0,
    };
    let (mut taken, tried) = (0, setting("AURA_FUZZ", 4000));
    for _ in 0..tried {
        let source = doubter.program();
        match crate::compile(&source, &Interpreter::new()) {
            // A clause that isn't true stops it, so each call is another program.
            Ok(_) => (0..4).flat_map(|n| [format!("{n}, nil"), format!("{n}, {n}")]).for_each(|args| {
                let source = format!("{source}print f({args})\n");
                match crate::run(&source, &mut Interpreter::capturing()).err().map(|mut errors| errors.remove(0)) {
                    // The verifier would refuse it before compiling it.
                    Some(error) if error.code == Code::E303 || error.code.as_str().starts_with("E4") => {}
                    // The interpreter would say that it is a bug to use a `nil`.
                    Some(error) => panic!("{}: {}", error.message, source),
                    None => assert_eq!(same_in_the_vm(&source).1, None),
                }
            }),
            Err(errors) => {
                let fine = errors.iter().all(|error| matches!(error.code, Code::E217 | Code::E227));
                assert!(fine, "{}: {}", errors[0].message, source);
                continue;
            }
        }
        taken += 1;
    }
    println!("{} of {} taken", taken, tried);
    assert!(taken * 50 > tried);
}

// --- Speed ---

/// `cargo test --release benchmark -- --ignored --nocapture`
#[test]
#[ignore = "slow, and only means something with --release"]
fn benchmark() {
    let programs = [
        ("calls", include_str!("../benchmarks/calls.aura")),
        ("loops", include_str!("../benchmarks/loops.aura")),
        ("primes", include_str!("../benchmarks/primes.aura")),
        ("floats", include_str!("../benchmarks/floats.aura")),
        ("strings", include_str!("../benchmarks/strings.aura")),
        ("lists", include_str!("../benchmarks/lists.aura")),
        ("grid", include_str!("../benchmarks/grid.aura")),
        ("words", include_str!("../benchmarks/words.aura")),
        ("memo", include_str!("../benchmarks/memo.aura")),
        ("text", include_str!("../benchmarks/text.aura")),
        ("structs", include_str!("../benchmarks/structs.aura")),
    ];
    print!("{:<10}{:>12}", "", "tree-walker");
    let runners: Vec<_> = RUNNERS.iter().take(2).collect();
    runners.iter().for_each(|(name, _)| print!("{:>14}{:>8}", name, "faster"));
    println!();
    for (name, source) in programs {
        let items = crate::compile(source, &Interpreter::new()).ok().unwrap();
        let time = |run: &dyn Fn() -> Outcome| {
            let (mut best, mut outcome) = (f64::MAX, None);
            for _ in 0..5 {
                let start = std::time::Instant::now();
                outcome = Some(run());
                best = best.min(start.elapsed().as_secs_f64());
            }
            (best, outcome)
        };
        let (tree, expected) = time(&|| in_the_tree_walker(&items));
        print!("{:<10}{:>10.0}ms", name, tree * 1e3);
        for (_, runner) in &runners {
            let (taken, got) = time(&|| compiled(&compiler::compile(&items), *runner));
            assert_eq!(got, expected);
            print!("{:>12.2}ms{:>7.0}x", taken * 1e3, tree / taken);
        }
        println!();
    }
}

/// Dividing rounds down (D9), with every pair of signs and with nothing left.
#[test]
fn division_rounds_down() {
    prints(
        "\
fn all(a: Int, b: Int) {
  print [a // b, -a // b, a // -b, -a // -b, a // 3, -a // 3, a // 4, -a // 4]
  print [a % b, -a % b, a % -b, -a % -b, a % 3, -a % 3, a % 4, -a % 4]
}
all(7, 2)
all(6, 2)
all(1, 9223372036854775807)
all(9223372036854775807, 1)",
        "[3, -4, -4, 3, 2, -3, 1, -2]\n[1, 1, -1, -1, 1, 2, 3, 1]\n\
         [3, -3, -3, 3, 2, -2, 1, -2]\n[0, 0, 0, 0, 0, 0, 2, 2]\n\
         [0, -1, -1, 0, 0, -1, 0, -1]\n[1, 9223372036854775806, -9223372036854775806, -1, 1, 2, 1, 3]\n\
         [9223372036854775807, -9223372036854775807, -9223372036854775807, 9223372036854775807, \
         3074457345618258602, -3074457345618258603, 2305843009213693951, -2305843009213693952]\n\
         [0, 0, 0, 0, 1, 2, 3, 1]\n",
    );
    // The only quotient that doesn't fit, whose remainder does.
    prints("fn f(a: Int, b: Int) -> Int { a % b }\nprint f(-9223372036854775807 - 1, -1)", "0\n");
    prints("var a = 7\na = a % 4\na = 10 % a\nprint a", "1\n");
}

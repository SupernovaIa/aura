//! End-to-end tests: Aura source in, printed output (or error) out.

use crate::diagnostic::{self, Code, Diagnostic, Pos, Span};
use crate::interpreter::{Interpreter, Value};

/// One line per diagnostic: "E203: message (help: hint)".
fn describe(diagnostics: &[Diagnostic]) -> String {
    diagnostics
        .iter()
        .map(|d| match &d.help {
            Some(help) => format!("{}: {} (help: {})", d.code.as_str(), d.message, help),
            None => format!("{}: {}", d.code.as_str(), d.message),
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// Run a program, in the tree-walker and in the VM, and return what it
/// printed.
#[track_caller]
fn output(source: &str) -> String {
    let mut interpreter = Interpreter::capturing();
    if let Err(e) = crate::run(source, &mut interpreter) {
        panic!("program failed: {}\n--- source ---\n{}", describe(&e), source);
    }
    assert_eq!(crate::vm_tests::same_in_the_vm(source).0, interpreter.output());
    interpreter.output().to_string()
}

/// Run a program and return the value of its last item.
fn value(source: &str) -> Value {
    let mut interpreter = Interpreter::capturing();
    crate::run(source, &mut interpreter).expect("program failed")
}

/// Run a program that must fail and return its diagnostics.
fn diagnostics(source: &str) -> Vec<Diagnostic> {
    let mut interpreter = Interpreter::capturing();
    match crate::run(source, &mut interpreter) {
        Ok(_) => panic!("program should have failed:\n{}", source),
        Err(e) => {
            // The VM must stop in the same way. Not when a contract stops the
            // program: the VM skips them, and it might never end.
            if e[0].code.stage() == "runtime" {
                crate::vm_tests::same_in_the_vm(source);
            }
            e
        }
    }
}

/// Run a program that must fail and return its errors, one per line.
fn error(source: &str) -> String {
    describe(&diagnostics(source))
}

/// Whether the REPL waits for more after this.
fn more(source: &str) -> bool {
    crate::needs_more(source, &Interpreter::new())
}

/// The code and the start of the only error a program gives.
fn located(source: &str) -> (Code, usize, usize) {
    let found = diagnostics(source);
    assert_eq!(found.len(), 1, "{}", describe(&found));
    let start = found[0].span.start;
    (found[0].code, start.line, start.column)
}

// --- Bindings (D4) and scopes (D15) ---

#[test]
fn let_is_immutable_and_var_is_mutable() {
    assert_eq!(output("var n = 1\nn = n + 1\nprint n"), "2\n");
    assert!(error("let n = 1\nn = 2").contains("declared with `let`"));
}

#[test]
fn assignment_needs_a_declaration() {
    assert!(error("n = 1").contains("Undefined variable 'n'"));
}

#[test]
fn a_binding_keeps_its_type() {
    assert!(error("var n = 1\nn = \"one\"").contains("Cannot assign a String to 'n', which holds an Int"));
}

#[test]
fn redeclaring_in_the_same_block_is_an_error() {
    assert!(error("let x = 1\nlet x = 2").contains("already declared"));
    assert!(error("{\n  let x = 1\n  let x = 2\n}").contains("already declared"));
}

#[test]
fn inner_blocks_can_shadow_and_bindings_end_with_the_block() {
    let program = "let x = 1\n{\n  let x = 2\n  print x\n}\nprint x";
    assert_eq!(output(program), "2\n1\n");
    assert!(error("{ let y = 1 }\nprint y").contains("Undefined variable 'y'"));
}

#[test]
fn assignment_reaches_an_outer_var() {
    assert_eq!(output("var x = 1\n{ x = 5 }\nprint x"), "5\n");
}

#[test]
fn a_block_evaluates_to_its_last_item() {
    assert_eq!(output("let y = {\n  let t = 4\n  t * 2\n}\nprint y"), "8\n");
    assert_eq!(value("{ }"), Value::Nil);
}

// --- if / else ---

#[test]
fn if_is_an_expression() {
    assert_eq!(output("let a = 3\nlet b = 7\nprint if a > b { a } else { b }"), "7\n");
}

#[test]
fn else_if_chains() {
    let program = "let x = 0\nif x > 0 { print \"pos\" } else if x < 0 { print \"neg\" } else { print \"zero\" }";
    assert_eq!(output(program), "zero\n");
}

#[test]
fn else_can_start_on_the_next_line() {
    let program = "if false {\n  print 1\n}\nelse {\n  print 2\n}";
    assert_eq!(output(program), "2\n");
}

#[test]
fn if_without_else_is_nil() {
    assert_eq!(value("if true { 5 }"), Value::Nil);
    assert_eq!(output("if true { print 5 }"), "5\n");
}

#[test]
fn conditions_must_be_bool() {
    assert!(error("if 1 { print 1 }").contains("must be a Bool, found an Int"));
    assert!(error("while \"yes\" { break }").contains("must be a Bool, found a String"));
}

// --- while, break, continue, invariant ---

#[test]
fn while_loops_and_evaluates_to_nil() {
    let program = "var i = 0\nvar sum = 0\nwhile i < 5 {\n  i = i + 1\n  sum = sum + i\n}\nprint sum";
    assert_eq!(output(program), "15\n");
    assert_eq!(value("while false { }"), Value::Nil);
}

#[test]
fn break_and_continue() {
    let program = "var i = 0\nwhile true {\n  i = i + 1\n  if i == 2 { continue }\n  if i > 4 { break }\n  print i\n}";
    assert_eq!(output(program), "1\n3\n4\n");
}

#[test]
fn break_only_leaves_the_innermost_loop() {
    let program = "var i = 0\nwhile i < 2 {\n  i = i + 1\n  while true { break }\n  print i\n}";
    assert_eq!(output(program), "1\n2\n");
}

#[test]
fn break_outside_a_loop_is_rejected_before_running() {
    assert!(error("print 1\nbreak").contains("`break` outside a loop"));
    assert!(error("if true { continue }").contains("`continue` outside a loop"));
}

#[test]
fn invariants_are_checked_at_runtime() {
    let ok = "let n = 3\nvar i = 0\nwhile i < n invariant 0 <= i and i <= n {\n  i = i + 1\n}\nprint i";
    assert_eq!(output(ok), "3\n");
    let broken = "var i = 0\nwhile i < 3 invariant i < 3 {\n  i = i + 1\n}";
    assert!(error(broken).contains("Loop invariant violated"));
}

// --- and / or / not ---

#[test]
fn logical_operators_short_circuit() {
    // The right side would divide by zero if it ran.
    assert_eq!(value("false and 1 // 0 == 0"), Value::Bool(false));
    assert_eq!(value("true or 1 // 0 == 0"), Value::Bool(true));
    assert_eq!(value("true and false or true"), Value::Bool(true));
}

#[test]
fn logical_operators_take_bools() {
    assert!(error("1 and true").contains("`and` must be a Bool"));
    assert!(error("not nil").contains("`not` must be a Bool"));
}

#[test]
fn not_binds_looser_than_comparisons() {
    assert_eq!(value("not 1 == 2"), Value::Bool(true));
    assert_eq!(value("not not true"), Value::Bool(true));
}

#[test]
fn bang_points_to_not() {
    assert!(error("print !true").contains("use `not`"));
    assert_eq!(value("1 != 2"), Value::Bool(true));
}

// --- Functions (D16) ---

#[test]
fn a_function_returns_its_last_expression() {
    let program = "fn add(a: Int, b: Int) -> Int {\n  a + b\n}\nprint add(2, 3)";
    assert_eq!(output(program), "5\n");
}

#[test]
fn return_leaves_early() {
    let program = "fn clamp(x: Int, lo: Int, hi: Int) -> Int {\n  if x < lo { return lo }\n  if x > hi { hi } else { x }\n}\nprint clamp(-5, 0, 10)\nprint clamp(50, 0, 10)\nprint clamp(7, 0, 10)";
    assert_eq!(output(program), "0\n10\n7\n");
}

#[test]
fn return_from_inside_a_loop() {
    let program = "fn first_square_over(limit: Int) -> Int {\n  var i = 0\n  while true {\n    i = i + 1\n    if i * i > limit { return i * i }\n  }\n  0\n}\nprint first_square_over(50)";
    assert_eq!(output(program), "64\n");
}

#[test]
fn a_function_without_return_type_returns_nil() {
    let program = "fn greet(name: String) {\n  print \"Hello, \" + name\n}\ngreet(\"Aura\")";
    assert_eq!(output(program), "Hello, Aura\n");
    assert_eq!(value("fn f() { return }\nf()"), Value::Nil);
}

#[test]
fn functions_can_be_called_before_their_declaration() {
    let program = "print is_even(10)\nfn is_even(n: Int) -> Bool {\n  if n == 0 { true } else { is_odd(n - 1) }\n}\nfn is_odd(n: Int) -> Bool {\n  if n == 0 { false } else { is_even(n - 1) }\n}";
    assert_eq!(output(program), "true\n");
}

#[test]
fn recursion() {
    let program = "fn fact(n: Int) -> Int {\n  if n <= 1 { 1 } else { n * fact(n - 1) }\n}\nprint fact(10)";
    assert_eq!(output(program), "3628800\n");
}

#[test]
fn too_deep_recursion_is_a_clear_error() {
    let program = "fn down(n: Int) -> Int { down(n + 1) }\ndown(0)";
    // The tree-walker needs a big stack for deep calls, as in `main`.
    let message = std::thread::Builder::new()
        .stack_size(crate::INTERPRETER_STACK)
        .spawn(move || error(program))
        .unwrap()
        .join()
        .unwrap();
    assert!(message.contains("Too many nested calls"));
}

#[test]
fn arguments_are_checked() {
    let program = "fn half(x: Float) -> Float { x / 2.0 }\n";
    assert!(error(&format!("{}half(1.0, 2.0)", program)).contains("'half' takes 1 argument, got 2"));
    assert!(error(&format!("{}half(4)", program)).contains("Argument 'x' of 'half' must be a Float, found an Int"));
}

#[test]
fn the_return_value_is_checked() {
    assert!(error("fn f() -> Int { \"no\" }\nf()").contains("'f' must return an Int, but returns a String"));
    assert!(error("fn f() { 5 }\nf()").contains("add `-> Int`"));
}

#[test]
fn parameters_are_immutable() {
    let program = "fn inc(x: Int) -> Int {\n  x = x + 1\n  x\n}\ninc(1)";
    assert!(error(program).contains("parameters are immutable"));
    let copy = "fn inc(x: Int) -> Int {\n  var y = x\n  y = y + 1\n  y\n}\nprint inc(1)";
    assert_eq!(output(copy), "2\n");
}

#[test]
fn a_function_sees_only_its_parameters() {
    let program = "let secret = 42\nfn peek() -> Int { secret }\npeek()";
    assert!(error(program).contains("Undefined variable 'secret'"));
}

#[test]
fn the_callers_variables_are_back_after_a_call() {
    let program = "fn one() -> Int { 1 }\nlet x = 10\nlet y = one()\nprint x + y";
    assert_eq!(output(program), "11\n");
}

#[test]
fn functions_are_not_values() {
    assert!(error("fn f() -> Int { 1 }\nlet g = f").contains("'f' is a function, not a value"));
    assert!(error("g()").contains("Undefined function 'g'"));
}

#[test]
fn function_placement_is_checked_before_running() {
    assert!(error("print 1\nif true {\n  fn f() { }\n}").contains("top level"));
    assert!(error("fn outer() {\n  fn inner() { }\n}").contains("top level"));
    assert!(error("print 1\nreturn 2").contains("`return` outside a function"));
}

#[test]
fn signature_errors() {
    assert!(error("fn f(x: Number) { }").contains("Unknown type 'Number'"));
    assert!(error("fn f(x) { }").contains("Expected ':' and a type"));
    assert!(error("fn f(x: Int, x: Int) { }").contains("appears twice"));
    assert!(error("fn f() { }\nfn f() { }").contains("already declared"));
}

#[test]
fn signatures_and_calls_can_span_lines() {
    let program = "fn add3(\n  a: Int,\n  b: Int,\n  c: Int,\n) -> Int\n{\n  a + b + c\n}\nprint add3(\n  1,\n  2,\n  3,\n)";
    assert_eq!(output(program), "6\n");
}

// --- The type checker (D17) ---

#[test]
fn nothing_runs_when_there_is_a_type_error() {
    let mut interpreter = Interpreter::capturing();
    let result = crate::run("print 1\nlet x = 1 + \"a\"", &mut interpreter);
    assert!(describe(&result.unwrap_err()).contains("Cannot add Int and String"));
    assert_eq!(interpreter.output(), "");
}

#[test]
fn every_type_error_is_reported_at_once() {
    let message = error("let a = 1 + \"x\"\nlet b = not 5\nprint -\"y\"");
    let lines: Vec<&str> = message.lines().collect();
    assert_eq!(lines.len(), 3, "{}", message);
    assert!(lines[0].contains("Cannot add Int and String"));
    assert!(lines[1].contains("`not` must be a Bool"));
    assert!(lines[2].contains("Cannot negate a String"));
}

#[test]
fn a_failed_name_is_reported_once() {
    let message = error("let a = missing\nprint a + 1\nprint a * 2");
    assert_eq!(message.lines().count(), 1, "{}", message);
    assert!(message.contains("Undefined variable 'missing'"));
}

#[test]
fn types_are_checked_even_in_code_that_never_runs() {
    assert!(error("if false { print 1 + true }").contains("Cannot add Int and Bool"));
    let program = "fn never_called() -> Int { \"text\" }\nprint 1";
    assert!(error(program).contains("must return an Int, but returns a String"));
}

#[test]
fn arithmetic_types_follow_d9() {
    assert!(error("var f = 1.5\nf = 1 + 2").contains("Cannot assign an Int to 'f', which holds a Float"));
    assert_eq!(output("var f = 1.5\nf = 1 + 2.0\nf = 10 / 4\nprint f"), "2.5\n");
    assert!(error("var n = 1\nn = 10 / 2").contains("Cannot assign a Float to 'n'"));
    assert_eq!(output("var n = 1\nn = 10 // 3\nprint n"), "3\n");
    assert_eq!(output("print \"a\" + \"b\""), "ab\n");
}

#[test]
fn both_branches_of_an_if_must_agree() {
    assert!(error("let x = if true { 1 } else { \"one\" }").contains("different types: Int and String"));
    assert!(error("let x = if true { 1 } else { 1.0 }").contains("different types: Int and Float"));
    // Even when the value isn't used (D17).
    assert!(error("if true { 1 } else { print 2 }").contains("different types: Int and Nil"));
}

#[test]
fn the_value_of_an_if_without_else_cant_be_used() {
    assert!(error("let x = if true { 5 }").contains("has no `else`"));
    assert!(error("print if true { 5 }").contains("has no `else`"));
    assert!(error("fn f(c: Bool) -> Int {\n  if c { 1 }\n}").contains("has no `else`"));
    // As a statement it is fine, whatever its branch holds.
    assert_eq!(output("if true { 5 }\nif true { print 6 }"), "6\n");
}

#[test]
fn jumps_fit_any_type() {
    let program = "fn pick(c: Bool) -> Int {\n  if c { return 1 } else { 2 }\n}\nprint pick(true)\nprint pick(false)";
    assert_eq!(output(program), "1\n2\n");
    let always_returns = "fn f(c: Bool) -> Int {\n  if c { return 1 }\n  return 2\n}\nprint f(false)";
    assert_eq!(output(always_returns), "2\n");
    let in_loop = "var i = 0\nwhile true {\n  let step = if i < 3 { i } else { break }\n  i = step + 1\n}\nprint i";
    assert_eq!(output(in_loop), "3\n");
}

#[test]
fn return_values_are_checked_before_running() {
    assert!(error("fn f() -> Int { return \"x\" }").contains("must return an Int, but returns a String"));
    assert!(error("fn f() -> Int { return }").contains("this `return` has no value"));
    assert!(error("fn f() { return 3 }").contains("add `-> Int`"));
}

#[test]
fn comparing_different_types_is_an_error() {
    assert!(error("print 1 == \"a\"").contains("Cannot compare Int and String with `==`"));
    assert!(error("print nil != false").contains("This is a Bool, which is never `nil`"));
    assert!(error("print \"a\" < 1").contains("only two numbers or two Strings can be ordered"));
    assert!(error("print [1] < [2]").contains("Cannot compare [Int] and [Int] with `<`"));
    assert_eq!(output("print 1 == 1.0\nprint nil == nil\nprint \"a\" != \"b\""), "true\ntrue\ntrue\n");
}

#[test]
fn calls_are_checked_before_running() {
    let program = "fn half(x: Float) -> Float { x / 2.0 }\n";
    assert!(error(&format!("{}print 1\nhalf(1)", program)).contains("must be a Float, found an Int"));
    assert!(error("fn f() -> Int { 1 }\nlet s = f() + \"a\"").contains("Cannot add Int and String"));
}

#[test]
fn values_from_values_dont_need_annotations() {
    let program = "fn area(radius: Float) -> Float {\n  let pi = 3.14159\n  pi * radius * radius\n}\nprint area(1.0)";
    assert_eq!(output(program), "3.14159\n");
}

#[test]
fn later_inputs_are_checked_against_earlier_ones() {
    // The same interpreter across calls, as the REPL does.
    let mut interpreter = Interpreter::capturing();
    crate::run("var n = 1\nfn twice(x: Int) -> Int { x * 2 }", &mut interpreter).unwrap();
    let err = describe(&crate::run("n = \"one\"", &mut interpreter).unwrap_err());
    assert!(err.contains("Cannot assign a String to 'n'"));
    let err = describe(&crate::run("print twice(1.5)", &mut interpreter).unwrap_err());
    assert!(err.contains("must be an Int, found a Float"));
    // A failed input leaves nothing declared.
    assert!(crate::run("let m = 2\nlet bad = m + \"x\"", &mut interpreter).is_err());
    let err = describe(&crate::run("print m", &mut interpreter).unwrap_err());
    assert!(err.contains("Undefined variable 'm'"));
    crate::run("print twice(n)", &mut interpreter).unwrap();
    assert_eq!(interpreter.output(), "2\n");
}

// --- Diagnostics (D18) ---

#[test]
fn syntax_errors_have_a_code_and_a_position() {
    assert_eq!(located("print 1\nlet x = $"), (Code::E101, 2, 9));
    assert_eq!(located("let ok = true\nprint !ok"), (Code::E102, 2, 7));
    assert_eq!(located("print \"open"), (Code::E103, 1, 7));
    assert_eq!(located("print )"), (Code::E104, 1, 7));
    assert_eq!(located("fn f(x Int) { }"), (Code::E105, 1, 8));
    assert_eq!(located("print 1 print 2"), (Code::E106, 1, 9));
    assert_eq!(located("\n  break"), (Code::E107, 2, 3));
    assert_eq!(located("return 1"), (Code::E108, 1, 1));
    assert_eq!(located("if true {\n  fn f() { }\n}"), (Code::E109, 2, 3));
    assert_eq!(located("fn f(a: Int, a: Int) { }"), (Code::E110, 1, 14));
    assert_eq!(located("fn f() -> Number { }"), (Code::E111, 1, 11));
}

#[test]
fn type_errors_have_a_code_and_a_position() {
    assert_eq!(located("print missing"), (Code::E201, 1, 7));
    assert_eq!(located("fn f() { }\nlet g = f"), (Code::E202, 2, 9));
    assert_eq!(located("let x = 1 + \"a\""), (Code::E203, 1, 9));
    assert_eq!(located("print 1 == \"a\""), (Code::E204, 1, 7));
    assert_eq!(located("if 1 { }"), (Code::E205, 1, 4));
    assert_eq!(located("let a = 1\nlet a = 2"), (Code::E206, 2, 1));
    assert_eq!(located("let a = 1\na = 2"), (Code::E207, 2, 1));
    assert_eq!(located("fn f(a: Int) {\n  a = 2\n}"), (Code::E208, 2, 3));
    assert_eq!(located("var a = 1\na = \"x\""), (Code::E209, 2, 5));
    assert_eq!(located("let v = if true { 1 } else {\n  \"one\"\n}"), (Code::E210, 2, 3));
    assert_eq!(located("let v = if true { 1 }"), (Code::E211, 1, 9));
    assert_eq!(located("missing()"), (Code::E212, 1, 1));
    assert_eq!(located("fn f() { }\nfn f() { }"), (Code::E213, 2, 4));
    assert_eq!(located("fn f(a: Int) { }\nf()"), (Code::E214, 2, 1));
    assert_eq!(located("fn f(a: Int) { }\nf(1.5)"), (Code::E215, 2, 3));
    assert_eq!(located("fn f() -> Int {\n  print 1\n  \"x\"\n}"), (Code::E216, 3, 3));
}

#[test]
fn runtime_errors_have_a_code_and_a_position() {
    assert_eq!(located("let big = 9223372036854775807\nprint big + 1"), (Code::E301, 2, 7));
    assert_eq!(located("print 1 // 0"), (Code::E302, 1, 7));
    assert_eq!(located("var i = 0\nwhile i < 3 invariant i < 2 { i = i + 1 }"), (Code::E303, 2, 23));
}

#[test]
fn the_deepest_call_is_located() {
    let program = "fn down(n: Int) -> Int {\n  down(n + 1)\n}\ndown(0)";
    let found = std::thread::Builder::new()
        .stack_size(crate::INTERPRETER_STACK)
        .spawn(move || located(program))
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(found, (Code::E304, 2, 3));
}

#[test]
fn spans_cover_the_whole_expression() {
    let found = diagnostics("let x = 1 + \"a\"");
    let expected = Span {
        start: Pos { line: 1, column: 9 },
        end: Pos { line: 1, column: 16 },
    };
    assert_eq!(found[0].span, expected);
}

#[test]
fn hints_go_in_help() {
    let found = diagnostics("let a = 1\na = 2");
    assert_eq!(found[0].message, "Cannot assign to 'a': it was declared with `let`");
    assert_eq!(found[0].help.as_deref(), Some("declare it with `var` to make it mutable"));
}

#[test]
fn errors_render_in_rusts_style() {
    let source = "let a = 1\nlet x = a + \"a\"\na = 2";
    let rendered = diagnostic::render(&diagnostics(source), "prog.aura", source);
    let expected = "\
error[E203]: Cannot add Int and String
 --> prog.aura:2:9
  |
2 | let x = a + \"a\"
  |         ^^^^^^^
  = help: to join it to a String, convert it: `str(x)`

error[E207]: Cannot assign to 'a': it was declared with `let`
 --> prog.aura:3:1
  |
3 | a = 2
  | ^^^^^
  = help: declare it with `var` to make it mutable
";
    assert_eq!(rendered, expected);
}

#[test]
fn a_multi_line_span_is_marked_to_the_end_of_its_first_line() {
    let source = "let v = if true {\n  1\n}";
    let rendered = diagnostic::render(&diagnostics(source), "f.aura", source);
    assert!(rendered.contains("1 | let v = if true {\n  |         ^^^^^^^^^\n"), "{}", rendered);
}

#[test]
fn errors_as_json() {
    let source = "let x = 1 + \"a\"";
    let json = diagnostic::to_json(&diagnostics(source), "dir/prog \"1\".aura");
    let expected = concat!(
        "{\"diagnostics\":[{\"code\":\"E203\",\"severity\":\"error\",\"stage\":\"types\",",
        "\"message\":\"Cannot add Int and String\",\"help\":\"to join it to a String, convert it: `str(x)`\",",
        "\"file\":\"dir/prog \\\"1\\\".aura\",",
        "\"start\":{\"line\":1,\"column\":9},\"end\":{\"line\":1,\"column\":16}}]}"
    );
    assert_eq!(json, expected);
    assert_eq!(diagnostic::to_json(&[], "f.aura"), "{\"diagnostics\":[]}");
}

#[test]
fn every_code_is_documented() {
    let doc = include_str!("../docs/errors.md");
    let documented: Vec<&str> = doc
        .lines()
        .filter_map(|line| line.strip_prefix("## "))
        .filter_map(|heading| heading.split_whitespace().next())
        .collect();
    let codes: Vec<String> = Code::ALL.iter().map(|code| code.as_str()).collect();
    for code in &codes {
        assert!(documented.contains(&code.as_str()), "{} is missing from docs/errors.md", code);
    }
    for code in &documented {
        assert!(codes.iter().any(|c| c == code), "docs/errors.md lists {}, which Aura doesn't have", code);
    }
}

#[test]
fn every_documented_example_gives_its_code() {
    let doc = include_str!("../docs/errors.md");
    // Deep recursion (E304) needs the interpreter's big stack.
    let checked = std::thread::Builder::new()
        .stack_size(crate::INTERPRETER_STACK)
        .spawn(move || {
            let mut checked = 0;
            for section in doc.split("\n## ").skip(1) {
                let code = section.split_whitespace().next().unwrap().to_string();
                let Some(example) = section.split("```aura\n").nth(1) else {
                    assert!(["E300", "E309"].contains(&code.as_str()), "{} has no example", code);
                    continue;
                };
                let example = example.split("```").next().unwrap();
                // As `aura run` does, but E303 is only for the REPL and E411 for `--stops`.
                let items = crate::compile(example, &Interpreter::new());
                let found = match items.map(|items| crate::verifier::verify(&items, code == "E411")) {
                    Ok(Err(crate::verifier::Failure::Program(found))) if code != "E303" => found,
                    Ok(Err(crate::verifier::Failure::Tool(message))) => panic!("{}", message),
                    _ => diagnostics(example),
                };
                assert_eq!(found[0].code.as_str(), code, "example:\n{}", example);
                checked += 1;
            }
            checked
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(checked, Code::ALL.len() - 2);
}

// --- The formatter (D18) ---

/// Format a program, checking that formatting again changes nothing. The
/// formatter itself checks that the program and its comments are unchanged.
fn formatted(source: &str) -> String {
    let once = match crate::fmt::format(source) {
        Ok(text) => text,
        Err(crate::fmt::FormatError::Syntax(d)) => panic!("syntax error: {}", d.message),
        Err(crate::fmt::FormatError::Internal(message)) => panic!("formatter bug: {}", message),
    };
    let twice = crate::fmt::format(&once).ok().expect("formatted code must parse");
    assert_eq!(once, twice, "formatting is not idempotent");
    once
}

#[test]
fn fmt_spaces_operators_and_keeps_literals_as_written() {
    assert_eq!(formatted("let x=1+2*3\nvar   y=-x"), "let x = 1 + 2 * 3\nvar y = -x\n");
    assert_eq!(
        formatted("let a = 1e3\nlet b = \"tab\\there\"\nlet c = (1 + 2)\nlet d = not  (a==b)"),
        "let a = 1e3\nlet b = \"tab\\there\"\nlet c = (1 + 2)\nlet d = not (a == b)\n"
    );
}

#[test]
fn fmt_braces_and_else() {
    let source = "fn f(x: Int) -> Int\n{\n  if x > 0 {\n    1\n  }\n  else {\n    print x\n    0\n  }\n}";
    let expected = "fn f(x: Int) -> Int {\n  if x > 0 {\n    1\n  } else {\n    print x\n    0\n  }\n}\n";
    assert_eq!(formatted(source), expected);
}

#[test]
fn fmt_keeps_small_blocks_on_one_line() {
    assert_eq!(formatted("if x < lo {\n  print lo\n}"), "if x < lo { print lo }\n");
    assert_eq!(formatted("let m = if a > b {\n  a\n} else { b }"), "let m = if a > b { a } else { b }\n");
    assert_eq!(formatted("while i < 3 { i = i + 1 }"), "while i < 3 { i = i + 1 }\n");
    // Two items, or a block inside, take several lines.
    assert_eq!(formatted("if c { print 1\nprint 2 }"), "if c {\n  print 1\n  print 2\n}\n");
    assert_eq!(formatted("if c { if d { print 1 } }"), "if c {\n  if d { print 1 }\n}\n");
    // Function bodies always take several lines, unless empty.
    assert_eq!(formatted("fn one() -> Int { 1 }"), "fn one() -> Int {\n  1\n}\n");
    assert_eq!(formatted("fn nothing() { }"), "fn nothing() {}\n");
}

#[test]
fn fmt_splits_what_doesnt_fit_in_100_characters() {
    let long = "fn long_name_function(first_parameter: Int, second_parameter: Int, third_parameter: Float) -> Float { 1.0 }";
    let expected = "fn long_name_function(\n  first_parameter: Int,\n  second_parameter: Int,\n  third_parameter: Float,\n) -> Float {\n  1.0\n}\n";
    assert_eq!(formatted(long), expected);
    let call = format!("print f({}, {}, {})", "a".repeat(30), "b".repeat(30), "c".repeat(30));
    let expected = format!("print f(\n  {},\n  {},\n  {},\n)\n", "a".repeat(30), "b".repeat(30), "c".repeat(30));
    assert_eq!(formatted(&call), expected);
    // A list that fits goes back on one line.
    assert_eq!(formatted("print add(\n  1,\n  2,\n)"), "print add(1, 2)\n");
}

#[test]
fn fmt_blank_lines() {
    let source = "\n\nlet a = 1\n\n\n\nlet b = 2\nfn f() {\n\n  print 1\n\n}\nprint 3\n\n";
    let expected = "let a = 1\n\nlet b = 2\n\nfn f() {\n  print 1\n}\n\nprint 3\n";
    assert_eq!(formatted(source), expected);
}

#[test]
fn fmt_keeps_every_comment_in_place() {
    let source = "\
# header
let x = 1   # one
fn f(a: Int, # first
  b: Int) -> Int { # opening
  # inside
  a + b
} # closing
print f(
  # before an argument
  1,
  2
)
if x > 0 {
  # only a comment
}
";
    let expected = "\
# header
let x = 1  # one

fn f(
  a: Int,  # first
  b: Int,
) -> Int {  # opening
  # inside
  a + b
}  # closing

print f(
  # before an argument
  1,
  2,
)
if x > 0 {
  # only a comment
}
";
    assert_eq!(formatted(source), expected);
}

#[test]
fn fmt_aligns_trailing_comments_on_consecutive_lines() {
    let source = "print 1 # one\nprint 100 # hundred\n\nprint 2   # alone";
    let expected = "print 1    # one\nprint 100  # hundred\n\nprint 2  # alone\n";
    assert_eq!(formatted(source), expected);
}

#[test]
fn fmt_leaves_a_file_with_a_syntax_error_alone() {
    assert!(matches!(
        crate::fmt::format("let x = )"),
        Err(crate::fmt::FormatError::Syntax(_))
    ));
}

#[test]
fn fmt_handles_empty_files() {
    assert_eq!(formatted(""), "");
    assert_eq!(formatted("\n\n"), "");
    assert_eq!(formatted("# just a comment\n"), "# just a comment\n");
}

#[test]
fn the_examples_are_formatted() {
    let examples = [
        include_str!("../examples/hello.aura"),
        include_str!("../examples/numbers.aura"),
        include_str!("../examples/control_flow.aura"),
        include_str!("../examples/functions.aura"),
        include_str!("../examples/contracts.aura"),
    ];
    for example in examples {
        assert_eq!(formatted(example), example);
    }
}

// --- Documentation examples (D18) ---

/// The Aura code blocks of a Markdown document: (info string, code).
fn code_blocks(doc: &str) -> Vec<(String, String)> {
    let mut blocks = Vec::new();
    let mut lines = doc.lines();
    while let Some(line) = lines.next() {
        let Some(info) = line.strip_prefix("```") else { continue };
        let code: Vec<&str> = lines.by_ref().take_while(|l| !l.starts_with("```")).collect();
        if info.starts_with("aura") {
            blocks.push((info.to_string(), format!("{}\n", code.join("\n"))));
        }
    }
    blocks
}

#[test]
fn documentation_examples_check_and_are_formatted() {
    let docs = [
        ("skills/aura/SKILL.md", include_str!("../skills/aura/SKILL.md")),
        ("docs/language-guide.md", include_str!("../docs/language-guide.md")),
        ("README.md", include_str!("../README.md")),
    ];
    for (name, doc) in docs {
        let blocks = code_blocks(doc);
        assert!(!blocks.is_empty(), "{} has no ```aura blocks", name);
        for (info, code) in blocks {
            let result = crate::compile(&code, &Interpreter::new());
            match info.as_str() {
                "aura" => {
                    if let Err(errors) = result {
                        panic!("{}: this example fails:\n{}\n{}", name, code, describe(&errors));
                    }
                }
                "aura error" => assert!(result.is_err(), "{}: this example should fail:\n{}", name, code),
                other => panic!("{}: unknown block type ```{}", name, other),
            }
            assert_eq!(formatted(&code), code, "{}: run `aura fmt` on this example", name);
        }
    }
}

// --- Contracts (D12, D19) ---

#[test]
fn a_contract_that_holds_changes_nothing() {
    let source = "fn mid(lo: Int, hi: Int) -> Int\n  requires lo <= hi\n  ensures lo <= result and result <= hi\n{\n  lo + (hi - lo) // 2\n}\nprint mid(2, 9)";
    assert_eq!(output(source), "5\n");
}

#[test]
fn a_broken_requires_points_at_the_call_and_the_body_doesnt_run() {
    let source = "fn f(x: Int, s: String)\n  requires x > 0 or s == \"a\\n\"\n{\n  print x\n}\nf(1, \"b\")\nf(-1, \"b\")";
    assert_eq!(located(source), (Code::E403, 7, 1));
    assert!(error(source).contains("breaks `requires x > 0 or s == \"a\\n\"` of 'f' (x = -1, s = \"b\")"));
    let mut interpreter = Interpreter::capturing();
    assert!(crate::run(source, &mut interpreter).is_err());
    assert_eq!(interpreter.output(), "1\n");
}

#[test]
fn ensures_is_checked_on_every_way_out() {
    let contract = "fn f(x: Int) -> Int\n  ensures result > x\n";
    let early = format!("{}{{\n  if x > 5 {{ return x }}\n  x + 1\n}}\nprint f(1)\nprint f(9)", contract);
    assert_eq!(located(&early), (Code::E404, 2, 11));
    assert!(error(&early).contains("'f' breaks its `ensures result > x` (result = 9, x = 9)"));
    let last = format!("{}{{\n  x\n}}\nf(1)", contract);
    assert_eq!(located(&last), (Code::E404, 2, 11));
}

#[test]
fn contracts_hold_in_nested_and_recursive_calls() {
    let source = "fn sum(n: Int) -> Int\n  requires n >= 0\n  ensures result == n * (n + 1) // 2\n{\n  if n == 0 { 0 } else { n + sum(n - 1) }\n}\nprint sum(10)";
    assert_eq!(output(source), "55\n");
    // The recursive call is the one that breaks it.
    let broken = "fn down(n: Int) -> Int\n  requires n >= 0\n{\n  down(n - 1)\n}\ndown(2)";
    assert_eq!(located(broken), (Code::E403, 4, 3));
}

#[test]
fn a_contract_sees_only_parameters_and_result() {
    let shadowed = "let x = 100\nfn f(x: Int) -> Int\n  ensures result == x\n{\n  let result = 7\n  x\n}\nprint f(3)";
    assert_eq!(output(shadowed), "3\n");
    assert_eq!(located("let g = 1\nfn f(x: Int)\n  requires g > 0\n{}"), (Code::E201, 3, 12));
    assert!(error("fn f(x: Int)\n  requires result > 0\n{}").contains("a contract sees only the parameters"));
    // A body can't see `result`.
    assert_eq!(located("fn f() -> Int\n  ensures true\n{\n  result\n}"), (Code::E201, 4, 3));
}

#[test]
fn contracts_use_mathematical_integers() {
    let max = i64::MAX;
    let fits = format!("fn f(a: Int, b: Int) -> Bool\n  requires a + b > {max}\n  requires a * b > {max}\n{{\n  true\n}}\nprint f({max}, {max})");
    assert_eq!(output(&fits), "true\n");
    // The same sum in the body overflows.
    assert_eq!(located(&format!("print {max} + {max}")).0, Code::E301);
    let invariant = format!("var i = {max}\nwhile i < 0 invariant i + 1 > i {{ i = 0 }}\nprint \"ok\"");
    assert_eq!(output(&invariant), "ok\n");
    // Too large even for the checker: an error, never a wrong answer.
    let huge = format!("fn f(a: Int)\n  requires a * a * a > 0\n{{}}\nf({max})");
    assert_eq!(located(&huge), (Code::E405, 2, 12));
}

#[test]
fn contract_arithmetic_agrees_with_ordinary_code() {
    for (a, b) in [("7", "2"), ("-7", "2"), ("7", "-2"), ("-7", "-2"), ("6", "3"), ("-6", "3"), ("7.5", "2"), ("7", "-2.5")] {
        for op in ["+", "-", "*", "/", "//"] {
            let ty = |n: &str| if n.contains('.') { "Float" } else { "Int" };
            let result = if op != "/" && ty(a) == "Int" && ty(b) == "Int" { "Int" } else { "Float" };
            let source = format!("fn f(a: {}, b: {}) -> {}\n  ensures result == a {op} b\n{{\n  a {op} b\n}}\nf({a}, {b})", ty(a), ty(b), result);
            value(&source);
        }
    }
    for op in ["<", "<=", ">", ">=", "==", "!="] {
        for (a, b) in [(1, 2), (2, 2), (3, 2)] {
            value(&format!("fn f(a: Int, b: Int, r: Bool)\n  requires r == (a {op} b)\n{{}}\nf({a}, {b}, {a} {op} {b})"));
        }
    }
}

#[test]
fn contract_logic_short_circuits_and_errors_have_a_position() {
    let guarded = "fn f(a: Int, b: Int)\n  requires b == 0 or a // b > 1\n{\n  print a\n}\nf(1, 0)";
    assert_eq!(output(guarded), "1\n");
    assert_eq!(located("fn f(b: Int)\n  requires 1 // b > 1\n{}\nf(0)"), (Code::E302, 2, 12));
    assert_eq!(located("fn f(b: Int)\n  requires 1 / b > 1\n{}\nf(0)"), (Code::E302, 2, 12));
}

#[test]
fn contracts_cant_run_code() {
    for clause in ["g()", "if true { true } else { false }", "{ true }", "1 < g()", "not (g())"] {
        let source = format!("fn g() -> Bool {{ true }}\nfn f()\n  requires {}\n{{}}", clause);
        assert_eq!(located(&source).0, Code::E401, "{}", clause);
        let source = format!("fn g() -> Bool {{ true }}\nwhile false invariant {} {{}}", clause);
        assert_eq!(located(&source).0, Code::E401, "{}", clause);
    }
}

#[test]
fn contract_clauses_go_in_order() {
    assert_eq!(located("fn f(x: Int) -> Int\n  ensures result > 0\n  requires x > 0\n{ x }"), (Code::E104, 3, 3));
    assert_eq!(located("fn f(x: Int) -> Int\n  requires\n{ x }").0, Code::E104);
    // `result` is an ordinary name without an `ensures`.
    assert_eq!(output("fn f(result: Int) -> Int\n  requires result > 0\n{\n  result\n}\nlet result = f(1)\nprint result"), "1\n");
}

#[test]
fn fmt_contracts() {
    let source = "fn f(x: Int) -> Int requires x>0 ensures result>x {\n  x+1\n}";
    let expected = "fn f(x: Int) -> Int\n  requires x > 0\n  ensures result > x\n{\n  x + 1\n}\n";
    assert_eq!(formatted(source), expected);
    assert_eq!(formatted("fn f()\n\n  requires true\n\n{}"), "fn f()\n  requires true\n{}\n");
}

#[test]
fn fmt_keeps_comments_in_a_contract() {
    let source = "\
fn f(x: Int) -> Int # signature
    # about requires
  requires x > 0 # positive
  ensures result > x   # grows
  # before the body
{ # opening
  x + 1
} # closing
";
    let expected = "\
fn f(x: Int) -> Int  # signature
  # about requires
  requires x > 0      # positive
  ensures result > x  # grows
  # before the body
{  # opening
  x + 1
}  # closing
";
    assert_eq!(formatted(source), expected);
    // On one line, the comment belongs to what comes last.
    assert_eq!(
        formatted("fn f(\n  x: Int, # x\n) requires x > 0 requires x > 1 { # end\n}"),
        "fn f(\n  x: Int,  # x\n)\n  requires x > 0\n  requires x > 1\n{  # end\n}\n"
    );
}

#[test]
fn large_ints_compare_exactly() {
    // As Floats these two are equal.
    let (max, below) = (i64::MAX, i64::MAX - 1);
    assert_eq!(output(&format!("print {max} > {below}\nprint {max} <= {below}\nprint {max} == {below}")), "true\nfalse\nfalse\n");
}

#[test]
fn assert_is_checked_at_runtime_too() {
    assert_eq!(output("let x = 1\nassert x + 1 == 2\nprint x"), "1\n");
    assert_eq!(located("let x = 1\nassert x == 2"), (Code::E407, 2, 8));
    assert!(error("let x = 1\nassert x == 2").contains("This `assert x == 2` failed (x = 1)"));
    assert_eq!(located("assert 1").0, Code::E205);
    assert_eq!(formatted("if c { assert   x>0 }"), "if c { assert x > 0 }\n");
}

// --- Several invariants (D21) ---

#[test]
fn a_loop_can_have_several_invariants() {
    let source = "var i = 0\nwhile i < 3\n\n  invariant 0 <= i\n  invariant i < 2\n{\n  i = i + 1\n}";
    assert_eq!(located(source), (Code::E303, 5, 13));
    assert_eq!(output(&format!("{}\nprint i", source.replace("i < 2", "i < 4"))), "3\n");
    // Every wrong clause is reported.
    let wrong = diagnostics("while true\n  invariant 1\n  invariant nope\n{}");
    assert_eq!(wrong.iter().map(|d| d.code).collect::<Vec<_>>(), [Code::E205, Code::E201]);
}

#[test]
fn a_loop_without_invariants_keeps_its_brace_on_the_line() {
    assert_eq!(located("var i = 0\nwhile i < 3\n{ i = i + 1 }"), (Code::E105, 2, 12));
}

#[test]
fn the_repl_waits_for_a_loops_clauses_and_body() {
    assert!(more("while i < 3\n"));
    assert!(more("while i < 3\n  invariant i < 4\n"));
    assert!(!more("while i < 3\nprint 1\n"));
}

#[test]
fn fmt_invariants() {
    let one = "while i < 3\n  invariant i <= 3\n{\n  i = i + 1\n}\n";
    assert_eq!(formatted("while i<3 invariant i<=3 { i=i+1 }"), one);
    let source = "\
if c {
while i < 3 # condition
# about the first
invariant 0 <= i # first
  invariant i <= 3
# before the body
{ # opening
i = i + 1
} # closing
}
";
    let expected = "\
if c {
  while i < 3  # condition
    # about the first
    invariant 0 <= i  # first
    invariant i <= 3
    # before the body
  {  # opening
    i = i + 1
  }  # closing
}
";
    assert_eq!(formatted(source), expected);
}

// --- Lists (D23) ---

#[test]
fn lists_are_values() {
    assert_eq!(output("var a = [1, 2]\nlet b = a\na[0] = 9\na = a + [3]\nprint a\nprint b"), "[9, 2, 3]\n[1, 2]\n");
    assert_eq!(output("fn f(xs: [Int]) -> [Int] {\n  var ys = xs\n  ys[0] = 0\n  ys\n}\nlet a = [1, 2]\nprint f(a)\nprint a"), "[0, 2]\n[1, 2]\n");
    assert_eq!(output("var g = [[1], [2]]\nlet row = g[0]\ng[1] = row\ng[0][0] = 5\nprint g\nprint row"), "[[5], [1]]\n[1]\n");
    assert_eq!(output("var g = [[1], [2]]\nlet h = g\ng[1][0] = 7\nprint h\nprint g"), "[[1], [2]]\n[[1], [7]]\n");
}

#[test]
fn list_operations() {
    assert_eq!(output("print [1, 2] + [3]\nprint len([1, 2])\nprint [\"a\\n\"] + []\nprint [[1.5], []]"), "[1, 2, 3]\n2\n[\"a\\n\"]\n[[1.5], []]\n");
    assert_eq!(output("let xs = [1, 2]\nprint xs == [1, 2]\nprint xs != [1]\nprint [] == xs\nprint [[1]] == [[2]]"), "true\ntrue\nfalse\nfalse\n");
    // As with any Float, a NaN isn't equal to itself.
    assert_eq!(output("let h = 1e308 * 10.0\nlet n = [h - h]\nprint n == n\nprint [0.0] == [-0.0]"), "false\ntrue\n");
    assert_eq!(output("var xs = [1]\nxs = xs + xs\nxs = [0] + xs\nxs = xs + [len(xs), xs[0]]\nprint xs"), "[0, 1, 1, 3, 0]\n");
    assert_eq!(output("print [\n  1,\n  2,\n]\nlet x = [7]\n[1, 2]\nprint x[0]"), "[1, 2]\n7\n");
}

#[test]
fn an_empty_list_takes_its_type_from_its_place() {
    output("fn f(xs: [Int]) -> [String] {\n  if len(xs) > 0 { return [] }\n  []\n}\nprint f([])\nvar g = [[1], []]\ng[0] = []\ng = []\nlet h = if true { [] } else { [1] }\nlet i = if true { [1] } else { [] }\nlet j: [[Int]] = [[]]");
    assert_eq!(located("var xs = []"), (Code::E217, 1, 10));
    assert_eq!(located("print len([])"), (Code::E217, 1, 11));
    assert_eq!(located("let xs: [Int] = [1.5]"), (Code::E220, 1, 18));
    assert_eq!(located("let x: Int = 1.5"), (Code::E209, 1, 14));
}

#[test]
fn list_types_are_checked() {
    assert_eq!(located("print [1, \"a\"]"), (Code::E220, 1, 11));
    assert_eq!(located("print [nil]"), (Code::E220, 1, 8));
    assert_eq!(located("let x = 1\nprint x[0]"), (Code::E218, 2, 7));
    assert_eq!(located("print len(\"abc\")"), (Code::E218, 1, 11));
    assert_eq!(located("print len([1], [2])"), (Code::E214, 1, 7));
    assert_eq!(located("print [1][true]"), (Code::E219, 1, 11));
    assert_eq!(located("var xs = [1]\nxs[0] = 1.5"), (Code::E209, 2, 9));
    assert_eq!(located("let xs = [1]\nxs[0] = 2"), (Code::E207, 2, 1));
    assert_eq!(located("fn f(xs: [Int]) { xs[0] = 1 }"), (Code::E208, 1, 19));
    assert_eq!(located("print [1] == [1.0]"), (Code::E220, 1, 15));
    assert_eq!(located("let a = [1]\nlet b = [1.0]\nprint a == b"), (Code::E204, 3, 7));
    assert_eq!(located("print [1] < [2]"), (Code::E204, 1, 7));
    assert_eq!(located("fn len(x: Int) -> Int { x }"), (Code::E213, 1, 4));
    assert_eq!(located("f()[0] = 1"), (Code::E106, 1, 8));
    assert!(error("let xs = [1]\nprint xs + 2").contains("put it in a list"));
    assert!(error("let xs = [1]\nxs.append(2)").contains("no methods"));
}

#[test]
fn an_index_out_of_range_stops_the_program() {
    assert_eq!(located("let xs = [1, 2]\nprint xs[2]"), (Code::E306, 2, 10));
    assert_eq!(located("let xs = [1, 2]\nprint xs[-1]"), (Code::E306, 2, 10));
    assert_eq!(located("var g = [[1], [2]]\ng[1][5] = 0"), (Code::E306, 2, 6));
    assert_eq!(located("var g = [[1], [2]]\ng[5][5] = 0"), (Code::E306, 2, 3));
    assert!(error("let xs = [1, 2]\nprint xs[2]").contains("for a list with 2 items (help: indexes go from 0 to 1)"));
    assert!(error("let xs: [Int] = []\nprint xs[0]").contains("an empty list"));
}

#[test]
fn for_loops() {
    assert_eq!(output("for x in [1, 2] { print x }\nfor i, s in [\"a\", \"b\"] {\n  print i\n  print s\n}\nfor i in 2..4 { print i }\nfor i in 4..2 { print i }"), "1\n2\n0\na\n1\nb\n2\n3\n");
    assert_eq!(output("for i in 0..9 {\n  if i == 1 { continue }\n  if i == 3 { break }\n  print i\n}"), "0\n2\n");
    // What it goes through is read once.
    assert_eq!(output("var xs = [1, 2]\nfor i, x in xs {\n  xs[1] = 9\n  xs = xs + [x]\n}\nprint xs\nvar n = 2\nfor i in 0..n {\n  if n < 9 { n = n + 1 }\n}\nprint n"), "[1, 9, 1, 2]\n4\n");
    let limit = "var n = 0\nfor i in 9223372036854775805..9223372036854775807 { n = n + 1 }\nprint n";
    assert_eq!(output(limit), "2\n");
}

#[test]
fn for_headers_are_checked() {
    assert_eq!(located("for i in 3 { print i }"), (Code::E218, 1, 10));
    assert_eq!(located("for i in 0..1.5 { print i }"), (Code::E219, 1, 13));
    assert_eq!(located("for x in [1] { x = 2 }"), (Code::E221, 1, 16));
    assert_eq!(located("for i, i in [1] { print i }"), (Code::E206, 1, 1));
    assert_eq!(located("for i, x in 0..3 { print i }"), (Code::E104, 1, 14));
    assert_eq!(located("for x in [1] { let y = x }\nprint x"), (Code::E201, 2, 7));
    // An invariant sees the position, not the item.
    assert_eq!(located("for i, x in [1]\n  invariant x > 0\n{}"), (Code::E201, 2, 13));
}

#[test]
fn quantifiers_are_checked_as_they_run() {
    let program = "let xs = [1, 2, 3]\nassert forall x in xs: x > 0\nassert exists i, x in xs: x == 3 and i == 2\nassert not (exists i in 0..3: xs[i] == 4)\nassert forall i in 5..2: false\nassert (forall x in xs: x < 3) == false";
    output(program);
    assert_eq!(located("assert forall x in [1, 2]: x < 2"), (Code::E407, 1, 8));
    // Every item has to work, even after one that decides.
    assert_eq!(located("let xs = [1]\nassert exists i in 0..2: xs[i] == 1"), (Code::E306, 2, 29));
    assert_eq!(located("print forall x in [1]: x > 0"), (Code::E409, 1, 7));
    assert_eq!(located("assert exists x in [1]: print x"), (Code::E104, 1, 25));
    assert_eq!(located("fn f(n: Int)\n  requires len([n + 1]) == 1\n{}\nf(9223372036854775807)"), (Code::E405, 2, 17));
    // Their names hide the ones outside.
    output("let x = 5\nassert (forall x in [1]: x == 1) and x == 5");
}

#[test]
fn the_repl_waits_for_a_list_to_close() {
    assert!(more("let xs = [1,\n"));
    assert!(more("let xs = [1\n"));
    assert!(more("for x in [1]\n"));
    assert!(!more("let xs = [1]\n"));
}

#[test]
fn the_repl_waits_for_a_struct_to_close() {
    let point = "struct P {\n  x: Int\n  y: Int\n}\n";
    assert!(more(&format!("{point}let p = P(\n")));
    assert!(more(&format!("{point}let p = P(x: 1,\n")));
    assert!(more(&format!("{point}let p = P(x: 1\n")));
    assert!(!more(&format!("{point}let p = P(x: 1, y: 2)\n")));
    assert!(!more(&format!("{point}let p = P(1,\n")));
}

#[test]
fn fmt_lists_and_loops() {
    let source = "var  xs:[Int]=[ 1,2 , ]\nxs[ 0 ]=xs [1]\nfor i,x in xs invariant i>=0 {print x}\nfor i in 0 .. len( xs ) {\nprint i }\nassert forall i in 0..2:exists x in xs:x==xs[i]";
    let expected = "var xs: [Int] = [1, 2]\nxs[0] = xs[1]\nfor i, x in xs\n  invariant i >= 0\n{\n  print x\n}\nfor i in 0..len(xs) { print i }\nassert forall i in 0..2: exists x in xs: x == xs[i]\n";
    assert_eq!(formatted(source), expected);
    let long = format!("let xs = [{}]", ["1000000"; 12].join(", "));
    assert_eq!(formatted(&long), format!("let xs = [\n{}]\n", "  1000000,\n".repeat(12)));
    assert_eq!(formatted("let xs = [ # first\n  1, # one\n  2\n]"), "let xs = [\n  # first\n  1,  # one\n  2,\n]\n");
}

// --- Maps (D24) ---

#[test]
fn maps_are_values() {
    assert_eq!(output("var a = [\"x\": 1]\nlet b = a\na[\"x\"] = 9\na[\"y\"] = 2\nprint a\nprint b"), "[\"x\": 9, \"y\": 2]\n[\"x\": 1]\n");
    assert_eq!(output("fn f(m: [Int: Int]) -> [Int: Int] {\n  var n = m\n  n[0] = 0\n  n\n}\nlet a = [0: 5]\nprint f(a)\nprint a"), "[0: 0]\n[0: 5]\n");
    assert_eq!(output("var g = [1: [1], 2: [2]]\nlet h = g\ng[1][0] = 7\ng[2] = g[2] + [3]\nprint g\nprint h"), "[1: [7], 2: [2, 3]]\n[1: [1], 2: [2]]\n");
    assert_eq!(output("var g = [\"a\": [\"b\": 1]]\nlet row = g[\"a\"]\ng[\"a\"][\"c\"] = 2\nprint g\nprint row"), "[\"a\": [\"b\": 1, \"c\": 2]]\n[\"b\": 1]\n");
}

#[test]
fn map_operations() {
    assert_eq!(output("let m = [\"a\\n\": 1.5, \"b\": 2.0]\nprint m\nprint len(m)\nprint keys(m)\nprint m[\"b\"]\nprint \"b\" in m\nprint \"c\" in m\nprint not \"c\" in m"), "[\"a\\n\": 1.5, \"b\": 2.0]\n2\n[\"a\\n\", \"b\"]\n2.0\ntrue\nfalse\ntrue\n");
    // Keys keep the order they came in, also when their value changes.
    assert_eq!(output("var m = [3: 0, 1: 0]\nm[2] = 0\nm[3] = 5\nprint m\nprint keys(m)"), "[3: 5, 1: 0, 2: 0]\n[3, 1, 2]\n");
    assert_eq!(output("print [1: \"a\", 2: \"b\", 1: \"c\"]"), "[1: \"c\", 2: \"b\"]\n");
    // The order doesn't matter to `==`.
    assert_eq!(output("let m = [1: 2, 3: 4]\nprint m == [3: 4, 1: 2]\nprint m == [1: 2]\nprint m == [1: 2, 3: 5]\nprint m != [1: 2, 5: 4]\nprint [:] == m"), "true\nfalse\nfalse\ntrue\nfalse\n");
    assert_eq!(output("let h = 1e308 * 10.0\nlet m = [1: h - h]\nprint m == m\nprint [1: [2: 3]] == [1: [2: 3]]"), "false\ntrue\n");
    assert_eq!(output("let m = [true: \"yes\", false: \"no\"]\nfor b in keys(m) { print m[b] }\nlet empty: [Int: Int] = [:]\nprint empty\nprint keys(empty)"), "yes\nno\n[:]\n[]\n");
    // What it goes through is read once.
    assert_eq!(output("var m = [1: 1]\nfor k in keys(m) { m[k + 1] = 1 }\nprint m"), "[1: 1, 2: 1]\n");
    assert_eq!(output("print [\n  1: 2,\n  3:\n    4,\n]"), "[1: 2, 3: 4]\n");
}

#[test]
fn an_empty_map_takes_its_type_from_its_place() {
    output("fn f(m: [Int: Int]) -> [String: [Int]] {\n  if len(m) > 0 { return [:] }\n  [\"a\": []]\n}\nprint f([:])\nvar g = [1: [2: 3], 4: [:]]\ng[1] = [:]\ng = [:]\nlet h = if true { [:] } else { [1: 2] }\nlet i = [[1: 2], [:]]");
    assert_eq!(located("var m = [:]"), (Code::E217, 1, 9));
    assert_eq!(located("print len([:])"), (Code::E217, 1, 11));
    assert!(error("let m: [Int: Int] = []").contains("an empty map is `[:]`"));
    assert!(error("let xs: [Int] = [:]").contains("an empty list is `[]`"));
}

#[test]
fn map_types_are_checked() {
    assert_eq!(located("print [1: 2, \"a\": 3]"), (Code::E222, 1, 14));
    assert_eq!(located("print [1: 2, 2: \"a\"]"), (Code::E220, 1, 17));
    assert_eq!(located("print [1: nil]"), (Code::E220, 1, 11));
    assert_eq!(located("print [1: 2][\"a\"]"), (Code::E222, 1, 14));
    assert_eq!(located("print \"a\" in [1: 2]"), (Code::E222, 1, 7));
    assert_eq!(located("print [1.5: 2]"), (Code::E223, 1, 8));
    assert_eq!(located("print [[1]: 2]"), (Code::E223, 1, 8));
    assert_eq!(located("fn f(m: [Float: Int]) {}"), (Code::E223, 1, 10));
    assert_eq!(located("fn f(m: [Int: Nil]) {}"), (Code::E220, 1, 15));
    assert_eq!(located("fn f(m: [Nil]) {}"), (Code::E220, 1, 10));
    assert_eq!(located("print 1 in [1]"), (Code::E218, 1, 7));
    assert_eq!(located("print keys([1])"), (Code::E218, 1, 12));
    assert_eq!(located("for k in [1: 2] { print k }"), (Code::E218, 1, 10));
    assert_eq!(located("print [1: 2] + [3: 4]"), (Code::E203, 1, 7));
    assert_eq!(located("print [1: 2] == [1: 2.0]"), (Code::E220, 1, 21));
    assert_eq!(located("let m = [1: 2]\nm[1] = 3"), (Code::E207, 2, 1));
    assert_eq!(located("var m = [1: 2]\nm[1] = 3.0"), (Code::E209, 2, 8));
    assert_eq!(located("fn keys(x: Int) -> Int { x }"), (Code::E213, 1, 4));
    assert!(error("for k in [1: 2] { print k }").contains("for k in keys("));
    assert!(error("let m = {\"a\": 1}").contains("with brackets"));
    assert!(error("print 1 in [1]").contains("exists"));
}

#[test]
fn a_missing_key_stops_the_program() {
    assert_eq!(located("let m = [1: 2]\nprint m[3]"), (Code::E307, 2, 9));
    assert_eq!(located("var g = [1: [2]]\ng[3][0] = 5"), (Code::E307, 2, 3));
    assert_eq!(located("var g = [1: [2]]\ng[1][7] = 5"), (Code::E306, 2, 6));
    assert!(error("print [\"a\": 1][\"b\\n\"]").contains("no key \"b\\n\" (help: check it first: `if k in m { ... }`)"));
    assert!(error("print [true: 1][false]").contains("no key false"));
    // In a contract too, when the REPL checks it.
    assert_eq!(located("let m = [1: 2]\nassert m[3] == 0"), (Code::E307, 2, 10));
}

#[test]
fn maps_in_contracts_as_they_run() {
    output("let m = [1: 2, 3: 4]\nassert forall k in keys(m): k in m and m[k] == k + 1\nassert exists i, k in keys(m): i == 1 and k == 3\nassert not (2 in m) and len(m) == 2 and m == [3: 4, 1: 2]");
    assert_eq!(located("let m = [1: 2]\nassert 2 in m"), (Code::E407, 2, 8));
    assert_eq!(located("fn f(n: Int)\n  requires len([n + 1: 1]) == 1\n{}\nf(9223372036854775807)"), (Code::E405, 2, 17));
}

#[test]
fn the_repl_waits_for_a_map_to_close() {
    assert!(more("let m = [1: 2,\n"));
    assert!(more("let m = [1:\n"));
    assert!(!more("let m = [:]\n"));
}

#[test]
fn fmt_maps() {
    let source = "var  m:[ Int:[ String :Int] ]=[ 1:[\"a\" :2 , ] , ]\nm[ 1 ][\"b\"]=3\nif not( 2 in m) { m [2]=[ : ] }";
    let expected = "var m: [Int: [String: Int]] = [1: [\"a\": 2]]\nm[1][\"b\"] = 3\nif not (2 in m) { m[2] = [:] }\n";
    assert_eq!(formatted(source), expected);
    let pairs: Vec<String> = (10..22).map(|i| format!("{}: 1000", i)).collect();
    let long = format!("let m = [{}]", pairs.join(", "));
    let lines: String = pairs.iter().map(|pair| format!("  {},\n", pair)).collect();
    assert_eq!(formatted(&long), format!("let m = [\n{}]\n", lines));
    assert_eq!(formatted("let m = [ # first\n  1: 2, # one\n  3: 4\n]"), "let m = [\n  # first\n  1: 2,  # one\n  3: 4,\n]\n");
}

// --- Text, conversions and input (D26) ---

#[test]
fn values_become_text() {
    assert_eq!(output("print str(3) + str(-2.0) + str(true) + str(\"x\")\nprint str([1.5]) + str([\"a\": [\"b\"]])\nprint str(\"\") == \"\""), "3-2.0truex\n[1.5][\"a\": [\"b\"]]\ntrue\n");
    // As `print` writes it, whatever it is.
    for value in ["1e300", "0.1 + 0.2", "-0.0", "9223372036854775807", "[[1], []]", "[1: false]"] {
        let printed = output(&format!("print {}", value));
        assert_eq!(output(&format!("print str({})", value)), printed);
    }
}

#[test]
fn text_becomes_numbers() {
    assert_eq!(output("print int(\"42\")\nprint int(\"-7\")\nprint int(\"007\")\nprint int(\"-9223372036854775808\")"), "42\n-7\n7\n-9223372036854775808\n");
    assert_eq!(output("print float(\"2.5\")\nprint float(\"-1e3\")\nprint float(\"2E-1\")\nprint float(\"3\")\nprint float(3)"), "2.5\n-1000.0\n0.2\n3.0\n3.0\n");
    assert_eq!(output("print int(2.9)\nprint int(-2.9)\nprint int(1e18)"), "2\n-2\n1000000000000000000\n");
    let ints = ["", "-", "+1", " 1", "1 ", "1.0", "1e3", "x", "--1", "9223372036854775808", "٣"];
    for text in ints {
        assert_eq!(output(&format!("print is_int(\"{}\")", text)), "false\n", "{}", text);
        assert_eq!(located(&format!("print int(\"{}\")", text)), (Code::E308, 1, 11), "{}", text);
    }
    for text in ["", "-", ".5", "5.", "1e", "1e+", "inf", "NaN", "1e999", "1.2.3", "1_000", " 1.5", "0x10"] {
        assert_eq!(output(&format!("print is_float(\"{}\")", text)), "false\n", "{}", text);
        assert_eq!(located(&format!("print float(\"{}\")", text)), (Code::E308, 1, 13), "{}", text);
    }
    assert_eq!(output("print is_int(\"12\") and is_float(\"12\") and is_float(\"1.5e+3\")"), "true\n");
    for value in ["1e300", "9223372036854775808.0", "-1e19", "1e308 * 10.0", "1e308 * 10.0 - 1e308 * 10.0"] {
        assert_eq!(located(&format!("print int({})", value)), (Code::E308, 1, 11), "{}", value);
    }
    assert!(error("print int(\"a\\n\")").contains("\"a\\n\" isn't an Int (help: check it first: `if is_int(s) { ... }`)"));
    assert!(error("print float(\"a\")").contains("\"a\" isn't a Float (help: check it first: `if is_float(s)"));
    assert!(error("print int(1e300)").contains("1e300 doesn't fit in an Int"));
}

#[test]
fn split_and_join() {
    assert_eq!(output("print split(\"a,b,,c\", \",\")\nprint split(\"\", \",\")\nprint split(\"héy\", \"\")\nprint split(\"\", \"\")\nprint split(\"a--b\", \"--\")"), "[\"a\", \"b\", \"\", \"c\"]\n[\"\"]\n[\"h\", \"é\", \"y\"]\n[]\n[\"a\", \"b\"]\n");
    assert_eq!(output("print join([\"a\", \"b\"], \", \")\nprint join([], \",\")\nprint join([\"x\"], \",\")\nprint join(split(\"a b\", \" \"), \"\")"), "a, b\n\nx\nab\n");
}

#[test]
fn input_is_the_lines_of_standard_input() {
    // Without line breaks of either kind.
    assert_eq!(output("print input()"), "[\"3 x\", \"\", \"-4.5\", \"é\"]\n");
    assert_eq!(output("fn f() -> Int { len(input()) }\nprint f()\nfor i, line in input() {\n  if i == 2 { print float(line) }\n}"), "4\n-4.5\n");
    let mut repl = Interpreter::new();
    let found = crate::run("input()", &mut repl).unwrap_err();
    assert_eq!(found[0].code, Code::E309);
}

#[test]
fn arguments_of_the_text_functions_are_checked() {
    for (source, code, column) in [
        ("int(3)", Code::E215, 5),
        ("int(true)", Code::E215, 5),
        ("float(2.5)", Code::E215, 7),
        ("str(nil)", Code::E215, 5),
        ("is_int(3)", Code::E215, 8),
        ("is_float(3.0)", Code::E215, 10),
        ("split(1, \",\")", Code::E215, 7),
        ("split(\"a\", 1)", Code::E215, 12),
        ("split(\"a\")", Code::E214, 1),
        ("join(\"a\", \",\")", Code::E215, 6),
        ("join([1], \",\")", Code::E220, 7),
        ("join([\"a\"], 1)", Code::E215, 13),
        ("input(1)", Code::E214, 1),
        ("len(\"abc\")", Code::E218, 5),
        ("str([])", Code::E217, 5),
    ] {
        assert_eq!(located(source), (code, 1, column), "{}", source);
    }
    for name in ["str", "int", "float", "is_int", "is_float", "split", "join", "input"] {
        assert_eq!(located(&format!("fn {}() {{}}", name)), (Code::E213, 1, 4));
        // A variable can have the name, as with any function.
        output(&format!("let {} = 1\nprint {}", name, name));
    }
    assert!(error("print \"a\" + 1").contains("`str(x)`"));
    assert!(error("print len(\"abc\")").contains("len(split(s, \"\"))"));
}

#[test]
fn text_in_contracts_as_they_run() {
    output("fn f(s: String) -> Int\n  requires is_int(s) and len(split(s, \"\")) < 5\n  ensures result == int(s) + 1 and str(result) != s\n{ int(s) + 1 }\nprint f(\"12\")");
    assert_eq!(located("fn f(s: String)\n  requires is_int(s)\n{}\nf(\"x\")"), (Code::E403, 4, 1));
    assert_eq!(located("fn f(s: String)\n  requires int(s) > 0\n{}\nf(\"x\")"), (Code::E308, 2, 16));
    assert_eq!(located("fn f()\n  requires len(input()) > 0\n{}"), (Code::E401, 2, 16));
    assert_eq!(located("fn f(n: Int)\n  requires str(n + 1) != \"\"\n{}\nf(9223372036854775807)"), (Code::E405, 2, 16));
}

/// What the verifier takes for granted about these functions.
#[test]
fn text_facts_are_true() {
    use crate::builtin::{float_in, int_in, split};
    let mut random = crate::verifier_tests::Random::new(1);
    for _ in 0..20_000 {
        let mut text = |most| -> String {
            (0..random.below(most)).map(|_| random.pick(&["a", "b", " ", "é", "1", "-", ".", "e"])).collect()
        };
        let (text, separator) = (text(9), text(3));
        let parts: Vec<String> = split(&text, &separator);
        assert_eq!(parts.join(&separator), text);
        assert!(separator.is_empty() || !parts.is_empty());
        if int_in(&text).is_some() {
            assert!(float_in(&text).is_some());
        }
        let mut number = |most| -> String {
            (0..random.below(most)).map(|_| random.pick(&["-", "a", "0", "0", "1", "5", "9", "9"])).collect()
        };
        for text in [number(4), number(22)] {
            // `texts::digits`.
            let characters: Vec<String> = split(&text, "");
            let digit = |c: &String| "0" <= c.as_str() && c.as_str() <= "9";
            let minus = characters.first().is_some_and(|c| c == "-");
            if let Some(n) = int_in(&text) {
                assert!(!characters.is_empty());
                assert!(n >= 0 || minus && characters.len() >= 2);
                assert!(n <= 0 || !minus);
                assert!(characters[1..].iter().all(digit) && (minus || digit(&characters[0])));
                if let Ok(count @ 1..=18) = u32::try_from(characters.len()) {
                    assert!(-10i64.pow(count - 1) < n && n < 10i64.pow(count));
                }
            }
            if (1..=18).contains(&characters.len()) && characters.iter().all(digit) {
                assert!(int_in(&text).is_some_and(|n| n >= 0));
            }
        }
        let shift = random.below(64);
        let n = random.below(u64::MAX) as i64 >> shift;
        for n in [n, -n] {
            assert_eq!(int_in(&n.to_string()), Some(n));
        }
    }
    assert_eq!(int_in(&i64::MIN.to_string()), Some(i64::MIN));
}

// --- Remainders, order, sorting, removing, slices and long conditions (D30) ---

#[test]
fn remainders() {
    assert_eq!(output("print 7 % 3\nprint -7 % 3\nprint 7 % -3\nprint -7 % -3\nprint 6 % 3"), "1\n2\n-2\n-1\n0\n");
    // The same precedence as `*`, and it never overflows.
    assert_eq!(output("print 1 + 7 % 4 * 2\nprint (0 - 9223372036854775807 - 1) % -1"), "7\n0\n");
    assert_eq!(located("let z = 0\nprint 5 % z"), (Code::E302, 2, 7));
    assert_eq!(located("print 5.0 % 2"), (Code::E203, 1, 7));
}

#[test]
fn ordering_strings() {
    let source = "print \"B\" < \"a\"\nprint \"a\" < \"ab\"\nprint \"é\" > \"z\"\nprint \"a\" >= \"a\"\nprint \"\" < \"\"";
    assert_eq!(output(source), "true\ntrue\ntrue\ntrue\nfalse\n");
    assert_eq!(located("print \"a\" < 1"), (Code::E204, 1, 7));
    assert_eq!(located("print [1] < [2]"), (Code::E204, 1, 7));
    assert_eq!(located("print true < false"), (Code::E204, 1, 7));
}

#[test]
fn sorting() {
    assert_eq!(output("let xs = [3, 1, 2, 1]\nprint sort(xs)\nprint xs"), "[1, 1, 2, 3]\n[3, 1, 2, 1]\n");
    assert_eq!(output("print sort([\"b\", \"B\", \"\", \"ab\"])\nprint sort([2.5, -1.0])"), "[\"\", \"B\", \"ab\", \"b\"]\n[-1.0, 2.5]\n");
    assert_eq!(output("let xs: [Int] = []\nprint sort(xs)"), "[]\n");
    assert_eq!(located("let nan = 1e308 * 10.0 - 1e308 * 10.0\nprint sort([1.0, nan])"), (Code::E305, 2, 12));
    for wrong in ["sort([true])", "sort([[1]])", "sort([1: 2])", "sort(\"ba\")"] {
        assert_eq!(located(&format!("print {}", wrong)), (Code::E215, 1, 12), "{}", wrong);
    }
}

#[test]
fn removing() {
    let source = "var m = [\"a\": 1, \"b\": 2, \"c\": 3]\nlet old = m\nm = remove(m, \"a\")\nprint m\nprint old\nprint \"a\" in m\nm[\"a\"] = 9\nprint m";
    assert_eq!(output(source), "[\"b\": 2, \"c\": 3]\n[\"a\": 1, \"b\": 2, \"c\": 3]\nfalse\n[\"b\": 2, \"c\": 3, \"a\": 9]\n");
    assert_eq!(output("let xs = [5, 6, 7]\nprint remove(xs, 1)\nprint xs"), "[5, 7]\n[5, 6, 7]\n");
    // What isn't there can't be removed.
    assert_eq!(located("print remove([1: 2], 3)").0, Code::E307);
    assert_eq!(located("print remove([1, 2], 2)").0, Code::E306);
    assert_eq!(located("print remove([1, 2], -1)").0, Code::E306);
    assert_eq!(located("print remove([\"a\"], \"a\")").0, Code::E219);
    assert_eq!(located("print remove([1: 2], \"a\")").0, Code::E222);
    assert_eq!(located("print remove(\"abc\", 1)").0, Code::E215);
}

#[test]
fn slices() {
    let source = "let xs = [1, 2, 3, 4]\nprint xs[1..3]\nprint xs[0..len(xs)]\nprint xs[4..4]\nprint [[1, 2], [3]][0..1][0][1..2]";
    assert_eq!(output(source), "[2, 3]\n[1, 2, 3, 4]\n[]\n[2]\n");
    // Out of range is always an error: it never gives fewer items.
    for wrong in ["1..5", "-1..2", "3..2", "5..5"] {
        assert_eq!(located(&format!("let xs = [1, 2, 3, 4]\nprint xs[{}]", wrong)).0, Code::E306, "{}", wrong);
    }
    assert_eq!(located("print [1, 2][0..1.0]").0, Code::E219);
    assert_eq!(located("print \"abc\"[0..1]").0, Code::E218);
    assert_eq!(located("print [1: 2][0..1]").0, Code::E218);
    // Both ends are written, and a slice can't be assigned.
    assert_eq!(located("print [1, 2][1..]").0, Code::E104);
    assert_eq!(located("print [1, 2][..1]").0, Code::E104);
    assert!(diagnostics("var xs = [1, 2]\nxs[0..1] = [3]").len() == 1);
}

#[test]
fn an_expression_can_go_on_the_next_line() {
    // After an operator, always; before `and` and `or`, always.
    assert_eq!(output("let a = 1 +\n  2\nprint a"), "3\n");
    assert_eq!(output("let b = true\n  and false\n  or true\nprint b"), "true\n");
    assert_eq!(output("if 1 < 2\n  and 2 < 3 { print \"yes\" }"), "yes\n");
    // Before any other, only inside parentheses. Outside, `-1` is another item.
    assert_eq!(output("let c = (1\n  - 1\n  * 5)\nprint c"), "-4\n");
    assert_eq!(output("let d = 1\n-1\nprint d"), "1\n");
    // A block inside parentheses has its own lines.
    assert_eq!(output("print ({\n  let e = 1\n  -e\n})"), "-1\n");
    assert_eq!(output("print len([1,\n  2 +\n  3])"), "2\n");
    // Comments and blank lines in between don't matter.
    assert_eq!(output("let g = true # one\n\n  # two\n  and true\nprint g"), "true\n");
    // A `forall` can start its condition on the next line.
    assert_eq!(output("assert forall x in [1, 2]:\n  x > 0\nprint 1"), "1\n");
}

#[test]
fn fmt_breaks_long_conditions() {
    let source = "fn reversed(xs: [Int]) -> [Int]\n  ensures len(result) == len(xs) and forall i in 0..len(xs): result[i] == xs[len(xs) - 1 - i] and i >= 0\n{ xs }";
    let expected = "\
fn reversed(xs: [Int]) -> [Int]
  ensures len(result) == len(xs)
    and forall i in 0..len(xs): result[i] == xs[len(xs) - 1 - i] and i >= 0
{
  xs
}
";
    assert_eq!(formatted(source), expected);
    // What fits goes back to one line.
    assert_eq!(formatted("let a = true\n  and false\n  or true"), "let a = true and false or true\n");
    assert_eq!(formatted("print (1\n  + 2)\nprint xs[ a .. b+1 ]\nprint a%b"), "print (1 + 2)\nprint xs[a..b + 1]\nprint a % b\n");
    // `or` breaks before `and`: each line is one of the options.
    let (a, b, c) = ("a".repeat(30), "b".repeat(30), "c".repeat(30));
    let source = format!("let x = {a} and {b} or {c} and {a}");
    assert_eq!(formatted(&source), format!("let x = {a} and {b}\n  or {c} and {a}\n"));
    let source = format!("if {a} and {b} and {c} and x {{ print 1 }}");
    let expected = format!("if {a}\n  and {b}\n  and {c}\n  and x\n{{\n  print 1\n}}\n");
    let got = formatted(&source);
    assert!(got == expected || !got.contains("\n{"), "{}", got);
}

// --- Structs (D31) ---

/// A program that has this struct in its first four lines.
fn with_expense(source: &str) -> String {
    format!("struct Expense {{\n  name: String\n  amount: Int\n}}\n{}", source)
}

#[test]
fn structs() {
    let source = with_expense(
        "var e = Expense(amount: 3, name: \"bread\")\nlet old = e\ne.amount = e.amount + 1\nprint e\nprint old.amount\nprint e == old\nprint old == Expense(name: \"bread\", amount: 3)\nprint str(e) + \"!\"",
    );
    assert_eq!(
        output(&source),
        "Expense(name: \"bread\", amount: 4)\n3\nfalse\ntrue\nExpense(name: \"bread\", amount: 4)!\n"
    );
    // The declaration can come later, and commas are fine.
    assert_eq!(output("print P(x: 1, y: 2.5).y\nstruct P { x: Int, y: Float, }"), "2.5\n");
    // The values are worked out as they are written.
    let source = with_expense(
        "var n = 0\nlet e = Expense(amount: { n = n + 1\n n }, name: { n = n * 10\n str(n) })\nprint e\nfn make(n: Int) -> Expense {\n  Expense(name: \"x\", amount: if n > 0 { n } else { return Expense(name: \"none\", amount: 0) })\n}\nprint make(2)\nprint make(-2)",
    );
    assert_eq!(
        output(&source),
        "Expense(name: \"10\", amount: 1)\nExpense(name: \"x\", amount: 2)\nExpense(name: \"none\", amount: 0)\n"
    );
    // A function can't change the one of its caller.
    let source = with_expense("fn f(e: Expense) -> Expense {\n  var new = e\n  new.name = \"f\"\n  new\n}\nlet e = Expense(name: \"a\", amount: 1)\nprint f(e).name + e.name");
    assert_eq!(output(&source), "fa\n");
    // A field can be a keyword of the libraries, and a NaN isn't equal to itself.
    assert_eq!(output("struct S {\n  len: Float\n}\nlet inf = 1e308 * 10.0\nlet s = S(len: inf - inf)\nprint s == s\nprint s != s"), "false\ntrue\n");
}

#[test]
fn structs_inside_other_values() {
    let source = "\
struct Point {
  x: Int
  y: Int
}
struct Line {
  from: Point
  points: [Point]
  names: [String: Point]
}
let p = Point(x: 1, y: 2)
var line = Line(from: p, points: [p, p], names: [\"a\": p])
line.from.x = 10
line.points[1].y = 20
line.points = line.points + [Point(x: 0, y: 0)]
line.names[\"a\"].x = 30
line.names[\"b\"] = p
print line
print p
var lines = [line]
lines[0].points[0].x = 7
print lines[0].points[0]
print line.points[0]
print lines == [line]
print (if true { line } else { lines[0] }).from.y
";
    let shown = "Line(from: Point(x: 10, y: 2), points: [Point(x: 1, y: 2), Point(x: 1, y: 20), Point(x: 0, y: 0)], names: [\"a\": Point(x: 30, y: 2), \"b\": Point(x: 1, y: 2)])";
    let rest = "Point(x: 1, y: 2)\nPoint(x: 7, y: 2)\nPoint(x: 1, y: 2)\nfalse\n2\n";
    assert_eq!(output(source), format!("{}\n{}", shown, rest));
    assert_eq!(located(&source.replace("points[1].y", "points[2].y")).0, Code::E306);
    assert_eq!(located(&source.replace("names[\"a\"].x", "names[\"z\"].x")).0, Code::E307);
}

#[test]
fn sorting_by_a_field() {
    // Those with the same value keep their order.
    let source = "\
struct P {
  name: String
  age: Int
  size: Float
}
let ps = [P(name: \"b\", age: 2, size: 1.5), P(name: \"a\", age: 2, size: 0.5), P(name: \"c\", age: 1, size: 1.5)]
fn names(ps: [P]) -> String {
  var out: [String] = []
  for p in ps { out = out + [p.name] }
  join(out, \"\")
}
let age = 0
print names(sort(ps, age))
print names(sort(ps, name))
print names(sort(ps, size))
print names(sort(sort(ps, name), age))
print names(ps)
";
    assert_eq!(output(source), "cba\nabc\nabc\ncab\nbac\n");
    let nan = "struct P {\n  x: Float\n}\nlet inf = 1e308 * 10.0\nprint sort([P(x: 1.0), P(x: inf - inf)], x)";
    assert_eq!(located(nan).0, Code::E305);
}

#[test]
fn struct_mistakes() {
    let e = "let e = Expense(name: \"a\", amount: 1)\n";
    for (source, code, line, column) in [
        ("print e.total", Code::E224, 6, 9),
        ("print 3.name", Code::E224, 6, 9),
        ("print Expense(name: \"a\")", Code::E225, 6, 7),
        ("print Expense(\"a\", 1)", Code::E225, 6, 15),
        ("print Expense(name: \"a\", amount: 1, amount: 1)", Code::E225, 6, 37),
        ("print Expense(name: \"a\", amount: 1.0)", Code::E215, 6, 34),
        ("e.amount = 2", Code::E207, 6, 1),
        ("var v = e\nv.amount = \"x\"", Code::E209, 7, 12),
        ("print e < e", Code::E204, 6, 7),
        ("let m = [e: 1]", Code::E223, 6, 10),
        ("print sort([e])", Code::E215, 6, 12),
        ("print sort([e], total)", Code::E224, 6, 17),
        ("print sort([1], amount)", Code::E215, 6, 12),
        ("print sort([e], \"amount\")", Code::E214, 6, 7),
        ("print e.show()", Code::E104, 6, 9),
        ("print Expense", Code::E201, 6, 7),
        ("print Expense{name: \"a\"}", Code::E106, 6, 14),
        ("if true {\n  struct B {\n    x: Int\n  }\n}", Code::E109, 7, 3),
        ("fn Expense() {}", Code::E213, 6, 4),
        ("struct Expense {\n  x: Int\n}", Code::E213, 6, 8),
        ("struct String {\n  x: Int\n}", Code::E213, 6, 8),
        ("struct B {\n  x: Nil\n}", Code::E220, 7, 6),
        ("struct B {\n  x: Int\n  x: Int\n}", Code::E110, 8, 3),
        ("struct B {\n}", Code::E104, 7, 1),
        ("struct B {\n  x: Int = 3\n}", Code::E105, 7, 10),
        ("struct B {\n  next: [B]\n}", Code::E226, 7, 3),
        ("struct B {\n  x: C\n}", Code::E111, 7, 6),
    ] {
        let source = with_expense(&format!("{}{}", e, source));
        assert_eq!(located(&source), (code, line, column), "{}", source);
    }
    // Two that contain each other.
    let found = diagnostics("struct A {\n  b: [B]\n}\nstruct B {\n  a: [Int: A]\n}");
    assert!(found.len() == 2 && found.iter().all(|d| d.code == Code::E226), "{}", describe(&found));
    // What someone who knows another language would write.
    assert!(error("class A {\n  x: Int\n}").contains("`struct`"));
    assert!(error("struct A {\n  x: Int\n}\nprint A {x: 1}").contains("`A(x: ...)`"));
    assert!(error("var xs = [1]\nxs.append(2)").contains("`xs = xs + [item]`"));
    assert!(error("print \"a,b\".split(\",\")").contains("`split(...)`"));
}

#[test]
fn structs_in_contracts_as_they_run() {
    let source = with_expense(
        "fn add(e: Expense, n: Int) -> Expense\n  requires e.amount >= 0\n  ensures result == Expense(name: e.name, amount: e.amount + n)\n{\n  Expense(name: e.name, amount: if n == 7 { 0 } else { e.amount + n })\n}\nassert forall x in sort([Expense(name: \"a\", amount: 1)], amount): x.amount > 0\n",
    );
    output(&(source.clone() + "print add(Expense(name: \"a\", amount: 1), 2)"));
    assert_eq!(located(&(source.clone() + "add(Expense(name: \"a\", amount: -1), 2)")).0, Code::E403);
    assert_eq!(located(&(source.clone() + "add(Expense(name: \"a\", amount: 1), 7)")).0, Code::E404);
    // An amount that doesn't fit in the field.
    assert_eq!(located(&(source + "add(Expense(name: \"a\", amount: 9223372036854775807), 7)")).0, Code::E405);
}

#[test]
fn structs_in_the_repl() {
    let mut repl = Interpreter::capturing();
    let mut run = |source: &str| crate::run(source, &mut repl).map_err(|e| e[0].code);
    assert!(run("struct P {\n  x: Int\n}").is_ok());
    assert!(run("var p = P(x: 1)").is_ok());
    assert!(run("p.x = 2").is_ok());
    assert!(run("fn f(p: P) -> Int { p.x }").is_ok());
    assert_eq!(run("f(p)"), Ok(Value::Int(2)));
    assert_eq!(run("struct P {\n  y: Int\n}"), Err(Code::E213));
    assert_eq!(run("p.y"), Err(Code::E224));
    assert!(more("let e = P(\n"));
    assert!(!more("struct P { x: Int }\n"));
}

#[test]
fn fmt_structs() {
    let source = "struct  P{x:Int,y : [ Int:String ]  # why\n}\nlet p=P( y:[:],x:1 )\nvar q=p\nq . x=2\nprint sort( [p] ,x )[0] . x";
    let expected = "struct P {\n  x: Int\n  y: [Int: String]  # why\n}\n\nlet p = P(y: [:], x: 1)\nvar q = p\nq.x = 2\nprint sort([p], x)[0].x\n";
    assert_eq!(formatted(source), expected);
    let text = "\"".to_string() + &"a".repeat(60) + "\"";
    let source = format!("let p = P(name: {text}, other: {text})\nstruct P {{\n  # one\n  name: String\n\n  other: String\n}}");
    let expected = format!("let p = P(\n  name: {text},\n  other: {text},\n)\n\nstruct P {{\n  # one\n  name: String\n");
    assert!(formatted(&source).starts_with(&expected), "{}", formatted(&source));
}

// --- Predicates (D32) ---

const SMALL: &str = "predicate small(x: Int) {\n  x < 10\n}\n";

#[test]
fn predicates_as_they_run() {
    let source = "\
fn f(xs: [Int], n: Int) -> Int
  requires inside(xs, n) and not inside(xs, n + 5)
  ensures small(result - 1)
{
  if n == 0 { 11 } else { xs[n] }
}
predicate small(x: Int) { x < 10 }
predicate inside(xs: [Int], x: Int) { 0 <= x and x < len(xs) }
predicate all_small(xs: [Int]) { forall x in xs: small(x) and (exists y in xs: y == x) }
predicate always() { 1 < 2 }
predicate none(xs: [Int], m: [String: Int]) { len(xs) == 0 and len(m) == 0 }
assert all_small([1, 2]) and not all_small([1, 20]) and always() and none([], [:])
";
    // Its Ints have no limits, as in any clause.
    output(&format!("{}assert small(-9223372036854775807 - 10) and not small(9223372036854775807 * 3)", source));
    assert_eq!(output(&format!("{}print f([1, 9], 1)", source)), "9\n");
    let fails = |call: &str| diagnostics(&format!("{}{}", source, call)).remove(0);
    let error = fails("f([1], 1)");
    assert_eq!(error.message, "This call breaks `requires inside(xs, n) and not inside(xs, n + 5)` of 'f' (xs = [1], n = 1)");
    assert!(error.help.unwrap().ends_with("; `inside(xs, x)` means `0 <= x and x < len(xs)`"));
    let error = fails("f([1, 2], 0)");
    assert_eq!((error.code, error.span.start.line), (Code::E404, 3));
    // What can't be worked out is an error where it is used, not inside.
    let error = fails("predicate first(xs: [Int]) { xs[0] == 1 }\nassert first([])");
    assert_eq!((error.code, error.span.start.line, error.span.start.column), (Code::E306, 14, 8));
    assert_eq!(error.help.unwrap(), "`first(xs)` means `xs[0] == 1`");
}

#[test]
fn predicate_mistakes() {
    for (source, code, line, column) in [
        ("print small(3)", Code::E409, 4, 7),
        ("if small(3) { print 1 }", Code::E409, 4, 4),
        ("let a = small", Code::E201, 4, 9),
        ("assert small(1, 2)", Code::E214, 4, 8),
        ("assert small(1.0)", Code::E215, 4, 14),
        ("assert small(x: 1)", Code::E104, 4, 14),
        ("assert smal(1)", Code::E212, 4, 8),
        ("fn g(x: Int) -> Bool { x > 1 }\nassert g(1)", Code::E401, 5, 8),
        ("fn small(x: Int) {}", Code::E213, 4, 4),
        ("struct small {\n  x: Int\n}", Code::E213, 1, 11),
        ("predicate small(x: Int) { x < 1 }", Code::E213, 4, 11),
        ("predicate len(x: Int) { x < 1 }", Code::E213, 4, 11),
        ("predicate Int(x: Int) { x < 1 }", Code::E213, 4, 11),
        ("predicate p(x: Int, x: Int) { x < 1 }", Code::E110, 4, 21),
        ("predicate p(x: Int) -> Bool { x < 1 }", Code::E104, 4, 21),
        ("predicate p(x: Int) = x < 1", Code::E105, 4, 21),
        ("predicate p(x: Int)\n  requires x > 0\n{ x < 1 }", Code::E104, 5, 3),
        ("predicate p(x: Int) {}", Code::E104, 4, 21),
        ("predicate p(x: Int) {\n  x < 1\n  x > -1\n}", Code::E104, 6, 3),
        ("predicate p(x: Int) { x + 1 }", Code::E205, 4, 23),
        ("predicate p(x: Int) { if x > 1 { true } else { false } }", Code::E401, 4, 23),
        ("let y = 1\npredicate p(x: Int) { x < y }", Code::E201, 5, 27),
        ("predicate p(x: Int) { p(x - 1) }", Code::E410, 4, 23),
        ("fn g() {\n  predicate p(x: Int) { x < 1 }\n}", Code::E109, 5, 3),
        ("let predicate = 1", Code::E105, 4, 5),
    ] {
        let source = format!("{}{}", SMALL, source);
        assert_eq!(located(&source), (code, line, column), "{}", source);
    }
    // Only the ones that go round, not who uses them.
    let found = diagnostics("predicate a(x: Int) { b(x) }\npredicate b(x: Int) { a(x) or x == 0 }\npredicate c(x: Int) { a(x) }");
    let lines: Vec<_> = found.iter().map(|error| (error.code, error.span.start.line)).collect();
    assert_eq!(lines, [(Code::E410, 1), (Code::E410, 2)]);
}

#[test]
fn predicates_stay_between_repl_inputs() {
    let mut interpreter = Interpreter::capturing();
    let mut run = |source: &str| crate::run(source, &mut interpreter).err().map(|errors| errors[0].code);
    assert_eq!(run(SMALL), None);
    assert_eq!(run("fn f(x: Int)\n  requires small(x)\n{ }"), None);
    assert_eq!(run("f(3)"), None);
    assert_eq!(run("f(30)"), Some(Code::E403));
    for again in [SMALL, "fn small() { }", "struct small {\n  x: Int\n}", "predicate f(x: Int) { x < 1 }"] {
        assert_eq!(run(again), Some(Code::E213), "{}", again);
    }
    // One with an error leaves nothing behind.
    assert_eq!(run("predicate p(x: Int) { x < y }"), Some(Code::E201));
    assert_eq!(run("predicate p(x: Int) { x < 1 }"), None);
    assert!(more("predicate p(x: Int) {") && more("predicate p(x: Int)"));
}

#[test]
fn fmt_predicates() {
    let source = "let a=1\npredicate  p( x:Int,xs:[Int] ){exists y in xs:y==x}  # why\nassert p( 1,[ 1 ] )\n";
    let expected = "let a = 1\n\npredicate p(x: Int, xs: [Int]) {  # why\n  exists y in xs: y == x\n}\n\nassert p(1, [1])\n";
    assert_eq!(formatted(source), expected);
    let source = "predicate p(\n  x: Int, # one\n  y: Int) {\n  # two\n  x < y and\n  y < 9 # three\n  # four\n}\n";
    let expected = "predicate p(\n  x: Int,  # one\n  y: Int,\n) {\n  # two\n  x < y and y < 9  # three\n  # four\n}\n";
    assert_eq!(formatted(source), expected);
    // It is in the comparison of what the program says before and after.
    let shape = |source: &str| {
        let tokens = crate::Lexer::new(source).tokenize().unwrap();
        crate::fmt::shape(&crate::Parser::new(tokens).parse().unwrap())
    };
    assert_ne!(shape("predicate p(x: Int) { x < 1 }"), shape("predicate p(x: Int) { x < 2 }"));
}

// --- Values that may be missing (D35) ---

#[test]
fn values_that_may_be_missing() {
    let find = "fn find(names: [String], name: String) -> Int? {\n  for i, other in names { if other == name { return i } }\n  nil\n}\n";
    let run = |source: &str| output(&format!("{}{}", find, source));
    assert_eq!(run("let at = find([\"a\", \"b\"], \"b\")\nif at != nil { print at + 1 }\nprint at"), "2\n1\n");
    assert_eq!(run("print find([], \"b\")\nprint find([\"b\"], \"b\") == 0"), "nil\ntrue\n");
    assert_eq!(output("var x: Int? = 3\nprint x + 1\nx = nil\nprint x\nx = 4\nprint x * 2"), "4\nnil\n8\n");
    assert_eq!(output("let xs: [Int?] = [1, nil]\nfor x in xs { print if x == nil { 0 } else { x + 1 } }"), "2\n0\n");
    assert_eq!(output("var m: [String: Int?] = [:]\nm[\"a\"] = nil\nprint \"a\" in m\nprint m"), "true\n[\"a\": nil]\n");
    // Two of them are compared as they are.
    assert_eq!(output("let a: Int? = 3\nlet b: Int? = nil\nprint a == b\nprint a != 3\nprint nil == b"), "false\nfalse\ntrue\n");
    assert_eq!(output("let s: String? = \"nil\"\nprint s == nil\nprint s"), "false\nnil\n");
    // Without a `nil`, a block or an `if` gives something, wherever it goes.
    assert_eq!(output("fn f(x: Int?) -> Int {\n  var y = x\n  y = if y != nil { y } else { 5 }\n  y\n}\nprint [f(nil), f(1)]"), "[5, 1]\n");
}

#[test]
fn what_is_sure_and_what_is_not() {
    // Each one has `a: Int?`, `s: S` with an `o: Int?`, and `n: Int`.
    let start = "struct S {\n  o: Int?\n  k: Int\n}\nfn f(p: Int?, q: S, n: Int) -> Int {\n  var a = p\n  var s = q\n";
    let sure = [
        "if a != nil { return a + 1 }",
        "if nil != a and a > 1 { return a + 1 }",
        "if a == nil or a > 1 { return 1 }\n  return a + 1",
        "if a == nil { return 1 }\n  return a + 1",
        "if a == nil { a = 1 }\n  return a + 1",
        "if not (a == nil) { return a + 1 }",
        "if s.o != nil { s.k = 2 \n return s.o + a_is(a) }",
        "if a == nil { return 1 } else { print n }\n  return a + 1",
        "if a != nil { a = a + 1 } else { a = 2 }\n  return a + 1",
        "while a == nil { a = 1 }\n  return a + 1",
        "for i in 0..n {\n    if a == nil { continue }\n    print a + 1\n  }",
        "for i in 0..n {\n    if a == nil { break }\n    print a + 1\n  }",
        "a = n\n  return a + 1",
        "s = S(o: 1, k: 2)\n  s.o = a\n  if s.o != nil { return s.o + 1 }",
        "assert a != nil\n  return a + 1",
        "if a == nil and s.o == nil { return 1 }\n  if a != nil { return a + 1 }",
        "a = if a == nil { n } else { a }\n  return a + 1",
        "a = {\n    let b = n\n    b\n  }\n  return a + 1",
        "if a != nil { for i in 0..n { print a + 1 } }",
        "let b = a\n  if b != nil {\n    a = nil\n    return b + 1\n  }",
    ];
    let source = |body: &str| format!("{start}  {}\n  n\n}}\n", body.replace("a_is(a)", "1"));
    for body in sure {
        output(&source(body));
    }
    let unsure = [
        "return a + 1",
        "if a == nil { return a + 1 }",
        "if a != nil { print 1 }\n  return a + 1",
        "if a != nil or n > 1 { return a + 1 }",
        "if a != nil and s.o != nil { print 1 } else { return a + 1 }",
        "if a != nil {\n    a = p\n    return a + 1\n  }",
        "if a == nil { print 1 }\n  return a + 1",
        "if s.o != nil {\n    s = q\n    return s.o + 1\n  }",
        "if s.o != nil { return a + 1 }",
        "if a != nil { for i in 0..n {\n    print a + 1\n    a = nil\n  } }",
        "if a != nil { while a < 9 { a = nil } }",
        "while a == nil {\n    if n > 1 { break }\n    a = 1\n  }\n  return a + 1",
        "for i in 0..n { if a == nil { return 1 } }\n  return a + 1",
        "a = if n > 1 { nil } else { n }\n  return a + 1",
        "a = {\n    print 1\n    p\n  }\n  return a + 1",
        "if a != nil and {\n    a = nil\n    true\n  } { return a + 1 }",
        "if a != nil { return a + {\n    a = nil\n    1\n  } + a }",
        "if a != nil { print {\n    a = nil\n    let e: [Int] = []\n    e\n  } == [a + 1] }",
    ];
    for body in unsure {
        let found = diagnostics(&source(body));
        assert_eq!(found.len(), 1, "{}: {}", body, describe(&found));
        assert_eq!(found[0].code, Code::E227, "{}: {}", body, describe(&found));
    }
    // Even if the other side is what tells the type of this one, it goes first.
    let first = source("if a != nil { print {\n    a = nil\n    []\n  } == [a + 1] }");
    assert!(diagnostics(&first).iter().any(|error| error.code == Code::E227));
    // What a function promises isn't something that it already has.
    let promise = "fn f(x: Int?) -> Int\n  ensures x != nil and result > x\n{\n  x + 1\n}";
    assert_eq!(located(promise), (Code::E227, 4, 3));
    output("fn f(x: Int?) -> Int\n  requires x != nil and x > 1\n  ensures result > x\n{\n  x + 1\n}");
}

#[test]
fn mistakes_with_missing_values() {
    let f = "fn f(x: Int?) -> Int? { x }\n";
    for (source, code, line, column) in [
        ("print f(1) + 1", Code::E227, 2, 7),
        ("print [1, 2][f(1)]", Code::E227, 2, 14),
        ("let y: Int = f(1)", Code::E227, 2, 14),
        ("fn g(x: Int) { }\ng(f(1))", Code::E227, 3, 3),
        ("fn g(x: Int?) -> Int { x }", Code::E227, 2, 24),
        ("let xs: [Int]? = if f(1) == 1 { [1] } else { nil }\nprint xs[0]", Code::E227, 3, 7),
        ("let xs: [Int]? = if f(1) == 1 { [1] } else { nil }\nfor x in xs { }", Code::E227, 3, 10),
        ("struct S {\n  n: Int\n}\nfn g(s: S?) {\n  var t = s\n  t.n = 3\n}", Code::E227, 7, 3),
        ("var xs: [Int]? = [1]\nxs[{\n  xs = nil\n  0\n}] = 3", Code::E227, 3, 1),
        ("struct S {\n  n: Int\n}\nvar s: S? = S(n: 1)\ns.n = {\n  s = nil\n  3\n}", Code::E227, 6, 1),
        ("var xs: [[Int]?] = [[1]]\nxs[0][0] = 3", Code::E227, 3, 1),
        ("let xs = [f(1)]\nassert xs[0] > 0", Code::E227, 3, 8),
        ("let xs = [f(1)]\nassert xs[0] == nil or xs[1] > 0", Code::E227, 3, 24),
        ("let xs = [f(1)]\nassert xs[0] != nil\nprint xs[0] + 1", Code::E227, 4, 7),
        ("var xs = [f(1)]\nassert xs[0] != nil\nxs = [nil]\nassert xs[0] > 0", Code::E227, 5, 8),
        ("let xs = [f(1), nil]\nvar i = 0\nassert xs[i] != nil\ni = 1\nassert xs[i] > 0", Code::E227, 6, 8),
        ("let x = 3\nprint x == nil", Code::E204, 3, 7),
        ("var x = nil\nx = 3", Code::E209, 3, 5),
        ("let x: Int? = \"a\"", Code::E209, 2, 15),
        ("let xs: [Int?] = [1]\nlet ys: [Int] = xs", Code::E209, 3, 17),
        ("let x = if f(1) == nil { 1 } else { nil }", Code::E210, 2, 37),
        ("let xs = [1, nil]", Code::E220, 2, 14),
        ("fn g(x: Int) -> Int? {\n  if x > 1 { return 1 }\n}", Code::E211, 3, 3),
        ("fn g(xs: [Int]) -> Int? {\n  for x in xs { return x }\n}", Code::E216, 3, 3),
        ("let m: [Int?: Int] = [:]", Code::E223, 2, 9),
        ("struct S {\n  s: S?\n}", Code::E226, 3, 3),
        ("let x: Int?? = 1", Code::E111, 2, 8),
        ("let x: Nil? = nil", Code::E111, 2, 8),
        ("let x: ? = nil", Code::E105, 2, 8),
    ] {
        let source = format!("{}{}", f, source);
        assert_eq!(located(&source), (code, line, column), "{}", source);
    }
    let help = error("let xs: [Int?] = [nil]\nassert xs[0] > 0");
    assert!(help.contains("`xs[0] == nil or ...`"), "{}", help);
    assert!(error("print [[1], nil]").contains("`[[Int]?]`"));
    assert!(error("print [1: \"a\", 2: nil]").contains("`[Int: String?]`"));
    assert!(error("let x: Int? = 1\nprint x ?? 0").contains("write `if x != nil { ... }`"));
    let help = error("var x = nil\nx = 3");
    assert!(help.contains("`var x: Int? = nil`"), "{}", help);
}

#[test]
fn missing_values_in_the_repl() {
    let mut interpreter = Interpreter::capturing();
    let mut run = |source: &str| crate::run(source, &mut interpreter).err().map(|errors| errors[0].code);
    assert_eq!(run("var x: Int? = 3"), None);
    // Each input starts again: only what it says itself is sure.
    assert_eq!(run("print x + 1"), Some(Code::E227));
    assert_eq!(run("x = nil"), None);
    assert_eq!(run("if x == nil { x = 4 }\nprint x + 1"), None);
    assert_eq!(run("x = \"a\""), Some(Code::E209));
    assert_eq!(interpreter.output(), "5\n");
}

#[test]
fn fmt_missing_values() {
    let source = "struct S{o:Int ?}\nfn f( x:[Int ?] ?,m:[String:[Int]?])->Bool?{nil}\n";
    let expected = "struct S {\n  o: Int?\n}\n\nfn f(x: [Int?]?, m: [String: [Int]?]) -> Bool? {\n  nil\n}\n";
    assert_eq!(formatted(source), expected);
}

// --- Sums (D38) ---

#[test]
fn sums_as_they_run() {
    output(
        "\
struct Lot {
  item: String
  units: Int?
}
predicate enough(xs: [Int], n: Int) { sum(x for x in xs) >= n }
let xs = [1, 2, 3, 4]
let lots = [Lot(item: \"tea\", units: 5), Lot(item: \"salt\", units: nil), Lot(item: \"tea\", units: 1)]
let m = [\"a\": 1, \"b\": 5]
assert sum(x for x in xs) == 10 and sum(1 for x in xs if x > 2) == 2 and sum(x for x in xs if x > 9) == 0
assert sum(i * x for i, x in xs) == 20 and sum(xs[i] for i in 1..3) == 5 and sum(i for i in 3..0) == 0
assert sum(x for x in xs[2..4]) == 7 and sum(m[k] for k in keys(m)) == 6
assert sum(lot.units for lot in lots if lot.units != nil and lot.item == \"tea\") == 6
assert sum(sum(y for y in xs if y < x) for x in xs) == 10
assert forall n in 0..5: enough(xs[0..n], n)
assert not enough(xs, 11) and (exists x in xs: sum(1 for y in xs if y < x) == 3)
",
    );
    // Its Ints have no limits, as in any clause, and its names hide the ones outside.
    output("let x = 5\nlet big = 9223372036854775807\nassert sum(big for x in 0..4) == big * 4 and x == 5");
    assert_eq!(located("assert sum(x for x in [1, 2]) == 4"), (Code::E407, 1, 8));
    assert_eq!(located("let xs = [1]\nassert sum(xs[i] for i in 0..2) == 1"), (Code::E306, 2, 15));
    let program = "fn f(xs: [Int]) -> Int\n  ensures result == sum(x for x in xs)\n{\n  xs[0]\n}\nprint f([4])\nprint f([4, 1])";
    assert_eq!(located(program), (Code::E404, 2, 11));
}

#[test]
fn sum_mistakes() {
    for (source, code, column) in [
        ("print sum(x for x in xs)", Code::E409, 7),
        ("if sum(x for x in xs) > 1 { print 1 }", Code::E409, 4),
        ("assert sum(xs) == 3", Code::E212, 8),
        ("assert sum(x for x in xs)", Code::E205, 8),
        ("assert sum(x > 1 for x in xs) == 1", Code::E203, 12),
        ("assert sum(x for x in [1.5]) == 1", Code::E203, 12),
        ("assert sum(x for x in xs if x) == 1", Code::E205, 29),
        ("assert sum(x for x in ms) == 1", Code::E227, 12),
        ("assert sum(y for x in xs) == 1", Code::E201, 12),
        ("assert sum(x for x in xs) == x", Code::E201, 30),
        ("assert sum(x for x in xs for y in xs) == 1", Code::E104, 26),
        ("assert sum(x for x in xs if x > 1 if x < 3) == 1", Code::E104, 35),
        ("assert sum(x for x in xs, 1) == 1", Code::E105, 25),
        ("assert count(x for x in xs) == 1", Code::E104, 16),
        ("assert len(x for x in xs) == 1", Code::E104, 14),
        ("assert sum(if x > 1 { 1 } else { 0 } for x in xs) == 1", Code::E401, 12),
    ] {
        let source = format!("let xs = [1, 2]\nlet ms: [Int?] = [1]\n{}", source);
        assert_eq!(located(&source), (code, 3, column), "{}", source);
    }
    let help = |source: &str| diagnostics(source).remove(0).help.unwrap_or_default();
    assert!(help("assert sum([1]) == 1").contains("`sum(x for x in xs)`"));
    assert!(help("assert len(x for x in [1]) == 1").contains("`sum(1 for x in xs if x > 0)`"));
}

#[test]
fn sum_is_still_a_free_name() {
    let program = "fn sum(xs: [Int], from: Int) -> Int {\n  var sum = from\n  for x in xs { sum = sum + x }\n  sum\n}\nprint sum([1, 2], 3)\nprint sum(\n  [1],\n  2,\n)";
    assert_eq!(output(program), "6\n3\n");
    assert_eq!(output("struct P {\n  sum: Int\n}\nlet p = P(sum: 1)\nprint p.sum"), "1\n");
}

#[test]
fn fmt_sums() {
    let source = "let xs=[1]\nassert  sum( x*2  for  x  in xs   if x>0 )==2\nassert sum(1 for i in 0..len( xs )) == 1\n";
    let expected = "let xs = [1]\nassert sum(x * 2 for x in xs if x > 0) == 2\nassert sum(1 for i in 0..len(xs)) == 1\n";
    assert_eq!(formatted(source), expected);
    let long = "one_long_item";
    let source = format!("let units = [1]\nassert sum({0} for {0} in units if {0} > 0) == sum({0} for {0} in units if {0} > 1)\n", long);
    let expected = format!(
        "let units = [1]\nassert sum({0} for {0} in units if {0} > 0) == sum(\n  {0} for {0} in units if {0} > 1\n)\n",
        long
    );
    assert_eq!(formatted(&source), expected);
    let source = "let xs = [1]\nassert sum(x * 1 # one\n  for x in xs # two\n  # three\n  if x > 0 # four\n  # five\n) == 1\n";
    let expected = "let xs = [1]\nassert sum(\n  x * 1        # one\n  for x in xs  # two\n  # three\n  if x > 0  # four\n  # five\n) == 1\n";
    assert_eq!(formatted(source), expected);
    // It is in the comparison of what the program says before and after.
    let shape = |source: &str| {
        let tokens = crate::Lexer::new(source).tokenize().unwrap();
        crate::fmt::shape(&crate::Parser::new(tokens).parse().unwrap())
    };
    assert_ne!(shape("assert sum(x for x in [1]) == 1"), shape("assert sum(x for x in [1] if x > 0) == 1"));
}

#[test]
fn a_sum_can_go_on_in_the_next_line_of_the_repl() {
    assert!(more("assert sum(x\n"));
    assert!(more("assert sum(x for x in [1]\n"));
    assert!(!more("assert sum(x for x in [1]) == 1\n"));
}

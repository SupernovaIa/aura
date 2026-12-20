//! End-to-end tests: Aura source in, printed output (or error) out.

use crate::interpreter::{Interpreter, Value};

/// Run a program and return what it printed.
fn output(source: &str) -> String {
    let mut interpreter = Interpreter::capturing();
    if let Err(e) = crate::run(source, &mut interpreter) {
        panic!("program failed: {}\n--- source ---\n{}", e, source);
    }
    interpreter.output().to_string()
}

/// Run a program and return the value of its last item.
fn value(source: &str) -> Value {
    let mut interpreter = Interpreter::capturing();
    crate::run(source, &mut interpreter).expect("program failed")
}

/// Run a program that must fail and return the error message.
fn error(source: &str) -> String {
    let mut interpreter = Interpreter::capturing();
    match crate::run(source, &mut interpreter) {
        Ok(_) => panic!("program should have failed:\n{}", source),
        Err(e) => e,
    }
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
    assert!(error("var n = 1\nn = \"one\"").contains("Cannot assign a String to 'n'"));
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
    assert!(error("if 1 { print 1 }").contains("must be a Bool, found Int"));
    assert!(error("while \"yes\" { break }").contains("must be a Bool, found String"));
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

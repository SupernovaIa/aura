//! The `aura` command line (D18): commands, `--json` and exit codes.

use std::path::PathBuf;
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn aura(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_aura"))
        .args(args)
        .output()
        .expect("could not run aura")
}

/// Write a program to a fresh file and return its path.
fn program(name: &str, source: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("aura-cli-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, source).unwrap();
    path
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn run_prints_the_programs_output_and_exits_0() {
    let path = program("hello.aura", "print \"hi\"\n");
    let out = aura(&["run", path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(text(&out.stdout), "hi\n");
    assert_eq!(text(&out.stderr), "");
}

#[test]
fn check_never_runs_the_program() {
    let path = program("quiet.aura", "print \"hi\"\n");
    let out = aura(&["check", path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(text(&out.stdout), "");
}

#[test]
fn program_errors_exit_1_on_standard_error() {
    let path = program("bad.aura", "let x = 1 + \"a\"\n");
    let out = aura(&["check", path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let stderr = text(&out.stderr);
    assert!(stderr.starts_with("error[E203]: Cannot add Int and String\n"), "{}", stderr);
    assert!(stderr.contains("bad.aura:1:9"), "{}", stderr);
    assert_eq!(text(&out.stdout), "");
}

#[test]
fn runtime_errors_exit_1_after_the_output_so_far() {
    let path = program("runtime.aura", "print 1\nprint 1 // 0\n");
    let out = aura(&["run", path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(text(&out.stdout), "1\n");
    assert!(text(&out.stderr).starts_with("error[E302]: Division by zero"));
}

#[test]
fn input_comes_from_standard_input() {
    let path = program("input.aura", "for line in input() { print int(line) * 2 }\n");
    let run = |input: &[u8]| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_aura"))
            .args(["run", path.to_str().unwrap()])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        child.wait_with_output().unwrap()
    };
    assert_eq!(text(&run(b"1\r\n20\n3").stdout), "2\n40\n6\n");
    assert_eq!(run(b"").status.code(), Some(0));
    let out = run(b"\xff\n");
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out.stderr).starts_with("error[E309]: Could not read the input"), "{}", text(&out.stderr));
}

#[test]
fn json_goes_to_standard_error_and_keeps_output_apart() {
    let path = program("json.aura", "print 2\nprint 1 // 0\n");
    let out = aura(&["run", "--json", path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(text(&out.stdout), "2\n");
    let stderr = text(&out.stderr);
    assert!(stderr.starts_with("{\"diagnostics\":[{\"code\":\"E302\""), "{}", stderr);
    assert!(stderr.contains("\"stage\":\"runtime\""), "{}", stderr);
}

#[test]
fn json_with_no_errors_is_an_empty_list() {
    let path = program("fine.aura", "let x = 1\n");
    let out = aura(&["check", "--json", path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(text(&out.stderr), "{\"diagnostics\":[]}\n");
}

#[test]
fn run_can_use_the_vm() {
    let path = program("vm.aura", "print 6 * 7\nlet zero = 0\nprint 1 // zero\n");
    let path = path.to_str().unwrap();
    let (native, vm) = (aura(&["run", path]), aura(&["run", "--vm", path]));
    assert_eq!(text(&vm.stdout), "42\n");
    assert_eq!(text(&vm.stdout), text(&native.stdout));
    assert_eq!(text(&vm.stderr), text(&native.stderr));
    assert_eq!(aura(&["check", "--vm", path]).status.code(), Some(2));
}

#[test]
fn a_bare_file_suggests_aura_run() {
    let path = program("bare.aura", "print 1\n");
    let out = aura(&[path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(2));
    assert!(text(&out.stderr).contains("use `aura run"), "{}", text(&out.stderr));
}

#[test]
fn misuse_exits_2() {
    assert_eq!(aura(&["run"]).status.code(), Some(2));
    assert_eq!(aura(&["check", "--verbose", "x.aura"]).status.code(), Some(2));
    assert_eq!(aura(&["run", "does-not-exist.aura"]).status.code(), Some(2));
    assert_eq!(aura(&["frobnicate"]).status.code(), Some(2));
    let help = aura(&["help"]);
    assert_eq!(help.status.code(), Some(0));
    assert!(text(&help.stdout).contains("aura check"));
}

#[test]
fn fmt_rewrites_files_in_place() {
    let a = program("fmt_a.aura", "let x=1\n");
    let b = program("fmt_b.aura", "print  2\n");
    let out = aura(&["fmt", a.to_str().unwrap(), b.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(std::fs::read_to_string(&a).unwrap(), "let x = 1\n");
    assert_eq!(std::fs::read_to_string(&b).unwrap(), "print 2\n");
    assert_eq!(text(&out.stderr), "");
}

#[test]
fn fmt_check_reports_without_touching() {
    let messy = program("fmt_check.aura", "let x=1\n");
    let out = aura(&["fmt", "--check", messy.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out.stderr).contains("is not formatted"));
    assert_eq!(std::fs::read_to_string(&messy).unwrap(), "let x=1\n");

    let clean = program("fmt_clean.aura", "let x = 1\n");
    assert_eq!(aura(&["fmt", "--check", clean.to_str().unwrap()]).status.code(), Some(0));
}

#[test]
fn fmt_leaves_a_broken_file_alone() {
    let broken = program("fmt_broken.aura", "let x=)\n");
    let out = aura(&["fmt", broken.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out.stderr).starts_with("error[E104]"), "{}", text(&out.stderr));
    assert_eq!(std::fs::read_to_string(&broken).unwrap(), "let x=)\n");
}

#[test]
fn fmt_misuse_exits_2() {
    assert_eq!(aura(&["fmt"]).status.code(), Some(2));
    assert_eq!(aura(&["fmt", "--width", "x.aura"]).status.code(), Some(2));
}

#[test]
fn run_and_check_prove_contracts_before_running() {
    let path = program("broken.aura", "print \"hi\"\nlet x = 1\nassert x == 2\n");
    for command in ["run", "check"] {
        let out = aura(&[command, "--json", path.to_str().unwrap()]);
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(text(&out.stdout), "");
        assert!(text(&out.stderr).contains("\"code\":\"E407\""), "{}", text(&out.stderr));
    }
}

#[test]
fn only_programs_with_contracts_need_z3() {
    let without_z3 = |path: &PathBuf| {
        Command::new(env!("CARGO_BIN_EXE_aura"))
            .args(["run", path.to_str().unwrap()])
            .env("PATH", "")
            .output()
            .unwrap()
    };
    let plain = without_z3(&program("plain.aura", "print \"hi\"\n"));
    assert_eq!((plain.status.code(), text(&plain.stdout)), (Some(0), "hi\n".to_string()));
    let contract = without_z3(&program("contract.aura", "print \"hi\"\nassert true\n"));
    assert_eq!((contract.status.code(), text(&contract.stdout)), (Some(2), String::new()));
    assert!(text(&contract.stderr).contains("brew install z3"), "{}", text(&contract.stderr));
}

#[test]
fn check_finds_where_a_program_can_stop() {
    let source = "fn half(x: Int, parts: Int) -> Int {\n  x // parts\n}\nprint half(6, 2)\n";
    let path = program("stops.aura", source);
    let path = path.to_str().unwrap();
    assert_eq!(aura(&["check", path]).status.code(), Some(0));

    let out = aura(&["check", "--stops", "--json", path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(text(&out.stdout), "");
    let stderr = text(&out.stderr);
    assert!(stderr.contains("\"code\":\"E302\""), "{}", stderr);
    assert!(stderr.contains("parts = 0"), "{}", stderr);

    // Running it doesn't look for them.
    assert_eq!(aura(&["run", path]).status.code(), Some(0));
    assert_eq!(aura(&["run", "--stops", path]).status.code(), Some(2));
}

#[test]
fn check_finds_a_loop_that_may_never_end() {
    let source = "var n = 3\nwhile n > 0 { print n }\n";
    let path = program("endless.aura", source);
    let path = path.to_str().unwrap();
    assert_eq!(aura(&["check", path]).status.code(), Some(0));

    let out = aura(&["check", "--stops", "--json", path]);
    assert_eq!(out.status.code(), Some(1));
    let stderr = text(&out.stderr);
    assert!(stderr.contains("\"code\":\"E411\""), "{}", stderr);
    assert!(stderr.contains("`n` may not go down each turn"), "{}", stderr);
}

#[test]
fn check_accepts_a_program_that_never_stops() {
    let source = "fn half(x: Int, parts: Int) -> Int\n  requires parts > 0\n{\n  x // parts\n}\nprint half(6, 2)\n";
    let path = program("never-stops.aura", source);
    let out = aura(&["check", "--stops", path.to_str().unwrap()]);
    assert_eq!(text(&out.stderr), "");
    assert_eq!(out.status.code(), Some(0));
}

#[test]
fn the_repl_points_to_the_line_of_an_earlier_input() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_aura"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let input = b"fn f(x: Int) -> Int\n  ensures result > x\n{ x }\nf(1)\n1 + \"a\"\n";
    child.stdin.take().unwrap().write_all(input).unwrap();
    let errors = text(&child.wait_with_output().unwrap().stderr);
    assert!(errors.contains("<repl>:2:11\n  |\n2 |   ensures result > x\n"), "{errors}");
    // And to the last one, counting from the start of the session.
    assert!(errors.contains("<repl>:5:1\n  |\n5 | 1 + \"a\"\n"), "{errors}");
}

//! Whole-program tests (D18). Each `tests/programs/NAME.aura` runs with
//! `aura run --json` and must match:
//!
//! - `NAME.out`: what it prints (no file means it prints nothing);
//! - `NAME.in`: what it reads (no file means nothing);
//! - `NAME.err.json`: its diagnostics (no file means none, and exit 0).
//!
//! The examples in `examples/` must also run cleanly. To write the expected
//! files from the current behaviour, run `AURA_BLESS=1 cargo test --test
//! programs` and review the diff before committing it.

use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

fn aura_run(dir: &Path, file: &str) -> (String, String, Option<i32>) {
    let input = match fs::File::open(dir.join(file).with_extension("in")) {
        Ok(file) => file.into(),
        Err(_) => Stdio::null(),
    };
    let out = Command::new(env!("CARGO_BIN_EXE_aura"))
        .stdin(input)
        .args(["run", "--json", file])
        .current_dir(dir)
        .output()
        .expect("could not run aura");
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).trim_end().to_string(),
        out.status.code(),
    )
}

fn read_or(path: &Path, default: &str) -> String {
    fs::read_to_string(path).unwrap_or_else(|_| default.to_string())
}

#[test]
fn programs_match_their_expected_output() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs");
    let bless = std::env::var_os("AURA_BLESS").is_some();
    let mut names: Vec<String> = fs::read_dir(&dir)
        .unwrap()
        .filter_map(|entry| {
            let name = entry.unwrap().file_name().into_string().unwrap();
            name.strip_suffix(".aura").map(str::to_string)
        })
        .collect();
    names.sort();
    assert!(!names.is_empty(), "no programs in tests/programs");

    let mut failures = Vec::new();
    for name in &names {
        let (stdout, stderr, code) = aura_run(&dir, &format!("{}.aura", name));
        let out_path = dir.join(format!("{}.out", name));
        let err_path = dir.join(format!("{}.err.json", name));

        if bless {
            let write_or_remove = |path: &Path, content: &str, keep: bool| {
                if keep {
                    fs::write(path, content).unwrap();
                } else if path.exists() {
                    fs::remove_file(path).unwrap();
                }
            };
            write_or_remove(&out_path, &stdout, !stdout.is_empty());
            let has_errors = stderr != "{\"diagnostics\":[]}";
            write_or_remove(&err_path, &format!("{}\n", stderr), has_errors);
            continue;
        }

        let expected_out = read_or(&out_path, "");
        let expected_err = read_or(&err_path, "{\"diagnostics\":[]}")
            .trim_end()
            .to_string();
        let expected_code = if err_path.exists() { 1 } else { 0 };
        if stdout != expected_out {
            failures.push(format!(
                "{}: output differs\n--- expected\n{}--- got\n{}",
                name, expected_out, stdout
            ));
        }
        if stderr != expected_err {
            failures.push(format!(
                "{}: diagnostics differ\n--- expected\n{}\n--- got\n{}",
                name, expected_err, stderr
            ));
        }
        if code != Some(expected_code) {
            failures.push(format!("{}: exit code {:?}, expected {}", name, code, expected_code));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n\n"));
}

#[test]
fn examples_run_cleanly() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    for entry in fs::read_dir(&dir).unwrap() {
        let name = entry.unwrap().file_name().into_string().unwrap();
        if !name.ends_with(".aura") {
            continue;
        }
        let (_, stderr, code) = aura_run(&dir, &name);
        assert_eq!(code, Some(0), "{} failed:\n{}", name, stderr);
    }
}

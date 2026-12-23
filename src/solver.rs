//! The bridge to Z3 (D20): runs the `z3` program once with every question
//! and reads the answers. Aura only needs it when there is something to
//! prove.

use std::io::{ErrorKind, Write};
use std::process::{Command, Stdio};

/// How much work Z3 may put into one question. It counts steps, not time,
/// so the same program gets the same answer on any machine.
const EFFORT: u32 = 10_000_000;
/// A safety net in milliseconds, for the few steps Z3 doesn't count.
const TIMEOUT: u32 = 20_000;

/// Is `goal` true whenever the declarations and facts in `script` hold?
pub struct Question {
    /// SMT-LIB declarations and assertions, without the goal.
    pub script: String,
    pub goal: String,
    /// The terms to evaluate in a counterexample.
    pub values: Vec<String>,
}

pub enum Answer {
    Proven,
    /// It can be false; the value of each term asked for, as Aura writes it.
    Refuted(Vec<String>),
    /// Z3 gave up.
    Unknown,
}

/// Ask every question. An `Err` is about Z3 itself, not about the program.
pub fn ask(questions: &[Question]) -> Result<Vec<Answer>, String> {
    if questions.is_empty() {
        return Ok(Vec::new());
    }
    let mut script = String::new();
    for question in questions {
        // Each one starts from nothing, so answers don't depend on the rest.
        script.push_str(&format!(
            "(reset)\n(echo \"@question\")\n(set-option :rlimit {})\n(set-option :timeout {})\n{}(assert (not {}))\n(check-sat)\n",
            EFFORT, TIMEOUT, question.script, question.goal
        ));
        if !question.values.is_empty() {
            script.push_str(&format!("(get-value ({}))\n", question.values.join(" ")));
        }
    }
    let output = run(script)?;
    let sections: Vec<&str> = output.split("@question").skip(1).collect();
    if sections.len() != questions.len() {
        return Err(format!("Z3 stopped halfway: {}", output.trim()));
    }
    sections
        .iter()
        .zip(questions)
        .map(|(section, question)| answer(section.trim(), question.values.len()))
        .collect()
}

fn run(script: String) -> Result<String, String> {
    let mut child = Command::new("z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| match e.kind() {
            ErrorKind::NotFound => {
                "This program has contracts to prove, and that needs Z3. Install it (`brew install z3`, `apt install z3`) and try again".to_string()
            }
            _ => format!("Could not run z3: {}", e),
        })?;
    // Written from another thread: Z3 answers while it is still reading, and
    // both pipes could fill up.
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let writer = std::thread::spawn(move || stdin.write_all(script.as_bytes()));
    let output = child
        .wait_with_output()
        .map_err(|e| format!("Could not read from z3: {}", e))?;
    // A failed write shows up as missing answers.
    let _ = writer.join();
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

fn answer(section: &str, values: usize) -> Result<Answer, String> {
    let (first, rest) = section.split_once('\n').unwrap_or((section, ""));
    match first.trim() {
        "unsat" => Ok(Answer::Proven),
        "unknown" | "timeout" => Ok(Answer::Unknown),
        "sat" => {
            let model = parse(rest);
            let pairs = match model.first() {
                Some(Sexp::List(pairs)) if pairs.len() == values => pairs,
                None if values == 0 => return Ok(Answer::Refuted(Vec::new())),
                _ => return Err(format!("Z3 gave an unexpected model: {}", rest.trim())),
            };
            Ok(Answer::Refuted(
                pairs
                    .iter()
                    .map(|pair| match pair {
                        Sexp::List(pair) if pair.len() == 2 => literal(&pair[1]),
                        _ => "?".to_string(),
                    })
                    .collect(),
            ))
        }
        // An error before the answer means the question itself was wrong.
        _ => Err(format!("Z3 didn't understand a question (this is a bug in Aura): {}", first)),
    }
}

enum Sexp {
    Atom(String),
    Str(String),
    List(Vec<Sexp>),
}

fn parse(text: &str) -> Vec<Sexp> {
    let mut stack: Vec<Vec<Sexp>> = vec![Vec::new()];
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        let top = stack.len() - 1;
        match c {
            '(' => stack.push(Vec::new()),
            ')' if top > 0 => {
                let list = stack.pop().unwrap_or_default();
                stack[top - 1].push(Sexp::List(list));
            }
            '"' => {
                let mut content = String::new();
                while let Some(c) = chars.next() {
                    if c == '"' && chars.next_if_eq(&'"').is_none() {
                        break;
                    }
                    content.push(c);
                }
                stack[top].push(Sexp::Str(content));
            }
            c if c.is_whitespace() || c == ')' => {}
            c => {
                // `|quoted names|` hold no spaces: Aura never makes one.
                let mut atom = String::from(c);
                while let Some(c) =
                    chars.next_if(|c| !c.is_whitespace() && !matches!(c, '(' | ')' | '"'))
                {
                    atom.push(c);
                }
                stack[top].push(Sexp::Atom(atom));
            }
        }
    }
    stack.swap_remove(0)
}

/// A value from a model, as Aura writes it.
fn literal(value: &Sexp) -> String {
    match value {
        Sexp::Atom(text) => text.clone(),
        Sexp::Str(text) => crate::contract::quoted(&unescape(text)),
        Sexp::List(parts) => {
            let atoms: Vec<&str> = parts
                .iter()
                .map(|part| match part {
                    Sexp::Atom(text) => text.as_str(),
                    _ => "",
                })
                .collect();
            match atoms.as_slice() {
                ["-", n] => format!("-{}", n),
                ["_", "+zero", ..] => "0.0".to_string(),
                ["_", "-zero", ..] => "-0.0".to_string(),
                ["_", "+oo", ..] => "inf".to_string(),
                ["_", "-oo", ..] => "-inf".to_string(),
                ["_", "NaN", ..] => "NaN".to_string(),
                ["fp", sign, exponent, fraction] => float(&[sign, exponent, fraction])
                    .map_or("?".to_string(), |x| match x.abs() {
                        // Models like extremes: `2e-323`, not 323 zeros.
                        1e-5..1e16 => crate::interpreter::Value::Float(x).to_string(),
                        _ => format!("{:e}", x),
                    }),
                _ => "?".to_string(),
            }
        }
    }
}

/// A Float from its sign, exponent and fraction, in `#b` or `#x` digits.
fn float(parts: &[&str]) -> Option<f64> {
    let mut bits = 0u64;
    for part in parts {
        let (digits, radix, width) = match part.strip_prefix("#b") {
            Some(digits) => (digits, 2, 1),
            None => (part.strip_prefix("#x")?, 16, 4),
        };
        let value = u64::from_str_radix(digits, radix).ok()?;
        bits = (bits << (digits.len() * width)) | value;
    }
    Some(f64::from_bits(bits))
}

/// Z3 writes special characters as `\u{e9}`.
fn unescape(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find("\\u{") {
        out.push_str(&rest[..i]);
        let after = &rest[i + 3..];
        let Some(end) = after.find('}') else { break };
        let c = u32::from_str_radix(&after[..end], 16).ok().and_then(char::from_u32);
        out.push(c.unwrap_or('?'));
        rest = &after[end + 1..];
    }
    out.push_str(rest);
    out
}

//! The bridge to Z3 (D20): runs the `z3` program once with every question
//! and reads the answers. Aura only needs it when there is something to
//! prove.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{ErrorKind, Read, Write};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, mpsc};
use std::time::Duration;

/// How much work Z3 may put into one question. It counts steps, not time,
/// so the same program gets the same answer on any machine.
pub const EFFORT: u32 = 10_000_000;
/// A safety net in milliseconds, for the few steps Z3 doesn't count.
const TIMEOUT: u32 = 20_000;
/// How long Z3 may say nothing. There are loops of its own where it doesn't look at the time,
/// such as one while it builds a counterexample, and it would never end.
const PATIENCE: Duration = Duration::from_millis(TIMEOUT as u64 + 5_000);
/// Other ways to look for the same answer (D34): how it chooses the next case to try, how
/// soon it uses a `forall`, and what it does when there is nothing to choose by. When the
/// usual one gets lost, another one often gets there with much less work.
const WAYS: [&str; 4] = ["smt.case_split=0", "smt.qi.eager_threshold=20", "smt.random_seed=2", "smt.random_seed=3"];

/// Is `goal` true whenever the declarations and facts in `script` hold?
#[derive(Clone)]
pub struct Question {
    /// SMT-LIB declarations and assertions, without the goal.
    pub script: String,
    pub goal: String,
    /// How much work it is worth.
    pub effort: u32,
    /// Whether to look for a case that meets every `forall` (Z3's `mbqi`) from the start. With
    /// facts that it can't meet, such as the ones of sums (D38), it mostly takes a long time,
    /// so only the other ways do it, with less work.
    pub models: bool,
    /// The terms to evaluate in a counterexample, and whether each one is a
    /// string.
    pub values: Vec<(String, bool)>,
}

pub enum Answer {
    Proven,
    /// It can be false; the value of each term asked for, as Aura writes it.
    Refuted(Vec<String>),
    /// Z3 gave up.
    Unknown,
    /// It can be false for Z3, but only with results that no function gives. Decided
    /// by the verifier, never by Z3.
    Impossible,
}

/// Ask every question. An `Err` is about Z3 itself, not about the program.
pub fn ask(questions: &[Question]) -> Result<Vec<Answer>, String> {
    let simple: Vec<(Question, Vec<String>)> = questions.iter().map(without_texts).collect();
    let first: Vec<&Question> = simple.iter().map(|(question, _)| question).collect();
    let mut answers = ask_together(&first)?;
    let mut again = Vec::new();
    for (i, (question, texts)) in simple.iter().enumerate() {
        // Without knowing what joining does, only a proof means something.
        let joins = question.script.contains("(join ") || question.goal.contains("(join ");
        let fine = match &mut answers[i] {
            Answer::Proven => true,
            _ if joins => false,
            Answer::Refuted(values) => {
                name_texts(values, texts, questions[i].values.iter().map(|(_, string)| *string).collect())
            }
            Answer::Unknown | Answer::Impossible => true,
        };
        if !fine {
            again.push(i);
        }
    }
    let second: Vec<Question> = again.iter().map(|&i| with_strings(&questions[i])).collect();
    let second: Vec<&Question> = second.iter().collect();
    for (i, answer) in again.into_iter().zip(ask_together(&second)?) {
        answers[i] = answer;
    }
    Ok(answers)
}

/// The question as it is, with Z3's strings.
fn with_strings(question: &Question) -> Question {
    Question {
        script: format!("(define-fun text_ ((t String)) Bool true)\n{}", question.script),
        goal: question.goal.clone(),
        effort: question.effort,
        models: question.models,
        values: question.values.clone(),
    }
}

/// The same question with a type `Text` in the place of Z3's strings, and the
/// strings it mentions.
///
/// Z3's theory of strings goes round in circles with lists and maps of them,
/// and all that most clauses do with a string is to ask if it is another one.
/// For that, a type of which nothing is known gives the same answers. When it
/// asks which one goes first, a string is a number that says so (D30).
fn without_texts(question: &Question) -> (Question, Vec<String>) {
    let mut texts = Vec::new();
    let goal = replace_texts(&question.goal, &mut texts);
    let script = replace_texts(&question.script, &mut texts);
    let mut values: Vec<(String, bool)> =
        question.values.iter().map(|(v, string)| (replace_texts(v, &mut texts), *string)).collect();
    let ordered = [&script, &goal].iter().any(|text| text.contains("(before ") || text.contains("(upto "));
    let mut before = String::new();
    if script.contains("Text") || !texts.is_empty() {
        let names: Vec<String> = (0..texts.len()).map(|i| format!("text_{}", i)).collect();
        before.push_str(if ordered { ORDER } else { "(declare-sort Text 0)\n(define-fun text_ ((t Text)) Bool true)\n" });
        before.push_str("(declare-fun join (Text Text) Text)\n");
        for name in &names {
            before.push_str(&format!("(declare-const {} Text)\n", name));
        }
        if ordered {
            let mut known: Vec<(String, &str)> = vec![(String::new(), "0")];
            known.extend(texts.iter().map(|text| content(text)).zip(names.iter().map(String::as_str)));
            known.sort();
            for pair in known.windows(2) {
                let same = pair[0].0 == pair[1].0;
                before.push_str(&format!("(assert ({} {} {}))\n", if same { "=" } else { "<" }, pair[0].1, pair[1].1));
            }
        } else if names.len() > 1 {
            before.push_str(&format!("(assert (distinct {}))\n", names.join(" ")));
        }
        // Their values too: the model gives every string a made-up name.
        if !values.is_empty() {
            values.extend(names.into_iter().map(|name| (name, true)));
        }
    }
    (Question { script: before + &script, goal, values, effort: question.effort, models: question.models }, texts)
}

/// A string as its place in the order. The empty one is the first, 0.
const ORDER: &str = "\
(define-sort Text () Int)
(define-fun text_ ((t Text)) Bool (<= 0 t))
(define-fun before ((a Text) (b Text)) Bool (< a b))
(define-fun upto ((a Text) (b Text)) Bool (<= a b))
";

/// What a string of a formula says.
fn content(text: &str) -> String {
    unescape(&text[1..text.len() - 1].replace("\"\"", "\""))
}

/// Replace every string and every mention of their type in a formula.
fn replace_texts(formula: &str, texts: &mut Vec<String>) -> String {
    let mut out = String::with_capacity(formula.len());
    let mut rest = formula;
    while let Some(c) = rest.chars().next() {
        let end = if c == '"' {
            // A `""` inside is a quote.
            let mut end = 1;
            loop {
                end += rest[end..].find('"').map_or(rest.len() - end, |i| i + 1);
                if !rest[end..].starts_with('"') {
                    break end;
                }
                end += 1;
            }
        } else {
            let symbol = |c: char| !c.is_whitespace() && !matches!(c, '(' | ')' | '"');
            rest.find(|c| !symbol(c)).unwrap_or(rest.len()).max(1)
        };
        let word = &rest[..end];
        match word {
            "String" => out.push_str("Text"),
            "str.++" => out.push_str("join"),
            "str.<" => out.push_str("before"),
            "str.<=" => out.push_str("upto"),
            _ if c == '"' => {
                let i = texts.iter().position(|text| text == word).unwrap_or_else(|| {
                    texts.push(word.to_string());
                    texts.len() - 1
                });
                out.push_str(&format!("text_{}", i));
            }
            _ => out.push_str(word),
        }
        rest = &rest[end..];
    }
    out
}

/// Turn the names that the model makes up (`Text!val!3`) into strings: the
/// ones the question mentions, or "a", "b" and so on. `strings` says which values
/// are strings. After them come the names of `texts`. If the order matters each
/// name is a number, and it fails if there are no strings in that order.
fn name_texts(values: &mut Vec<String>, texts: &[String], strings: Vec<bool>) -> bool {
    if strings.is_empty() {
        return true;
    }
    let made_up = values.split_off(strings.len());
    let found = values.iter_mut().zip(strings).filter(|(_, string)| *string).map(|(value, _)| value);
    let found: Vec<&mut String> = found.collect();
    if found.is_empty() {
        return true;
    }
    if found.iter().all(|value| value.parse::<i128>().is_ok()) {
        let known = made_up.iter().cloned().zip(texts.iter().map(|text| content(text)));
        let Some(names) = in_order(&found, known.collect()) else { return false };
        for value in found {
            if let Some(text) = value.parse().ok().and_then(|place: i128| names.get(&place)) {
                *value = crate::contract::quoted(text);
            }
        }
        return true;
    }
    let mut names: Vec<(String, String)> = made_up
        .into_iter()
        .zip(texts)
        .map(|(name, text)| (name, crate::contract::quoted(&content(text))))
        .collect();
    let mut unused = (0..).map(|n: u32| {
        let letter = char::from(b'a' + (n % 26) as u8);
        match n / 26 {
            0 => format!("\"{}\"", letter),
            round => format!("\"{}{}\"", letter, round),
        }
    });
    for value in found {
        let known = names.iter().find(|(name, _)| name == value).map(|(_, text)| text.clone());
        *value = known.unwrap_or_else(|| {
            let text = unused
                .find(|text| names.iter().all(|(_, other)| other != text))
                .expect("there is always another");
            names.push((value.clone(), text.clone()));
            text
        });
    }
    true
}

/// A string for each place in the order. `known` has the ones that the question
/// mentions, with their places.
fn in_order(places: &[&mut String], known: Vec<(String, String)>) -> Option<BTreeMap<i128, String>> {
    let mut names = BTreeMap::from([(0, String::new())]);
    for (place, text) in known {
        names.insert(place.parse().ok()?, text);
    }
    let mut unknown: BTreeSet<i128> = places.iter().filter_map(|place| place.parse().ok()).collect();
    unknown.retain(|place| !names.contains_key(place));
    while let Some(&first) = unknown.first() {
        let (_, low) = names.range(..first).next_back()?;
        let high = names.range(first..).next().map(|(place, text)| (*place, text.clone()));
        let between: Vec<i128> = match &high {
            Some((end, _)) => unknown.range(..end).copied().collect(),
            None => unknown.iter().copied().collect(),
        };
        // What goes between two strings starts like the first one.
        let new = [('a', 26), ('A', 26), ('0', 10), (' ', 8)].into_iter().find_map(|(first, size)| {
            let letter = |n: usize| char::from(first as u8 + (n % size) as u8);
            let name = |n: usize| match between.len() <= size {
                true => format!("{}{}", low, letter(n)),
                false => format!("{}{}{}", low, letter(n / size), letter(n)),
            };
            let new: Vec<String> = (0..between.len()).map(name).collect();
            let fits = high.as_ref().is_none_or(|(_, high)| new.last() < Some(high));
            (fits && between.len() <= size * size).then_some(new)
        })?;
        unknown.retain(|place| !between.contains(place));
        names.extend(between.into_iter().zip(new));
    }
    Some(names)
}

/// How many `z3` can run at once.
fn most() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get()).min(8)
}

/// Ask every question, and those about a contract that get no answer in other ways too.
fn ask_together(questions: &[&Question]) -> Result<Vec<Answer>, String> {
    let answers = ask_once(questions)?;
    // Where it got stuck once, it does in every way.
    let lost: Vec<usize> = (0..questions.len())
        .filter(|&i| matches!(answers[i], Some(Answer::Unknown)) && questions[i].effort == EFFORT)
        .collect();
    let mut answers: Vec<Answer> = answers.into_iter().map(|answer| answer.unwrap_or(Answer::Unknown)).collect();
    let again: Vec<&Question> = lost.iter().map(|&i| questions[i]).collect();
    for (i, answer) in lost.into_iter().zip(ask_in_other_ways(&again)?) {
        answers[i] = answer;
    }
    Ok(answers)
}

/// The answer of the first of `WAYS` that has one. They run at the same time, but the order
/// decides, so the answer is always the same.
fn ask_in_other_ways(questions: &[&Question]) -> Result<Vec<Answer>, String> {
    let found: Vec<Mutex<Option<(usize, Answer)>>> = questions.iter().map(|_| Mutex::new(None)).collect();
    let next = AtomicUsize::new(0);
    let work = || -> Result<(), String> {
        loop {
            let task = next.fetch_add(1, Ordering::Relaxed);
            if task >= questions.len() * WAYS.len() {
                return Ok(());
            }
            let (way, i) = (task / questions.len(), task % questions.len());
            let better = |found: &Option<(usize, Answer)>| found.as_ref().is_some_and(|(other, _)| *other < way);
            if better(&found[i].lock().expect("nobody panics with it")) {
                continue;
            }
            let answer = ask_z3(&questions[i..=i], Some(WAYS[way]))?.pop().flatten();
            let mut found = found[i].lock().expect("nobody panics with it");
            if let Some(answer @ (Answer::Proven | Answer::Refuted(_))) = answer
                && !better(&found)
            {
                *found = Some((way, answer));
            }
        }
    };
    let count = most().min(questions.len() * WAYS.len());
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..count).map(|_| scope.spawn(work)).collect();
        workers
            .into_iter()
            .try_for_each(|worker| worker.join().unwrap_or_else(|_| Err("Could not talk to z3".to_string())))
    })?;
    let answers = found.into_iter().map(|found| found.into_inner().expect("nobody panics with it"));
    Ok(answers.map(|found| found.map_or(Answer::Unknown, |(_, answer)| answer)).collect())
}

/// Several `z3` at once when there is much to ask. Each question starts from
/// nothing, so how they are shared out changes no answer.
fn ask_once(questions: &[&Question]) -> Result<Vec<Option<Answer>>, String> {
    let most = most();
    let count = (questions.len() / 4).clamp(1, most);
    if count == 1 {
        return ask_z3(questions, None);
    }
    // In turns: the hard ones are often next to each other.
    let shares: Vec<Vec<&Question>> = (0..count)
        .map(|first| questions.iter().skip(first).step_by(count).copied().collect())
        .collect();
    let answers: Result<Vec<_>, String> = std::thread::scope(|scope| {
        let workers: Vec<_> = shares.iter().map(|share| scope.spawn(|| ask_z3(share, None))).collect();
        workers
            .into_iter()
            .map(|worker| worker.join().unwrap_or_else(|_| Err("Could not talk to z3".to_string())))
            .collect()
    });
    let mut answers: Vec<_> = answers?.into_iter().map(Vec::into_iter).collect();
    Ok((0..questions.len()).filter_map(|i| answers[i % count].next()).collect())
}

/// Ask one `z3`, maybe in one of `WAYS`, with less work for each question. There is no answer
/// for those where it got stuck.
fn ask_z3(questions: &[&Question], way: Option<&str>) -> Result<Vec<Option<Answer>>, String> {
    if questions.is_empty() {
        return Ok(Vec::new());
    }
    let mut script = String::new();
    for question in questions {
        // Each one starts from nothing, so answers don't depend on the rest. `reset` keeps the
        // options, so they are always given.
        script.push_str(&format!(
            "(reset)\n(echo \"@question\")\n(set-option :rlimit {})\n(set-option :timeout {})\n(set-option :smt.auto_config {models})\n(set-option :smt.mbqi {models})\n{}(assert (not {}))\n(check-sat)\n",
            if way.is_some() { question.effort / 5 } else { question.effort },
            TIMEOUT, question.script, question.goal, models = question.models || way.is_some()
        ));
        if !question.values.is_empty() {
            let terms: Vec<&str> = question.values.iter().map(|(term, _)| term.as_str()).collect();
            script.push_str(&format!("(get-value ({}))\n", terms.join(" ")));
        }
    }
    let (output, stuck) = run(Command::new("z3").arg("-in").args(way), script, PATIENCE)?;
    let mut answers = answers(&output, stuck, questions)?;
    // The questions after the one where it got stuck don't have to pay for it.
    let left = &questions[answers.len()..];
    answers.append(&mut ask_z3(left, way)?);
    Ok(answers)
}

/// The answers in what Z3 says, up to the question where it got stuck, if it did.
fn answers(output: &str, stuck: bool, questions: &[&Question]) -> Result<Vec<Option<Answer>>, String> {
    let sections: Vec<&str> = output.split("@question").skip(1).collect();
    if sections.is_empty() || !stuck && sections.len() != questions.len() {
        return Err(format!("Z3 stopped halfway: {}", output.trim()));
    }
    let answered = sections.len() - usize::from(stuck);
    let read = |(i, section): (usize, &&str)| match i < answered {
        true => answer(section.trim(), questions[i].values.len()).map(Some),
        false => Ok(None),
    };
    sections.iter().enumerate().map(read).collect()
}

/// What Z3 says, and whether it had to be stopped because it got stuck.
fn run(command: &mut Command, script: String, patience: Duration) -> Result<(String, bool), String> {
    let mut child = command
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
    let mut stdout = child.stdout.take().expect("stdout is piped");
    let (says, heard) = mpsc::channel();
    let reader = std::thread::spawn(move || {
        let mut piece = [0; 8192];
        loop {
            let read = stdout.read(&mut piece).map(|size| piece[..size].to_vec());
            let last = !matches!(&read, Ok(piece) if !piece.is_empty());
            if says.send(read).is_err() || last {
                return;
            }
        }
    });
    let mut output = Vec::new();
    let stuck = loop {
        match heard.recv_timeout(patience) {
            Ok(Ok(piece)) if piece.is_empty() => break false,
            Ok(Ok(piece)) => output.extend(piece),
            Ok(Err(e)) => return Err(format!("Could not read from z3: {}", e)),
            Err(_) => break true,
        }
    };
    if stuck {
        // It may have ended just now.
        let _ = child.kill();
    }
    child.wait().map_err(|e| format!("Could not read from z3: {}", e))?;
    // A failed write shows up as missing answers.
    let _ = (writer.join(), reader.join());
    Ok((String::from_utf8_lossy(&output).into_owned(), stuck))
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
pub fn unescape(text: &str) -> String {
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

#[cfg(test)]
mod tests {
    use super::*;

    fn question(script: &str, goal: &str) -> Question {
        Question {
            script: script.to_string(),
            goal: goal.to_string(),
            effort: EFFORT,
            models: true,
            values: vec![("x".to_string(), false)],
        }
    }

    #[test]
    fn every_way_works_and_the_order_of_the_answers_is_kept() {
        let x = "(declare-const x Int)\n";
        let cubes = "(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (and (> x 1) (> y 1) (> z 1)))\n";
        let questions = [
            question(x, "(= x 7)"),
            question(cubes, "(not (= (+ (* x x x) (* y y y)) (* z z z)))"),
            question(x, "(= x x)"),
            question(&format!("{}(assert (= x 3))\n", x), "(= x 4)"),
        ];
        let questions: Vec<&Question> = questions.iter().collect();
        for way in WAYS {
            let answers = ask_z3(&questions[2..], Some(way)).unwrap();
            assert!(matches!(&answers[..], [Some(Answer::Proven), Some(Answer::Refuted(x))] if x == &["3"]), "{}", way);
        }
        let first = |answers: &[Answer]| match &answers[0] {
            Answer::Refuted(values) => values.clone(),
            _ => panic!("it can be false"),
        };
        let expected = first(&[ask_z3(&questions[..1], Some(WAYS[0])).unwrap().remove(0).unwrap()]);
        for _ in 0..3 {
            let answers = ask_in_other_ways(&questions).unwrap();
            assert!(
                matches!(&answers[..], [Answer::Refuted(_), Answer::Unknown, Answer::Proven, Answer::Refuted(x)] if x == &["3"])
            );
            assert_eq!(first(&answers), expected);
        }
        assert!(ask_in_other_ways(&[]).unwrap().is_empty());
    }

    #[test]
    #[cfg(unix)]
    fn a_z3_that_gets_stuck_is_stopped() {
        let says = |script: &str| run(Command::new("sh").args(["-c", script]), String::new(), Duration::from_millis(500)).unwrap();
        assert_eq!(says("echo one; echo two"), ("one\ntwo\n".to_string(), false));
        let (output, stuck) = says("echo @question; echo unsat; echo @question; echo sat; exec sleep 60");
        assert!(stuck);
        let question = question("", "true");
        let questions = [&question; 3];
        assert!(matches!(&answers(&output, true, &questions).unwrap()[..], [Some(Answer::Proven), None]));
        assert!(answers(&output, false, &questions).is_err_and(|error| error.starts_with("Z3 stopped halfway")));
        assert!(answers("", true, &questions).is_err());
    }
}

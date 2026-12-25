//! What the solver is told about particular texts (D36).
//!
//! `int`, `split` and the like are functions without a definition for it, so a
//! case where a clause fails may give them results that they never give: `int("")`
//! is 1000000000. Before showing one, Aura looks for another where every text is
//! one of a few and the results are the ones of the real functions.

use super::*;

/// The functions that a case is checked with, as the solver and the program call them.
const CHECKED: [(&str, &str); 6] = [
    ("is_int_", "is_int"),
    ("int_of_", "int"),
    ("is_float_", "is_float"),
    ("float_of_", "float"),
    ("split_", "split"),
    ("|str Int|", "str"),
];

/// How many different texts a question can have.
const MOST: usize = 200;

/// Texts to try, besides the ones made from the case that was found.
const USUAL: [&str; 9] = ["", "a", "0", "7", "-1", "10", "1.5", "1000000", "a b"];

/// A call that a question mentions.
#[derive(Clone, PartialEq)]
pub struct Call {
    function: &'static str,
    args: Vec<String>,
}

impl Call {
    fn smt(&self) -> String {
        format!("({} {})", self.function, self.args.join(" "))
    }

    fn result(&self) -> Type {
        match self.function {
            "is_int_" | "is_float_" => Type::Bool,
            "int_of_" => Type::Int,
            "float_of_" => Type::Float,
            "split_" => Type::list(Type::String),
            _ => Type::String,
        }
    }

    /// What to ask for to know what it gets and what it gives.
    pub fn parts(&self) -> Vec<(String, Type)> {
        let ty = if self.function == "|str Int|" { Type::Int } else { Type::String };
        let mut found: Vec<(String, Type)> = self.args.iter().map(|arg| (arg.clone(), ty)).collect();
        found.extend(parts(&self.smt(), self.result(), SHOWN));
        found
    }
}

/// Every call to `function` in a formula, once each, by what it gets. Not the ones about
/// something bound inside the formula, such as the position of a `forall`: it returns
/// whether there are none of those.
pub fn calls_to<'a>(formula: &'a str, function: &str, found: &mut Vec<Vec<&'a str>>) -> bool {
    let start = format!("({} ", function);
    let (mut seen, mut quotes, mut all) = (0, 0, true);
    for (at, _) in formula.match_indices(&start) {
        // What is between quotes is a text of the program, not a call.
        quotes += formula[seen..at].matches('"').count();
        seen = at;
        if quotes % 2 == 1 {
            continue;
        }
        let mut rest = &formula[at + start.len()..];
        let mut args = Vec::new();
        while !rest.starts_with(')') {
            let (arg, after) = rest.split_at(term_end(rest));
            args.push(arg);
            rest = after.trim_start();
        }
        if args.iter().any(|arg| has_bound(arg)) {
            all = false;
        } else if !found.contains(&args) {
            found.push(args);
        }
    }
    all
}

/// Where the first term of a formula ends.
pub fn term_end(formula: &str) -> usize {
    let (mut depth, mut quoted) = (0, false);
    for (i, c) in formula.char_indices() {
        match c {
            '"' => quoted = !quoted,
            _ if quoted => {}
            '(' => depth += 1,
            ')' | ' ' | '\n' if depth == 0 => return i,
            ')' if depth == 1 => return i + 1,
            ')' => depth -= 1,
            _ => {}
        }
    }
    formula.len()
}

pub fn has_bound(term: &str) -> bool {
    let mut words = term.split('"').step_by(2).flat_map(|part| part.split([' ', '(', ')']));
    words.any(|word| {
        let number = |rest: &str| rest.starts_with(|c: char| c.is_ascii_digit());
        word.strip_prefix("i_").or(word.strip_prefix('q')).is_some_and(number)
    })
}

/// The calls whose results a case has to get right, and whether there are no others.
pub fn calls(script: &str, goal: &str) -> (Vec<Call>, bool) {
    let (mut found, mut all) = (Vec::new(), true);
    for (function, _) in CHECKED {
        let mut args = Vec::new();
        all &= calls_to(script, function, &mut args);
        all &= calls_to(goal, function, &mut args);
        found.extend(args.into_iter().map(|args| Call {
            function,
            args: args.into_iter().map(str::to_string).collect(),
        }));
    }
    (found, all)
}

/// The names of the functions called, as the program writes them.
pub fn names(calls: &[Call]) -> String {
    let mut names: Vec<String> = CHECKED
        .iter()
        .filter(|(function, _)| calls.iter().any(|call| call.function == *function))
        .map(|(_, name)| format!("`{}`", name))
        .collect();
    let last = names.pop().unwrap_or_default();
    match names.is_empty() {
        true => last,
        false => format!("{} and {}", names.join(", "), last),
    }
}

/// Whether the solver knows nothing of a function besides its facts, and no case is
/// checked with the real one. `line` declares it. `join_` is always there with `split_`, and
/// true of a case where that one is.
pub fn is_unchecked(line: &str) -> bool {
    !line.starts_with("(declare-fun join_ ") && !CHECKED.iter().any(|(function, _)| line.starts_with(&format!("(declare-fun {} ", function)))
}

/// What the characters of a text say of the number in it, and the other way round, for
/// each text of which the question asks about both.
pub fn number_facts(script: &str, goal: &str) -> String {
    let mut facts = String::new();
    let mentions = |what: &str| script.contains(what) || goal.contains(what);
    if !mentions("(is_int_ ") {
        return facts;
    }
    let mut texts = Vec::new();
    for formula in [script, goal] {
        calls_to(formula, "is_int_", &mut texts);
    }
    let mut splits = Vec::new();
    for formula in [script, goal] {
        calls_to(formula, "split_", &mut splits);
    }
    let characters = splits.iter().any(|args| args[1] == "\"\"");
    let ordered = mentions("(str.< ") || mentions("(str.<= ");
    for text in texts.iter().map(|args| args[0]) {
        if characters {
            for fact in digits(text, ordered) {
                facts.push_str(&format!("(assert {})\n", fact));
            }
        }
        if mentions(" \"\")") {
            facts.push_str(&format!("(assert (=> (is_int_ {text}) (not (= {text} \"\"))))\n"));
        }
        if mentions("(is_float_ ") {
            facts.push_str(&format!("(assert (=> (is_int_ {text}) (is_float_ {text})))\n"));
        }
    }
    facts
}

/// What is always true of the number in a text and of its characters.
pub fn digits(text: &str, ordered: bool) -> Vec<String> {
    let characters = format!("(split_ {} \"\")", text);
    let (size, first) = (size(&characters), item(&characters, "0"));
    let (works, number) = (format!("(is_int_ {})", text), format!("(int_of_ {})", text));
    let mut found = vec![
        format!("(=> {works} (<= 1 {size}))"),
        format!("(=> (and {works} (< {number} 0)) (and (= {first} \"-\") (<= 2 {size})))"),
        format!("(=> (and {works} (= {first} \"-\")) (<= {number} 0))"),
    ];
    // Every number with 18 digits fits in an Int.
    for count in 1..=18u32 {
        let (low, high) = (10i64.pow(count - 1), 10i64.pow(count));
        found.push(format!("(=> (and {works} (<= {size} {count})) (< (- {low}) {number} {high}))"));
    }
    if ordered {
        let q = bound(&[text]);
        let one = item(&characters, &q);
        let digit = format!("(and (str.<= \"0\" {one}) (str.<= {one} \"9\"))");
        let all = |from: &str| {
            format!("(forall (({q} Int)) (! (=> {} {digit}) :pattern ({one})))", within(from, &q, &size))
        };
        found.push(format!("(=> (and (<= 1 {size} 18) {}) (and {works} (<= 0 {number})))", all("0")));
        found.push(format!("(=> {works} {})", all("1")));
        found.push(format!("(=> (and {works} (not (= {first} \"-\"))) {})", all("0")));
    }
    found
}

/// The texts to look for a case with, and what the real functions give for them, as
/// facts. `values` are the ones of the `parts` of each call in the case that was found. Nothing if
/// there are too many.
pub fn real(calls: &[Call], values: &[String]) -> Option<String> {
    let mut values = values.iter().cloned();
    let found: Vec<(&Call, Vec<String>, Vec<String>)> = calls
        .iter()
        .map(|call| {
            let args = values.by_ref().take(call.args.len()).collect();
            let result = values.by_ref().take(parts("", call.result(), SHOWN).len()).collect();
            (call, args, result)
        })
        .collect();
    let of = |function: &'static str| found.iter().filter(move |(call, ..)| call.function == function);

    // A text that the case takes for a number becomes that number, in as many ways as
    // there are texts for it.
    let mut texts: Vec<String> = Vec::new();
    let mut better: Vec<(String, String)> = Vec::new();
    let is = |function: &'static str, text: &String| {
        of(function).any(|(_, args, result)| args[0] == *text && result[0] == "true")
    };
    let mut improve = |text: &String, number: String| {
        let mut number = number;
        while better.iter().any(|(_, other)| *other == number) {
            let digits = number.trim_start_matches('-').len();
            number.insert(number.len() - digits, '0');
        }
        if better.iter().all(|(other, _)| other != text) {
            better.push((text.clone(), number));
        }
    };
    for (_, args, result) in of("int_of_").filter(|(_, args, _)| is("is_int_", &args[0])) {
        improve(&args[0], result[0].clone());
    }
    for (_, args, result) in of("float_of_").filter(|(_, args, _)| is("is_float_", &args[0])) {
        let number = result[0].parse().ok().filter(|x: &f64| x.is_finite());
        improve(&args[0], Value::Float(number.unwrap_or(1.5)).to_string());
    }
    // The program may only ask if it is one.
    for (function, number) in [("is_int_", "1"), ("is_float_", "1.5")] {
        for (_, args, _) in of(function).filter(|(_, args, _)| is(function, &args[0])) {
            improve(&args[0], number.to_string());
        }
    }
    let mut separators: Vec<String> = Vec::new();
    // The parts of a text can have parts too.
    for _ in 0..2 {
        for (_, args, result) in of("split_") {
            let separator = unquoted(&args[1]);
            // Any size will do if nothing asks for one: its first parts are enough.
            let size = result[0].parse().unwrap_or(0).min(SHOWN);
            let named = |part: &String| better.iter().find(|(other, _)| other == part).map(|(_, text)| text.clone());
            let parts: Vec<String> =
                result[1..=size].iter().map(|part| named(part).unwrap_or_else(|| unquoted(part))).collect();
            let joined = parts.join(&separator);
            add(&mut texts, joined.clone());
            if better.iter().all(|(other, _)| *other != args[0]) {
                better.push((args[0].clone(), joined));
            }
            add(&mut separators, separator);
        }
    }
    let mut numbers = Vec::new();
    for (_, args, result) in of("|str Int|") {
        add(&mut texts, args[0].clone());
        add(&mut texts, unquoted(&result[0]));
        add(&mut numbers, args[0].clone());
    }
    better.into_iter().for_each(|(_, text)| add(&mut texts, text));
    for (_, args, _) in found.iter().filter(|(call, ..)| call.function != "|str Int|") {
        add(&mut texts, unquoted(&args[0]));
    }
    add_parts(&mut texts, &separators);
    if texts.len() > MOST {
        return None;
    }
    let mut more = texts.clone();
    USUAL.iter().for_each(|text| add(&mut more, text.to_string()));
    for separator in separators.iter().filter(|separator| !separator.is_empty()) {
        add(&mut more, format!("a{}b", separator));
        add(&mut more, format!("1{}2", separator));
    }
    add_parts(&mut more, &separators);
    if more.len() <= MOST {
        texts = more;
    }
    Some(facts(calls, &texts, &separators))
}

fn add(texts: &mut Vec<String>, text: String) {
    if !texts.contains(&text) {
        texts.push(text);
    }
}

/// The parts of each text, and theirs, so a function can get any of them.
fn add_parts(texts: &mut Vec<String>, separators: &[String]) {
    let mut done = 0;
    while done < texts.len() && texts.len() <= MOST {
        for separator in separators {
            let parts: Vec<String> = builtin::split(&texts[done], separator);
            parts.into_iter().for_each(|part| add(texts, part));
        }
        done += 1;
    }
}

fn facts(calls: &[Call], texts: &[String], separators: &[String]) -> String {
    let uses = |function: &str| calls.iter().any(|call| call.function == function);
    let give = |name: &str, args: &[Value]| {
        builtin::call(name, args, Span::default()).and_then(Result::ok).map(|value| Term::known(&value).smt)
    };
    let mut found = Vec::new();
    for text in texts {
        let value = Value::Str(text.clone());
        let smt = string(text).smt;
        for (function, name) in CHECKED.into_iter().filter(|(function, _)| uses(function)) {
            match function {
                "split_" => {
                    for separator in separators {
                        let result = give(name, &[value.clone(), Value::Str(separator.clone())]);
                        let call = format!("(split_ {} {})", smt, string(separator).smt);
                        found.extend(result.map(|result| format!("(= {} {})", call, result)));
                    }
                }
                "|str Int|" => {
                    if let Some(n) = builtin::int_in(text)
                        && n.to_string() == *text
                    {
                        found.push(format!("(= (|str Int| {}) {})", Term::known(&Value::Int(n)).smt, smt));
                    }
                }
                _ => {
                    let result = give(name, std::slice::from_ref(&value));
                    found.extend(result.map(|result| format!("(= ({} {}) {})", function, smt, result)));
                }
            }
        }
    }
    let one_of = |term: &str, values: Vec<String>| {
        let each: Vec<String> = values.iter().map(|value| format!("(= {} {})", term, value)).collect();
        match each.is_empty() {
            true => "true".to_string(),
            false => format!("(or false {})", each.join(" ")),
        }
    };
    let quoted = |texts: &[String]| texts.iter().map(|text| string(text).smt).collect();
    for call in calls {
        let limit = match call.function {
            "|str Int|" => {
                let numbers = texts.iter().filter_map(|text| builtin::int_in(text));
                one_of(&call.args[0], numbers.map(|n| Term::known(&Value::Int(n)).smt).collect())
            }
            _ => one_of(&call.args[0], quoted(texts)),
        };
        if !found.contains(&limit) {
            found.push(limit);
        }
        if call.function == "split_" {
            found.push(one_of(&call.args[1], quoted(separators)));
        }
    }
    found.iter().map(|fact| format!("(assert {})\n", fact)).collect()
}

/// The text that `contract::quoted` wrote.
fn unquoted(text: &str) -> String {
    let mut chars = text.strip_prefix('"').and_then(|text| text.strip_suffix('"')).unwrap_or(text).chars();
    let mut found = String::new();
    while let Some(c) = chars.next() {
        found.push(match c {
            '\\' => match chars.next() {
                Some('n') => '\n',
                Some('t') => '\t',
                Some(other) => other,
                None => '\\',
            },
            c => c,
        });
    }
    found
}

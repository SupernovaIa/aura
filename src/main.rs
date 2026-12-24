//! Aura — a small, fast, verified language designed to be written by agents.
//!
//! Usage (D18):
//!   aura                       open the interactive REPL
//!   aura run [--json] FILE     check a file, then run it
//!   aura run --vm FILE         the same, without machine code
//!   aura check [--json] FILE   check a file without running it
//!   aura check --stops FILE    also report where it can stop with an error, or never end
//!   aura fmt [--check] FILE... format files in place, or only report

#![deny(unsafe_code)]

mod ast;
mod builtin;
// On other machines, for now, nobody asks what an instruction does with its
// registers.
#[cfg_attr(not(native), allow(dead_code))]
mod bytecode;
mod checker;
mod compiler;
mod contract;
mod diagnostic;
mod fmt;
mod interpreter;
mod lexer;
// The only module with `unsafe` code.
#[allow(unsafe_code)]
#[cfg(native)]
mod native;
mod object;
mod parser;
mod runtime;
mod solver;
mod token;
mod verifier;
mod vm;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod verifier_tests;
#[cfg(test)]
mod vm_tests;

use std::io::{self, IsTerminal, Write};
use std::process::ExitCode;

use ast::Expr;
use diagnostic::Diagnostic;
use interpreter::{Interpreter, Value};
use lexer::Lexer;
use parser::Parser;
use token::Token;

/// Stack for the interpreter thread: enough for `MAX_CALL_DEPTH` nested
/// calls in the tree-walker. It is reserved, not used, until calls need it.
pub const INTERPRETER_STACK: usize = 1024 * 1024 * 1024;

const USAGE: &str = "\
Usage:
  aura                       open the REPL
  aura run [--json] FILE     check a file and prove its contracts, then run it
  aura run --vm FILE         the same, in the VM instead of as machine code
  aura check [--json] FILE   the same, without running it
  aura check --stops FILE    also report where it can stop with an error, or never end
  aura fmt FILE...           format files in place
  aura fmt --check FILE...   only report the files that aren't formatted
  aura help                  show this message

Errors go to standard error; with --json, as one JSON document.";

/// Exit codes (D18): the program has errors, or the command couldn't do its
/// job (it was misused, or Z3 is missing).
const PROGRAM_ERRORS: u8 = 1;
const USAGE_ERROR: u8 = 2;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let worker = std::thread::Builder::new()
        .stack_size(INTERPRETER_STACK)
        .spawn(move || cli(&args))
        .expect("could not start the interpreter thread");
    worker.join().unwrap_or(ExitCode::FAILURE)
}

fn cli(args: &[String]) -> ExitCode {
    let Some(command) = args.first() else {
        run_repl();
        return ExitCode::SUCCESS;
    };
    match command.as_str() {
        "run" | "check" => {}
        "fmt" => return format_files(&args[1..]),
        "help" | "--help" | "-h" => {
            println!("{}", USAGE);
            return ExitCode::SUCCESS;
        }
        other => {
            let hint = if other.ends_with(".aura") || std::path::Path::new(other).is_file() {
                format!(": to run a file, use `aura run {}`", other)
            } else {
                String::new()
            };
            return usage_error(&format!("Unknown command '{}'{}", other, hint));
        }
    }

    let mut json = false;
    let mut in_vm = false;
    let mut stops = false;
    let mut file = None;
    for arg in &args[1..] {
        match arg.as_str() {
            "--json" => json = true,
            "--vm" if command == "run" => in_vm = true,
            "--stops" if command == "check" => stops = true,
            flag if flag.starts_with('-') => {
                return usage_error(&format!("Unknown flag '{}'", flag));
            }
            path if file.is_none() => file = Some(path),
            extra => return usage_error(&format!("Unexpected argument '{}'", extra)),
        }
    }
    let Some(path) = file else {
        return usage_error(&format!("`aura {}` needs a file", command));
    };
    let source = match std::fs::read_to_string(path) {
        Ok(source) => source,
        Err(e) => return usage_error(&format!("Could not read '{}': {}", path, e)),
    };

    let result = compile(&source, &Interpreter::new())
        .map_err(verifier::Failure::Program)
        .and_then(|items| verifier::verify(&items, stops).map(|()| items))
        .and_then(|items| {
            if command == "run" {
                execute(&items, in_vm)?;
            }
            Ok(())
        });
    let diagnostics = match result {
        Ok(()) => Vec::new(),
        Err(verifier::Failure::Program(diagnostics)) => diagnostics,
        // Nothing is wrong with the program, so there is no diagnostic.
        Err(verifier::Failure::Tool(message)) => {
            eprintln!("error: {}", message);
            return ExitCode::from(USAGE_ERROR);
        }
    };
    if json {
        eprintln!("{}", diagnostic::to_json(&diagnostics, path));
    } else if !diagnostics.is_empty() {
        eprint!("{}", diagnostic::render(&diagnostics, path, &source));
    }
    if diagnostics.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(PROGRAM_ERRORS)
    }
}

/// Compile a verified program and run it.
fn execute(items: &[Expr], in_vm: bool) -> Result<(), verifier::Failure> {
    let program = compiler::compile(items);
    let stdout = io::stdout().lock();
    // Someone watching wants each line at once; a file or a pipe, speed.
    let input = &mut io::stdin().lock();
    let result = if stdout.is_terminal() {
        run_program(&program, in_vm, input, &mut io::LineWriter::new(stdout))
    } else {
        run_program(&program, in_vm, input, &mut io::BufWriter::with_capacity(64 * 1024, stdout))
    };
    result.map_err(|stop| match stop {
        runtime::Stop::Error(diagnostic) => verifier::Failure::Program(vec![diagnostic]),
        // The reader left (`aura run x.aura | head`): nobody to tell.
        runtime::Stop::Output(e) if e.kind() == io::ErrorKind::BrokenPipe => {
            std::process::exit(i32::from(PROGRAM_ERRORS))
        }
        runtime::Stop::Output(e) => verifier::Failure::Tool(format!("Could not write the output: {}", e)),
    })
}

/// As machine code where Aura knows how (D27), and in the VM elsewhere.
fn run_program(
    program: &bytecode::Program,
    in_vm: bool,
    input: &mut dyn io::Read,
    out: &mut dyn Write,
) -> Result<(), runtime::Stop> {
    #[cfg(native)]
    if !in_vm && let Some(code) = native::Code::new(program) {
        return code.run(program, input, out);
    }
    #[cfg(not(native))]
    let _ = in_vm;
    vm::run(program, input, out)
}

/// `aura fmt`: formats each file in place, or with `--check` only reports
/// the ones that aren't formatted. A file with a syntax error is left as it
/// is and its error reported.
fn format_files(args: &[String]) -> ExitCode {
    let mut check = false;
    let mut files = Vec::new();
    for arg in args {
        match arg.as_str() {
            "--check" => check = true,
            flag if flag.starts_with('-') => {
                return usage_error(&format!("Unknown flag '{}'", flag));
            }
            path => files.push(path),
        }
    }
    if files.is_empty() {
        return usage_error("`aura fmt` needs at least one file");
    }

    let mut failed = false;
    for path in files {
        let source = match std::fs::read_to_string(path) {
            Ok(source) => source,
            Err(e) => return usage_error(&format!("Could not read '{}': {}", path, e)),
        };
        match fmt::format(&source) {
            Ok(formatted) if formatted == source => {}
            Ok(_) if check => {
                eprintln!("{} is not formatted (run `aura fmt {}`)", path, path);
                failed = true;
            }
            Ok(formatted) => {
                if let Err(e) = std::fs::write(path, formatted) {
                    eprintln!("error: Could not write '{}': {}", path, e);
                    failed = true;
                }
            }
            Err(fmt::FormatError::Syntax(diagnostic)) => {
                eprint!("{}", diagnostic::render(&[diagnostic], path, &source));
                failed = true;
            }
            Err(fmt::FormatError::Internal(message)) => {
                eprintln!(
                    "error: {} left untouched: {} (this is a bug in Aura)",
                    path, message
                );
                failed = true;
            }
        }
    }
    if failed {
        ExitCode::from(PROGRAM_ERRORS)
    } else {
        ExitCode::SUCCESS
    }
}

fn usage_error(message: &str) -> ExitCode {
    eprintln!("error: {}\n\n{}", message, USAGE);
    ExitCode::from(USAGE_ERROR)
}

fn run_repl() {
    println!("Aura REPL — type expressions or statements, Ctrl-D to exit.");
    let mut interpreter = Interpreter::new();
    let stdin = io::stdin();
    let mut source = String::new();
    // Everything run so far. An error can be in a function of an earlier
    // input, so the lines are numbered through the whole session.
    let mut session = String::new();

    loop {
        // A block left open keeps reading lines until its braces close.
        print!("{}", if source.is_empty() { "aura> " } else { "...   " });
        io::stdout().flush().unwrap();

        let mut line = String::new();
        match stdin.read_line(&mut line) {
            Ok(0) => {
                println!();
                break; // EOF (Ctrl-D)
            }
            Ok(_) => {}
            Err(e) => {
                eprintln!("Input error: {}", e);
                break;
            }
        }

        if source.is_empty() && line.trim().is_empty() {
            continue;
        }
        let blank = line.trim().is_empty();
        source.push_str(&line);
        // Keep reading while a block is open or the input stops halfway (a
        // signature waiting for its body). A blank line runs it anyway.
        if !blank && (open_braces(&source) > 0 || needs_more(&source, &interpreter)) {
            continue;
        }

        let numbered = "\n".repeat(session.lines().count()) + &source;
        session.push_str(&source);
        match run(&numbered, &mut interpreter) {
            // Echo the value of a bare expression; `print`, `let` and the
            // like evaluate to nil and stay quiet.
            Ok(Value::Nil) => {}
            Ok(value) => println!("{}", value),
            Err(diagnostics) => eprint!("{}", diagnostic::render(&diagnostics, "<repl>", &session)),
        }
        source.clear();
    }
}

/// How many `{` are still unclosed. Unlexable input counts as complete, so
/// the error is reported instead of waiting for more lines.
fn open_braces(source: &str) -> i64 {
    match Lexer::new(source).tokenize() {
        Ok(tokens) => tokens.iter().fold(0, |depth, spanned| match spanned.token {
            Token::LBrace => depth + 1,
            Token::RBrace => depth - 1,
            _ => depth,
        }),
        Err(_) => 0,
    }
}

/// Whether the source only fails because it ends too early.
fn needs_more(source: &str, interpreter: &Interpreter) -> bool {
    match Lexer::new(source).tokenize() {
        Ok(tokens) => match Parser::after(tokens, interpreter.known.clone()).parse() {
            Err(e) => e.message.ends_with("found end of input"),
            Ok(_) => false,
        },
        Err(_) => false,
    }
}

/// Lex, parse and type-check a chunk of source without running it. Nothing
/// runs if the checker finds any error (D17). The checker sees what earlier
/// REPL inputs declared, taken from the interpreter, so a failed input never
/// leaves half its declarations behind.
fn compile(source: &str, interpreter: &Interpreter) -> Result<Vec<Expr>, Vec<Diagnostic>> {
    let tokens = Lexer::new(source).tokenize().map_err(|e| vec![e])?;
    let items = Parser::after(tokens, interpreter.known.clone()).parse().map_err(|e| vec![e])?;
    checker::check(&items, interpreter.globals(), interpreter.functions())?;
    Ok(items)
}

/// Compile a chunk of source, then run it; returns the value of its last item.
/// The REPL doesn't prove contracts: the interpreter checks them (D20).
fn run(source: &str, interpreter: &mut Interpreter) -> Result<Value, Vec<Diagnostic>> {
    let items = compile(source, interpreter)?;
    interpreter.run(&items).map_err(|e| vec![e])
}

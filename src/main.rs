//! Aura — a small, fast, verified language designed to be written by agents.
//!
//! Usage:
//!   aura            open the interactive REPL
//!   aura <file>     run an .aura source file

mod ast;
mod checker;
mod interpreter;
mod lexer;
mod parser;
mod token;

#[cfg(test)]
mod tests;

use std::io::{self, Write};
use std::process::ExitCode;

use interpreter::{Interpreter, Value};
use lexer::Lexer;
use parser::Parser;
use token::Token;

/// Stack for the interpreter thread: enough for `MAX_CALL_DEPTH` nested
/// calls in the tree-walker. It is reserved, not used, until calls need it.
pub const INTERPRETER_STACK: usize = 1024 * 1024 * 1024;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let worker = std::thread::Builder::new()
        .stack_size(INTERPRETER_STACK)
        .spawn(move || match args.get(1) {
            Some(path) => run_file(path),
            None => {
                run_repl();
                ExitCode::SUCCESS
            }
        })
        .expect("could not start the interpreter thread");
    worker.join().unwrap_or(ExitCode::FAILURE)
}

fn run_file(path: &str) -> ExitCode {
    let source = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("Could not read '{}': {}", path, e);
            return ExitCode::FAILURE;
        }
    };

    let mut interpreter = Interpreter::new();
    match run(&source, &mut interpreter) {
        Ok(_) => ExitCode::SUCCESS,
        Err(e) => {
            report(&e);
            ExitCode::FAILURE
        }
    }
}

fn run_repl() {
    println!("Aura REPL — type expressions or statements, Ctrl-D to exit.");
    let mut interpreter = Interpreter::new();
    let stdin = io::stdin();
    let mut source = String::new();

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
        if !blank && (open_braces(&source) > 0 || needs_more(&source)) {
            continue;
        }

        match run(&source, &mut interpreter) {
            // Echo the value of a bare expression; `print`, `let` and the
            // like evaluate to nil and stay quiet.
            Ok(Value::Nil) => {}
            Ok(value) => println!("{}", value),
            Err(e) => report(&e),
        }
        source.clear();
    }
}

/// How many `{` are still unclosed. Unlexable input counts as complete, so
/// the error is reported instead of waiting for more lines.
fn open_braces(source: &str) -> i64 {
    match Lexer::new(source).tokenize() {
        Ok(tokens) => tokens.iter().fold(0, |depth, token| match token {
            Token::LBrace => depth + 1,
            Token::RBrace => depth - 1,
            _ => depth,
        }),
        Err(_) => 0,
    }
}

/// Whether the source only fails because it ends too early.
fn needs_more(source: &str) -> bool {
    match Lexer::new(source).tokenize() {
        Ok(tokens) => match Parser::new(tokens).parse() {
            Err(e) => e.ends_with("found Eof"),
            Ok(_) => false,
        },
        Err(_) => false,
    }
}

/// Print an error; type errors come several at once, one per line.
fn report(errors: &str) {
    for line in errors.lines() {
        eprintln!("Error: {}", line);
    }
}

/// Lex, parse, type-check and run a chunk of source; returns the value of
/// its last item. Nothing runs if the checker finds any error (D17). The
/// checker sees what earlier REPL inputs declared, taken from the
/// interpreter, so a failed input never leaves half its declarations behind.
fn run(source: &str, interpreter: &mut Interpreter) -> Result<Value, String> {
    let tokens = Lexer::new(source).tokenize()?;
    let items = Parser::new(tokens).parse()?;
    checker::check(&items, interpreter.globals(), interpreter.functions())
        .map_err(|errors| errors.join("\n"))?;
    interpreter.run(&items)
}

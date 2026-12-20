//! Aura — a small, fast, verified language designed to be written by agents.
//!
//! Usage:
//!   aura            open the interactive REPL
//!   aura <file>     run an .aura source file

mod ast;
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

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1) {
        Some(path) => run_file(path),
        None => {
            run_repl();
            ExitCode::SUCCESS
        }
    }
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
            eprintln!("Error: {}", e);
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
        source.push_str(&line);
        if open_braces(&source) > 0 {
            continue;
        }

        match run(&source, &mut interpreter) {
            // Echo the value of a bare expression; `print`, `let` and the
            // like evaluate to nil and stay quiet.
            Ok(Value::Nil) => {}
            Ok(value) => println!("{}", value),
            Err(e) => eprintln!("Error: {}", e),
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

/// Lex, parse, and run a chunk of source; returns the value of its last item.
fn run(source: &str, interpreter: &mut Interpreter) -> Result<Value, String> {
    let tokens = Lexer::new(source).tokenize()?;
    let items = Parser::new(tokens).parse()?;
    interpreter.run(&items)
}

//! Aura — a small, playful programming language.
//!
//! Usage:
//!   aura            open the interactive REPL
//!   aura <file>     run an .aura source file

mod ast;
mod interpreter;
mod lexer;
mod parser;
mod token;

use std::io::{self, Write};
use std::process::ExitCode;

use interpreter::Interpreter;
use lexer::Lexer;
use parser::Parser;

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
        Ok(()) => ExitCode::SUCCESS,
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

    loop {
        print!("aura> ");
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

        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        if let Err(e) = run(&line, &mut interpreter) {
            eprintln!("Error: {}", e);
        }
    }
}

/// Lex, parse, and execute a chunk of source with the given interpreter.
fn run(source: &str, interpreter: &mut Interpreter) -> Result<(), String> {
    let tokens = Lexer::new(source).tokenize()?;
    let statements = Parser::new(tokens).parse()?;
    interpreter.run(&statements)
}

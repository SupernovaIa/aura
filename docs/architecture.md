# Architecture

Aura is a **tree-walking interpreter**: source text is turned into a tree of
nodes (the AST), and the interpreter executes the program by walking that tree
directly. There is no bytecode and no compilation step — this is the simplest
design that runs real programs, which makes it ideal for learning.

> **Where this is heading.** This page describes the code as it is today.
> Aura is moving to a compiled, statically typed and verified design: a type
> checker (D11) and a contract verifier (D12) between the parser and the
> backend, and a bytecode VM (D10) as the backend. The tree-walker stays as the
> reference implementation. See [design.md](design.md).

## The pipeline

```
source text
    │
    ▼
┌─────────┐   Vec<Token>    ┌──────────┐   Vec<Stmt>    ┌──────────────┐
│  Lexer  │ ──────────────▶ │  Parser  │ ─────────────▶ │ Interpreter  │
└─────────┘                 └──────────┘                └──────────────┘
                                                               │
                                                               ▼
                                                          side effects
                                                        (print, state)
```

## Modules

| File                  | Responsibility                                            |
|-----------------------|-----------------------------------------------------------|
| `src/token.rs`        | The `Token` enum — the vocabulary of the language.        |
| `src/lexer.rs`        | Scans characters into tokens. Handles numbers, strings, identifiers, operators, comments, and newlines. |
| `src/ast.rs`          | The `Expr` and `Stmt` node types.                         |
| `src/parser.rs`       | Recursive-descent parser: tokens → AST. Encodes operator precedence. |
| `src/interpreter.rs`  | Walks the AST and evaluates it. Owns the variable environment and the `Value` type. |
| `src/main.rs`         | CLI entry point: file runner and REPL.                    |

## Key design points

### Newlines are significant

The lexer emits a `Newline` token to separate statements (runs of blank lines
collapse into one). This is what lets Aura drop semicolons, Python/Ruby style.

### Precedence lives in the parser

Each precedence level is its own function in the parser (`equality`,
`comparison`, `term`, `factor`, `unary`, `primary`), each calling the next one
up. Higher-precedence operators are parsed deeper in the tree, so they bind
tighter. This is the standard recursive-descent technique.

### The environment

Variables live in a single `HashMap<String, Value>` on the interpreter. There
are no scopes yet — every variable is global. Scopes arrive with blocks and
functions (see the [roadmap](roadmap.md)).

### Errors

Every stage returns `Result<_, String>`. An error anywhere short-circuits and
is printed by `main`. Errors are currently plain messages without line numbers;
richer diagnostics are a planned improvement.

## Why this shape?

The lexer/parser/interpreter split mirrors how most real language
implementations are organized, so the concepts transfer. Starting with a
tree-walker (rather than a bytecode VM or a native compiler) keeps every stage
small and independently testable while still running real programs.

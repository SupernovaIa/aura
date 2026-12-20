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
┌─────────┐   Vec<Token>    ┌──────────┐   Vec<Expr>    ┌──────────────┐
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
| `src/ast.rs`          | The `Expr` node type, plus `Function`, `Param` and `Type`. Everything is an expression (D2), so there is no statement type. |
| `src/parser.rs`       | Recursive-descent parser: tokens → AST. Encodes operator precedence. |
| `src/interpreter.rs`  | Walks the AST and evaluates it. Owns the variable environment and the `Value` type. |
| `src/main.rs`         | CLI entry point: file runner and REPL.                    |
| `src/tests.rs`        | End-to-end tests: Aura source in, printed output or error out (`cargo test`). |

## Key design points

### Newlines are significant

The lexer emits a `Newline` token to separate items (runs of blank lines
collapse into one). This is what lets Aura drop semicolons, Python/Ruby style.

### Precedence lives in the parser

Each precedence level is its own function in the parser (`or`, `and`, `not`,
`equality`, `comparison`, `term`, `factor`, `unary`, `primary`), each calling the next one
up. Higher-precedence operators are parsed deeper in the tree, so they bind
tighter. This is the standard recursive-descent technique.

### The environment

Bindings live in a stack of scopes, one `HashMap` per open block, innermost
last. Each binding records whether it was declared with `let` or `var`. A
lookup walks from the innermost scope outwards, which is what lets an inner
block hide an outer name. The outermost scope is global and survives between
REPL inputs.

Functions live apart from the scopes, in their own table: they are not values
(D16). `run` registers every top-level `fn` before executing anything, which
is why a call can come before its declaration. A call evaluates the arguments
in the caller's scope, then swaps the whole scope stack for a single frame
holding the parameters, so the body can't see the caller's variables. The
caller's scopes come back when the call ends, whatever happens.

### Call depth

The tree-walker uses the native stack for every nested call, so `main` runs it
on a thread with a 1 GiB stack (reserved, not used up front) and the
interpreter stops at 10,000 nested calls with a clear error.

### Errors

Every stage returns `Result<_, String>`. An error anywhere short-circuits and
is printed by `main`. Inside the interpreter, `break` and `continue` travel the
same way: evaluation returns a `Signal` (`Break`, `Continue`, `Return` or `Error`)
that passes up through blocks and `if`s until a loop (or, for `Return`, the
function call) catches it. The parser rejects a `break` or `continue` outside
a loop, a `return` outside a function and a `fn` inside a block before
anything runs. Errors are currently plain messages without line numbers;
richer diagnostics are a planned improvement.

## Why this shape?

The lexer/parser/interpreter split mirrors how most real language
implementations are organized, so the concepts transfer. Starting with a
tree-walker (rather than a bytecode VM or a native compiler) keeps every stage
small and independently testable while still running real programs.

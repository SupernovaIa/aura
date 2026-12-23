# Architecture

Aura is a **tree-walking interpreter**: source text is turned into a tree of
nodes (the AST), and the interpreter executes the program by walking that tree
directly. There is no bytecode and no compilation step — this is the simplest
design that runs real programs, which makes it ideal for learning.

> **Where this is heading.** This page describes the code as it is today.
> Aura is moving to a compiled design: a bytecode VM (D10) as the backend. The tree-walker stays as the
> reference implementation. See [design.md](design.md).

## The pipeline

```
source text
    │
    ▼
┌───────┐ Vec<Token> ┌────────┐ Vec<Expr> ┌─────────┐ ok ┌──────────┐ ok ┌─────────────┐
│ Lexer │ ─────────▶ │ Parser │ ────────▶ │ Checker │ ─▶ │ Verifier │ ─▶ │ Interpreter │
└───────┘            └────────┘           └─────────┘    └──────────┘    └─────────────┘
                                               │           │      ▲             │
                                               ▼           ▼      ▼             ▼
                                          type errors  contract   Z3       side effects
                                         (all at once)  errors            (print, state)
```

## Modules

| File                  | Responsibility                                            |
|-----------------------|-----------------------------------------------------------|
| `src/token.rs`        | The `Token` enum — the vocabulary of the language.        |
| `src/lexer.rs`        | Scans characters into tokens. Handles numbers, strings, identifiers, operators, comments, and newlines. |
| `src/ast.rs`          | The `Expr` node type, plus `Function`, `Param` and `Type`. Everything is an expression (D2), so there is no statement type. |
| `src/parser.rs`       | Recursive-descent parser: tokens → AST. Encodes operator precedence. |
| `src/checker.rs`      | Static type checker (D17): infers the type of every expression and collects all type errors before anything runs. |
| `src/contract.rs`     | Contract clauses (D19): what they may contain, and how they are evaluated, with exact integers. |
| `src/verifier.rs`     | The verifier (D20): turns each clause that must hold into a question for the solver. |
| `src/solver.rs`       | Runs `z3`, asks the questions and reads the answers and counterexamples. |
| `src/diagnostic.rs`   | Positions and spans, the error codes, and how errors print: for people (Rust style) or as JSON. |
| `src/fmt.rs`          | `aura fmt`: prints the AST back out in the one layout, putting the comments back in place. |
| `src/interpreter.rs`  | Walks the AST and evaluates it. Owns the variable environment and the `Value` type. |
| `src/main.rs`         | CLI entry point: file runner and REPL.                    |
| `src/tests.rs`        | End-to-end tests: Aura source in, printed output or error out (`cargo test`). |
| `src/verifier_tests.rs` | Programs that must prove, broken versions that must not, and random programs. |
| `tests/cli.rs`        | Tests of the `aura` command: subcommands, `--json` and exit codes. |
| `tests/programs.rs`   | Runs every program in `tests/programs/` and compares its output and diagnostics with the `.out` and `.err.json` next to it. |
| `skills/aura/`        | The Aura Agent Skill. Its examples are checked by `src/tests.rs`. |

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

### The type checker

The checker walks the whole AST once, with the same scope stack and function
table as the interpreter, but it holds types instead of values. Besides the
five types a program can write, it has two of its own: `Never`, the type of
`return`, `break` and `continue` (they fit anywhere, because nothing comes
out of them), and `Unknown`, the type of something that already failed, which
is accepted everywhere so one mistake is reported once.

It also tracks whether each expression's value is used, which is what makes
an `if` without `else` fine as a statement and an error as a value.

In the REPL, the checker starts from the interpreter's global bindings and
functions, so it always agrees with what actually ran, even after an input
fails halfway at runtime.

The interpreter keeps its own runtime type checks: it is the reference
implementation, and a mismatch between the two would show up in its tests.

### Contracts

`contract.rs` evaluates `requires`, `ensures` and `invariant` clauses apart
from ordinary code, because they follow other rules: they can't run code, and
their integers are mathematical. It holds them in an `i128` and reports
`E405` when that overflows. The checker calls `contract::violations` before
typing a clause, so the evaluator only meets formulas.

A call evaluates every `requires` with the parameters as the only scope, runs
the body, and evaluates every `ensures` in the same scope plus `result`. A
`return` has been caught by then, so every way out is covered.

### The verifier

The verifier walks each function once, like the interpreter, but variables
hold formulas instead of values. Next to them it keeps a list of facts: the
`requires`, the condition of the branch it is in, what each call ensures. At
every clause that must hold it saves a question, "do these facts imply this
clause?", and then takes the clause as one more fact.

After an `if`, the two states become one: a variable that differs is worth
"this if the condition was true, that otherwise", and a fact from one branch
only counts when that branch was taken. This keeps the work proportional to
the size of the function, not to its number of paths. A path that ends in
`return`, `break` or `continue` has no value (`None`), so it drops out of the
join.

At a loop, every variable it assigns becomes unknown, and the invariant is
the only thing known about it. The body is then walked once, for any turn.

The questions of the whole program go to one `z3` process, separated by
`(reset)`. To prove a clause, Aura asks for values that meet the facts and
break the clause: "unsat" means there are none, so it is proven, and "sat"
comes with the counterexample.

To try the verifier on many more random programs than the tests do:
`AURA_FUZZ=600 AURA_SEED=7 cargo test random -- --nocapture`.

### The formatter

`aura fmt` lexes with `tokenize_with_comments`, which keeps the comments
the parser never sees, parses, and prints the AST back out. Literals are
copied from the source by their span, so `1e3` and `"\t"` stay as written.
Each block, `if`, `while` and call first tries its one-line form and falls
back to several lines when it doesn't fit in 100 columns or holds a comment.
Comments are written in source order: those before an item go above it, the
one at the end of its line after it, and any left at the end of a block
before its `}`. Nothing is dropped.

Before returning, it parses its own output and compares it with the
original: the AST without positions (spans print as `@line:col-line:col`
precisely so they are easy to strip) and the list of comments. If either
differs, the file is left untouched and the error says it is a bug.

### Call depth

The tree-walker uses the native stack for every nested call, so `main` runs it
on a thread with a 1 GiB stack (reserved, not used up front) and the
interpreter stops at 10,000 nested calls with a clear error.

### Errors

Every error is a `Diagnostic` (D18): a stable code, a span, a message and an
optional hint. The lexer records the span of every token and the parser
gives every AST node the span from its first token to its last, so any stage
can point at the exact source it is complaining about. Errors about a value
point at where the value comes from (`Expr::value_span`): the last item of a
block, not the whole block.

The lexer and the parser stop at their first error, the checker collects all
of them, and the interpreter stops at the first runtime error. `main` prints
them all to standard error, either in Rust's style (`diagnostic::render`) or
as one JSON document (`diagnostic::to_json`), and exits with `1`; a misused
command exits with `2`. Standard output only carries what the program
prints.

Inside the interpreter, `break` and `continue` travel the same way as errors:
evaluation returns a `Signal` (`Break`, `Continue`, `Return` or `Error`) that
passes up through blocks and `if`s until a loop (or, for `Return`, the
function call) catches it. The parser rejects a `break` or `continue` outside
a loop, a `return` outside a function and a `fn` inside a block before
anything runs.

The interpreter's own type checks report `E300`, an internal error: the
checker should have caught them first, so reaching one is a bug.

## Why this shape?

The lexer/parser/interpreter split mirrors how most real language
implementations are organized, so the concepts transfer. Starting with a
tree-walker (rather than a bytecode VM or a native compiler) keeps every stage
small and independently testable while still running real programs.

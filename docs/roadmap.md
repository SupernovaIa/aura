# Roadmap

Aura grows in small, self-contained milestones. Each one should leave the
language in a working, runnable state.

## Milestone 1 — Expressions and variables ✅ (done)

- Values: `Int` (i64), `Float` (f64), strings, `true`/`false`, `nil` (D9)
- Arithmetic `+ - * /` and `//` with precedence, promotion, and grouping
- Comparisons `< <= > >= == !=`
- Unary `-` and `!`
- String concatenation with `+`
- Variables (`name = value`)
- `print`
- `#` comments
- REPL and file execution

## Milestone 2 — Control flow (next)

- [ ] `if` / `else`
- [ ] `while` loops
- [ ] Blocks and lexical scopes
- [ ] Echo the value of bare expressions in the REPL

## Milestone 3 — Functions

- [ ] Function definitions and calls
- [ ] `return`
- [ ] Call stack and local scopes
- [ ] Recursion

## Milestone 4 — Richer data

- [ ] Lists
- [ ] Dictionaries / maps
- [ ] Indexing and iteration

## Milestone 5 — Standard library and polish

- [ ] Built-in functions (`len`, `input`, type conversions, ...)
- [ ] Error messages with line numbers
- [ ] Integration tests over `.aura` example programs

## Milestone 6 — Static type checking (path B)

Layer a **static + strong type checker** on top of the dynamic core, as a new
pass between the parser and the interpreter (see design decision D8). Aura stays
interpreted (D7).

- [ ] Decide annotations vs full type inference
- [ ] Define the type system (which types, generics?, subtyping?)
- [ ] The type-checker pass: reject type errors before execution
- [ ] Type-error diagnostics

## Ideas parking lot

Things worth considering later, no commitment:

- A bytecode VM — *performance only*, independent of the language design (D7)
- User-defined types / structs
- Pattern matching
- A module / import system
- A formatter for `.aura` files

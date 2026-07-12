# Roadmap

Aura grows in small, self-contained milestones. Each one should leave the
language in a working, runnable state.

## Milestone 1 — Expressions and variables ✅ (done)

- Values: numbers (`f64`), strings, `true`/`false`, `nil`
- Arithmetic `+ - * /` with precedence and grouping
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

## Ideas parking lot

Things worth considering later, no commitment:

- A bytecode VM for speed
- User-defined types / structs
- Pattern matching
- A module / import system
- A formatter for `.aura` files

# Aura

A small, fast, verified programming language designed to be written by AI
agents, with a Python/Ruby-flavored syntax, implemented in Rust.

> Functions state what they require and what they guarantee, and a program
> only runs once those contracts are proven. Inspired by Anthropic's
> [Rattle](https://github.com/anthropics/rattle), at a much smaller scale.
> See the [design](docs/design.md) for the goals and the decisions behind them.
>
> Today Aura is still a tree-walking interpreter (milestone 1); the compiler,
> the type checker and the verifier are on the [roadmap](docs/roadmap.md).

## Quick start

```sh
# Run a file
cargo run -- examples/hello.aura

# Open the interactive REPL
cargo run
```

## A taste of Aura

```
print "Hello, Aura!"

let radius = 3
let pi = 3.14159
print pi * radius * radius

# `if` is an expression
let a = 3
let b = 7
print if a > b { a } else { b }     # 7

# `while`, with an invariant checked on every turn
let n = 5
var i = 0
var total = 0
while i < n invariant 0 <= i and i <= n {
  i = i + 1
  total = total + i
}
print total                         # 15
```

Source files use the `.aura` extension.

## Documentation

Full documentation lives in [`docs/`](docs/):

- [Design](docs/design.md) — goals and design decisions
- [Language Guide](docs/language-guide.md) — a tour of the language
- [Grammar](docs/grammar.md) — syntax reference and grammar
- [Architecture](docs/architecture.md) — how the interpreter is built
- [Roadmap](docs/roadmap.md) — what's done and what's next

## Status

Milestone 1 is complete: literals, arithmetic, comparisons, string
concatenation, variables, `print`, comments, a REPL, and file execution.
See the [roadmap](docs/roadmap.md) for details.

## License

MIT — see [LICENSE](LICENSE).

# Aura

A small, playful programming language with a Python/Ruby-flavored syntax,
implemented in Rust as a tree-walking interpreter.

> A personal project to learn, from the inside, how a language actually works:
> lexer → parser → interpreter.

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

radius = 3
pi = 3.14159
area = pi * radius * radius
print area

# Strings concatenate with +
print "Hello" + ", " + "world"

# Booleans and comparisons
print 10 > 3
print 2 + 2 == 4
```

Source files use the `.aura` extension.

## Documentation

Full documentation lives in [`docs/`](docs/):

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

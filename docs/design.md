# Design

This document is the source of truth for Aura's design. It records *what* we
decided and *why*, so we stop improvising. When a new decision is made, add it
here before implementing it.

## Philosophy

> **Aura** is a small, **expression-oriented** language with uniform semantics.
> It exists to *understand how a language works from the inside* and to
> *experiment with language-design ideas*. When in doubt we pick the most
> coherent and elegant option, even if less "practical", and the most
> understandable to implement, even if less powerful.

Aura is **not** trying to be an ergonomic day-to-day scripting language or to
ship a large standard library. It is a learning vehicle, an idea laboratory,
and an exercise in elegance.

### Tie-breakers

When two options compete, prefer, in order:

1. **Uniformity** — one rule that always applies beats several special cases.
2. **Elegance** — coherent and readable over familiar-but-messy.
3. **Implementability** — the version that is clearer to build and explain.

## Decisions

### D1 — Syntax family

Clean, low-noise syntax in the spirit of Python/Ruby for *readability*, but the
*semantics* are expression-oriented/functional. These are compatible: readable
surface, principled core.

### D2 — Everything is an expression

Every construct evaluates to a value. `if`, blocks, and (eventually) loops all
produce a value. A block's value is its **last expression**.

```
let max = if a > b { a } else { b }

let y = {
  let tmp = f(x)
  tmp * 2          # the block evaluates to this
}
```

*Why:* uniform semantics — in the interpreter everything flows through a single
"evaluate to a `Value`" path, with no separate statement/expression categories.
More elegant and simpler to implement at the same time.

### D3 — Blocks are delimited by braces `{ }`

Not significant indentation, not `do…end`.

*Why:* trivial and unambiguous to parse; works identically inline or across
multiple lines, which is exactly what the expression model (D2) needs
(`if a > b { a } else { b }` on one line). Significant indentation is filed as
a possible future *laboratory* experiment, not the default.

### D4 — Bindings: `let` (immutable) / `var` (mutable)

Immutable by default. `let` introduces an immutable binding; `var` introduces a
mutable one. Reassigning a `let` binding is an error.

```
let pi = 3.14159    # immutable — reassigning later is an error
var count = 0       # mutable
count = count + 1   # ok
```

*Why:* immutability is the natural/primary form (fits the elegant, functional
philosophy and pushes toward computing new values rather than mutating). `var`
reads as "this varies", which is clear and teachable. Chosen over Rust's
`let`/`let mut` (wanted two distinct words, no modifier) and over JS's
`let`/`const` (that makes the plain keyword mutable, fighting immutable-by-default).

### D5 — File extension

Source files use `.aura` (not `.au`, which collides with an audio format).

### D6 — Comments

`#` starts a comment that runs to the end of the line.

## Values (current)

| Type    | Notes                                   |
|---------|-----------------------------------------|
| Number  | 64-bit float (`f64`) for now — see Q1   |
| String  | escapes `\n \t \" \\`                    |
| Boolean | `true` / `false`                        |
| Nil     | `nil`                                    |

**Truthiness:** only `nil` and `false` are falsy; everything else is truthy.

## Open questions (to decide, roughly in order)

- **Q1 — Numbers:** one number type (`f64`) or separate integers and floats?
  Integer overflow behavior? This affects a lot, so decide early.
- **Q2 — Type system:** stay dynamically typed, or add gradual/optional type
  annotations later? Any runtime type introspection?
- **Q3 — Control flow:** keywords and forms for `if`/`else`, loops. Given D2,
  what does a loop *evaluate to*? Is there `elif`/`else if`? A `match`?
- **Q4 — Functions:** definition syntax, are they first-class values, closures,
  anonymous functions/lambdas, how `return` interacts with D2.
- **Q5 — Error handling:** exceptions vs a `Result`-like value vs panics.
- **Q6 — Collections:** lists, maps; literals, indexing, iteration.
- **Q7 — Naming conventions:** `snake_case` vs `camelCase`; keyword list.
- **Q8 — Equality & ordering:** structural vs identity; comparing across types.

## Milestone alignment

Design decisions gate implementation. Milestone 2 (control flow) is blocked on
Q1 and Q3. See [roadmap.md](roadmap.md).

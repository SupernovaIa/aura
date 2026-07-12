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

### D7 — Execution model: tree-walking interpreter

Aura is **interpreted** via a tree-walking evaluator, not compiled. The
interpreter walks the AST and evaluates it directly.

*Why:* it is the most transparent lens for *understanding* how a language runs
(no bytecode layer in the way) and the fastest to iterate on for *experiments*.
Aura does not chase performance, so we don't pay for the cost of interpretation.
Execution model and typing discipline are independent axes (see D8): adding a
type checker does not require compiling.

A bytecode compiler + VM is filed as a *performance-only* laboratory experiment
(see the roadmap parking lot); it is not a language-design concern.

### D8 — Typing: dynamic + strong now, static + strong later

Aura is **dynamically and strongly typed** today: values carry their type at
runtime, there are no annotations, and type errors surface at runtime. It is
*strong* — no silent coercions (`"a" + 1` is an error, not `"a1"`).

We take **path A**: build the dynamic core first (control flow, functions,
collections), then add a **static + strong type checker** as a dedicated later
milestone (**path B**), as a new pass between the parser and the interpreter.
Static typing is orthogonal to D7 — Aura stays interpreted either way.

Open sub-questions for the future checker (annotations vs full inference,
generics, subtyping) are deferred to that milestone.

### D9 — Numbers: `Int` (i64) and `Float` (f64)

Two numeric types: `Int` (signed 64-bit) and `Float` (64-bit IEEE-754).

- **Literals:** a number with no `.` or exponent is an `Int` (`42`); with a `.`
  or exponent it is a `Float` (`3.14`, `1e3`).
- **Promotion:** mixed arithmetic promotes `Int` to `Float`; the result is
  `Float` (`1 + 2.0 == 3.0`). This stays inside the numeric family and does not
  violate strong typing — string↔number mixing is still an error.
- **Division:** `/` is always true division and yields a `Float`, even between
  two `Int`s (`10 / 4 == 2.5`). `//` is floor division: `Int // Int` yields an
  `Int` (`10 // 4 == 2`), otherwise a `Float` (`7.0 // 2 == 3.0`). (Python model.)
- **Overflow:** `Int` arithmetic is checked; overflow is a runtime error, not a
  silent wrap.

*Why:* real `Int`/`Float` is precise and the most educational (overflow becomes
a visible concept). The Python division model keeps `/` a single,
type-independent meaning (uniformity) and avoids the `1/2 == 0` trap. A runtime
error on overflow matches "prefer a clear failure over guessing".

## Values (current)

| Type    | Notes                                   |
|---------|-----------------------------------------|
| Int     | signed 64-bit (`i64`), checked overflow |
| Float   | 64-bit IEEE-754 (`f64`)                 |
| String  | escapes `\n \t \" \\`                    |
| Boolean | `true` / `false`                        |
| Nil     | `nil`                                    |

**Truthiness:** only `nil` and `false` are falsy; everything else is truthy.

## Open questions (to decide, roughly in order)

- ~~**Q1 — Numbers**~~ → resolved by **D9**: `Int` (i64) + `Float` (f64),
  Python-style division, checked overflow.
- ~~**Q2 — Type system**~~ → resolved by **D8**: dynamic + strong now, static +
  strong type checker as a later milestone (path A now, B later).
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
Q3. See [roadmap.md](roadmap.md).

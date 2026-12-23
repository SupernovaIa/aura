---
name: aura
description: Write, check, run and format programs in Aura, a small statically typed language with Python/Ruby-flavored syntax (`.aura` files). Use when creating or editing `.aura` files, running the `aura` command, or fixing Aura errors (codes E101 to E405).
---

# Writing Aura

Aura is small and strict: static types, no truthiness, no implicit
conversions. A whole program is checked before any of it runs, and every
error has a stable code.

## The loop

1. Write the program.
2. Run `aura check --json prog.aura`. It never runs the program. The
   diagnostics come on **standard error** as one JSON document,
   `{"diagnostics":[...]}`; each has `code`, `message`, `help` (or `null`),
   `stage` and `start` / `end` (line and column, from 1; `end` is just past
   the span). An empty list means the program is fine.
3. Fix every diagnostic. Type errors all come at once; a syntax error stops
   at the first one, so check again after fixing it. Follow `help` when it is
   there.
4. Run `aura run prog.aura`. Standard output carries only what the program
   prints; runtime errors (`E3xx`, `E403` to `E405`) go to standard error.
5. Run `aura fmt prog.aura` before handing the file over. There are no style
   options.

Exit codes: `0` success, `1` the program has errors (or, with
`aura fmt --check`, a file isn't formatted), `2` the command was misused.

## The language

```aura
# Bindings: `let` is immutable; `var` is mutable and keeps its type
let name = "Aura"
var count = 0
count = count + 1

# Int (64-bit, overflow is an error) and Float; mixing them gives a Float
let ratio = 10 / 4  # 2.5: `/` always gives a Float
let half = 10 // 4  # 2: `//` floors, and Int // Int is an Int

# Functions: a type on every parameter, `-> Type` unless it returns nothing
fn clamp(x: Int, lo: Int, hi: Int) -> Int {
  if x < lo { return lo }
  if x > hi { hi } else { x }
}

# A contract: what the caller must give and what the function promises
fn mid(lo: Int, hi: Int) -> Int
  requires lo <= hi
  ensures lo <= result and result <= hi
{
  lo + (hi - lo) // 2
}

fn greet(who: String) {
  print "Hello, " + who
}

# `if` is an expression: both branches must have the same type
let larger = if count > 5 { count } else { 5 }

# One loop, `while`, with an optional invariant, `break` and `continue`
var i = 0
while i < 3 invariant 0 <= i and i <= 3 { i = i + 1 }

greet(name)
print clamp(42, 0, 10)
```

The rules that matter:

- Items are separated by newlines: no semicolons, one item per line. `#`
  starts a comment.
- Everything is an expression. A block `{ ... }` is a scope and its value is
  its last item; a function returns its body's last expression, and
  `return` leaves early.
- The types are `Int`, `Float`, `Bool`, `String` and `Nil`. Write them only
  on function signatures; everything else is inferred.
- Conditions and `and`, `or`, `not` take a `Bool`. `0`, `""` and `nil` are
  not false.
- `==` and `!=` take two values of the same type, or two numbers.
  `< <= > >=` take numbers only.
- `+` adds numbers or joins two strings. Nothing converts automatically:
  there is no number-to-string conversion.
- Functions live at the top level only, in any order (a call may come before
  the declaration). A function sees its parameters and the other functions,
  never variables declared outside it. Parameters are immutable. Calls are
  positional, with no default values, and arguments must match exactly: an
  `Int` doesn't fit a `Float` parameter.
- Functions are not values: no lambdas, closures or passing functions
  around.
- An `if` without `else` is `nil`, and its value can't be used.
- An inner block may reuse an outer name; the same block can't declare a
  name twice.
- `print expr` is the only output.

## Contracts

- Every `requires` goes before the first `ensures`, one clause per line.
  Several clauses must all hold. They are checked at runtime on every call.
- A clause, like a loop `invariant`, is a `Bool` formula: values, names,
  arithmetic, comparisons, `and`, `or`, `not`. No calls, `if` or blocks. For
  "if a then b", write `not a or b`.
- It sees only the parameters and, in an `ensures`, `result`. Its integers
  never overflow.
- `E403` is the caller's mistake: fix the call. `E404` is the function's: fix
  the body.
- Never weaken or delete a contract to make a program pass. If you think the
  contract itself is wrong, say so and explain why.

## Mistakes to avoid

| Don't write | Write | Code |
|---|---|---|
| `print !done` | `print not done` | E102 |
| `x = 1` to create `x` | `let x = 1` or `var x = 1` | E201 |
| `let` for something you reassign | `var` | E207 |
| `if count { ... }` | `if count > 0 { ... }` | E205 |
| `"total: " + 3` | print the text and the number separately | E203 |
| `1 == "1"` | compare values of the same type | E204 |
| `let s = if c { 1 }` | `let s = if c { 1 } else { 0 }` | E211 |
| `if c { 1 } else { "one" }` | the same type in both branches | E210 |
| reading an outer variable in a function | pass it as a parameter | E201 |
| assigning to a parameter | `var copy = x`, then change `copy` | E208 |
| `half(3)` when `half` takes a `Float` | `half(3.0)` | E215 |
| `fn` inside a block or another function | declare it at the top level | E109 |
| `elif` | `else if` | E106 |
| `requires is_ok(x)` | the condition itself: `requires x > 0` | E401 |
| `requires 0 <= x <= 9` | `requires 0 <= x and x <= 9` | E204 |
| `{` on the line after `if` or `while` | `{` on the same line | E105 |

## Not in Aura yet

Lists and maps, `for`, string conversion or formatting, reading input,
function values, `match`, modules, `assert` and proving contracts before
running are planned but don't exist. Don't invent them: if a task needs
one, say so.

## Error codes

`E1xx` are syntax errors, `E2xx` type errors, `E3xx` runtime errors and
`E4xx` contract errors;
`E300` is a bug in Aura itself. Each code, with an example and its fix:
<https://github.com/SupernovaIa/aura/blob/main/docs/errors.md>.

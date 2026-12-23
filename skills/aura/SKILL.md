---
name: aura
description: Write, check, run and format programs in Aura, a small statically typed language with Python/Ruby-flavored syntax (`.aura` files). Use when creating or editing `.aura` files, running the `aura` command, or fixing Aura errors (codes E101 to E409).
---

# Writing Aura

Aura is small and strict: static types, no truthiness, no implicit
conversions. A whole program is checked before any of it runs, and every
error has a stable code.

## The loop

1. Write the program, with a contract on every function that has something
   to promise.
2. Run `aura check --json prog.aura`. It checks types and proves every
   contract, without running the program. It needs `z3` installed. The
   diagnostics come on **standard error** as one JSON document,
   `{"diagnostics":[...]}`; each has `code`, `message`, `help` (or `null`),
   `stage` and `start` / `end` (line and column, from 1; `end` is just past
   the span). An empty list means the program is fine.
3. Fix every diagnostic. Type errors all come at once; a syntax error stops
   at the first one, so check again after fixing it. Follow `help` when it is
   there.
4. Run `aura run prog.aura`. Standard output carries only what the program
   prints; runtime errors (`E3xx`) go to standard error.
5. If the program has to work with any input, run `aura check --stops --json prog.aura`
   too. See "Where it can stop" below.
6. Run `aura fmt prog.aura` before handing the file over. There are no style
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

# Lists are values: changing `scores` never changes a copy of it
var scores = [3, 9, 2]
scores[0] = 4
scores = scores + [7]
var names: [String] = []  # an empty list needs its type
print len(scores)

# `for`: each item, each position and item, or a range (the end is left out)
for score in scores { print score }
for i, score in scores { scores[i] = score * 2 }
for k in 0..3 { print k }

# Maps: `m[k]` stops the program if `k` isn't there, so ask first with `in`
var ages: [String: Int] = [:]  # an empty map is `[:]` and needs its type
ages["ada"] = 36               # adds the key, or changes its value
let age = if "bob" in ages { ages["bob"] } else { 0 }
for name in keys(ages) { print name }

# Text: `str` of anything; `int` and `float` of a String, asking first
print "total: " + str(count)
let n = if is_int("42") { int("42") } else { 0 }
let parts = split("a,b", ",")  # ["a", "b"]; split(s, "") gives the characters
print join(parts, " and ")

# The lines of the standard input, all at once: `aura run prog.aura < data.txt`
for line in input() { print line }

# `forall` and `exists`, in contracts, invariants and asserts only
fn max(xs: [Int]) -> Int
  requires len(xs) > 0
  ensures forall x in xs: x <= result
  ensures exists x in xs: x == result
{
  var best = xs[0]
  for i, x in xs
    invariant forall j in 0..i: xs[j] <= best
    invariant exists y in xs: y == best
  {
    if x > best { best = x }
  }
  best
}

# `while`, with optional invariants, `break` and `continue`
var i = 0
while i < 3
  invariant 0 <= i
  invariant i <= 3
{
  i = i + 1
}

greet(name)
print clamp(42, 0, 10)
```

The rules that matter:

- Items are separated by newlines: no semicolons, one item per line. `#`
  starts a comment.
- Everything is an expression. A block `{ ... }` is a scope and its value is
  its last item; a function returns its body's last expression, and
  `return` leaves early.
- The types are `Int`, `Float`, `Bool`, `String`, `Nil`, lists (`[Int]`,
  `[[Int]]`) and maps (`[String: Int]`). Write them only on function signatures
  and on empty lists and maps; everything else is inferred.
- Conditions and `and`, `or`, `not` take a `Bool`. `0`, `""` and `nil` are
  not false.
- `==` and `!=` take two values of the same type, or two numbers.
  `< <= > >=` take numbers only.
- `+` adds numbers, or joins two strings or two lists. Nothing converts automatically:
  use `str(x)`, `int(x)` and `float(x)`.
- `int(s)` takes only digits with an optional `-`; `float(s)` also a point and an
  exponent. No spaces. `int` of a Float drops its decimals.
- `input()` gives the same list every time. It can't ask and wait for an answer.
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
- List positions start at 0; a negative index is an error. There are no
  methods: add with `xs = xs + [v]`, change with `xs[i] = v`, and that is all.
  `len` works on lists and maps, not on strings.
- A map key is an `Int`, a `String` or a `Bool`. Keys keep the order they were
  added in. `keys(m)` is a list, and the only way to go through a map. Keys can't be
  removed. `in` works on maps, not on lists.
- A `for` reads its list once, at the start. Its names can't be assigned.
- `print expr` is the only output. To put several things on a line, join them:
  `print name + ": " + str(n)`.
- Strings have no index and no order (`<`). For a character or a length, go through
  `split(s, "")`.

## Contracts

- Every `requires` goes before the first `ensures`, one clause per line.
  Several clauses must all hold. They are proven before the program runs, for
  every input.
- A clause, like a loop `invariant`, is a `Bool` formula: values, names,
  arithmetic, comparisons, `and`, `or`, `not`, `in`, lists, maps, `forall`,
  `exists`, and Aura's own functions (`len`, `keys`, `is_int`, `split`...) except
  `input`.
  No other calls, `if` or blocks. For "if a then b", write `not a or b`.
- It sees only the parameters and, in an `ensures`, `result`. Its integers
  never overflow.
- A call is seen only through the callee's contract. If a caller needs a fact
  about the result, the callee has to `ensures` it.
- A loop is seen only through its `invariant` clauses, one per line. They must
  hold before the first turn and after each one, and together with the exit
  condition they must imply what comes next. Say everything you need about each variable the loop
  assigns: its bounds (`0 <= i and i <= n`) and its meaning
  (`total == i * (i + 1) // 2`).
- In the invariants of a `for`, the position `i` means "the items before `i` are
  done", and its bounds are already known. The item isn't available: write
  `xs[k]` with `forall k in 0..i`. When the loop builds or changes a list, also
  state its length: `invariant len(out) == i`, `invariant len(xs) == n`.
- An index inside a clause must be in range, and a key must be in its map, for
  the clause to hold: `requires k in m` before `m[k]`, or
  `not (k in m) or m[k] > 0`.
- About a map, write clauses over its keys: `forall k in keys(m): m[k] >= 0`. When
  a loop fills one, say that the keys so far are in it (`forall j in 0..i: xs[j] in m`)
  and what is true of every key in it.
- `assert clause` is proven where it stands and can be used afterwards. Use
  it as a step when the solver gives up (`E408`).

An error comes with values that break the clause. First ask whether they can
really happen:

- They can: it is a bug. `E403` is fixed in the caller, `E404` in the body,
  `E406` in the loop, `E407` in the code before the `assert`.
- They can't: a fact is missing. Strengthen the loop's `invariant` or the
  callee's `ensures`, never the clause that failed.

- Never weaken or delete a contract to make a program pass. If you think the
  contract itself is wrong, say so and explain why.

## Where it can stop

`aura check --stops` reports every operation that can stop the program with an error,
with values that cause it: overflow (`E301`), division by zero (`E302`), a NaN being ordered
(`E305`), an index out of range (`E306`), a missing key (`E307`), a conversion that fails
(`E308`). Nothing reported means it is proven that none can happen. It says nothing
about recursion that goes too deep, memory, or loops that never end.

For each report, decide which it is:

- The values can happen and the program should work: handle the case in the code
  (`if len(xs) == 0 { ... }`, `if k in m { ... }`, `if is_int(s) { ... }`).
- The caller should never send them: add a `requires`, and check the callers again.
- They can't happen: say why in the loop's `invariant` or the callee's `ensures`.

An overflow is reported wherever nothing limits the numbers. Fix it where the numbers come
from outside; in a small script, it is fine to leave it and say so. Don't add limits
that aren't true just to silence it.

## Mistakes to avoid

| Don't write | Write | Code |
|---|---|---|
| `print !done` | `print not done` | E102 |
| `x = 1` to create `x` | `let x = 1` or `var x = 1` | E201 |
| `let` for something you reassign | `var` | E207 |
| `if count { ... }` | `if count > 0 { ... }` | E205 |
| `"total: " + 3` | `"total: " + str(3)` | E203 |
| `int(line)` with any `line` | `if is_int(line) { int(line) } else { ... }` | E308 |
| `len(s)` with a String | `len(split(s, ""))` | E218 |
| `s.split(",")` | `split(s, ",")` | E101 |
| `print a, b` | `print str(a) + " " + str(b)` | E106 |
| `1 == "1"` | compare values of the same type | E204 |
| `let s = if c { 1 }` | `let s = if c { 1 } else { 0 }` | E211 |
| `if c { 1 } else { "one" }` | the same type in both branches | E210 |
| reading an outer variable in a function | pass it as a parameter | E201 |
| assigning to a parameter | `var copy = x`, then change `copy` | E208 |
| `half(3)` when `half` takes a `Float` | `half(3.0)` | E215 |
| `fn` inside a block or another function | declare it at the top level | E109 |
| `elif` | `else if` | E106 |
| `var xs = []` | `var xs: [Int] = []` | E217 |
| `for i in n` | `for i in 0..n` | E218 |
| `for k in m` | `for k in keys(m)` | E218 |
| `x in xs` with a list | a `for`, or `exists y in xs: y == x` in a contract | E218 |
| `var m: [String: Int] = []` | `var m: [String: Int] = [:]` | E217 |
| `{"a": 1}` | `["a": 1]` | E106 |
| `m[k] + 1` when `k` may be missing | `if k in m { m[k] + 1 } else { 1 }` | E307 |
| `[1.5: "a"]` | an `Int`, `String` or `Bool` key | E223 |
| `xs + 4` | `xs + [4]` | E203 |
| `xs.append(4)` | `xs = xs + [4]` | E101 |
| `xs[-1]` | `xs[len(xs) - 1]` | E306 |
| `x = 0` inside `for x in xs` | `xs[i] = 0` with `for i, x in xs` | E221 |
| `requires is_ok(x)` | the condition itself: `requires x > 0` | E401 |
| `requires 0 <= x <= 9` | `requires 0 <= x and x <= 9` | E204 |
| `{` on the line after `if`, `while` or `for` | `{` on the same line | E105 |

## Not in Aura yet

Slices, removing items from a list or keys from a map, ordering strings, files,
command arguments, `%`, function values, `match` and modules are planned but don't exist. Don't
invent them: if a task needs one, say so.

## Error codes

`E1xx` are syntax errors, `E2xx` type errors, `E3xx` runtime errors (also given by `--stops`) and
`E4xx` contract errors;
`E300` is a bug in Aura itself. Each code, with an example and its fix:
<https://github.com/SupernovaIa/aura/blob/main/docs/errors.md>.

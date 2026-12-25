---
name: aura
description: Write, check, run and format programs in Aura, a small statically typed language with Python/Ruby-flavored syntax (`.aura` files). Use when creating or editing `.aura` files, running the `aura` command, or fixing Aura errors (codes E101 to E410).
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
   too. See "Where it can stop, and loops that never end" below.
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
let rest = -1 % 7   # 6: what is left of `//`, only Ints; never negative if the divisor isn't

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

# New lists: a part (both ends written, the last one left out), in order, without one
let first = scores[0..2]
let ordered = sort(scores)  # Int, Float or String, from smallest to largest
scores = remove(scores, 0)  # by position

# `for`: each item, each position and item, or a range (the end is left out)
for score in scores { print score }
for i, score in scores { scores[i] = score * 2 }
for k in 0..3 { print k }

# Maps: `m[k]` stops the program if `k` isn't there, so ask first with `in`
var ages: [String: Int] = [:]  # an empty map is `[:]` and needs its type
ages["ada"] = 36               # adds the key, or changes its value
let age = if "bob" in ages { ages["bob"] } else { 0 }
if "bob" in ages { ages = remove(ages, "bob") }  # stops if the key isn't there
for name in sort(keys(ages)) { print name }

# Structs: a value with named fields. Making one takes every field, with its name
struct Expense {
  name: String
  amount: Int
}

var bread = Expense(name: "bread", amount: 3)
bread.amount = 4
var expenses = [bread, Expense(name: "milk", amount: 1)]
expenses[0].amount = 5                            # `bread` doesn't change
for e in sort(expenses, amount) { print e.name }  # in order of one field

# `Int?` is an Int or `nil`. Check it, and inside it is a plain Int
fn find(xs: [Int], x: Int) -> Int?
  ensures result == nil or 0 <= result and result < len(xs) and xs[result] == x
{
  for i, y in xs {
    if x == y { return i }
  }
  nil
}

let at = find([5, 7], 7)
if at != nil { print at + 1 }
var longest: String? = nil  # what starts with `nil` needs its type

# Text: `str` of anything; `int` and `float` of a String, asking first
print "total: " + str(count)
let n = if is_int("42") { int("42") } else { 0 }
let parts = split("a,b", ",")  # ["a", "b"]; split(s, "") gives the code points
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

# `sum`, in the same places. Counting is adding ones: `sum(1 for x in xs if x > 0)`
fn total_over(xs: [Int], least: Int) -> Int
  ensures result == sum(x for x in xs if x >= least)
{
  var total = 0
  for i, x in xs
    invariant total == sum(x for x in xs[0..i] if x >= least)
  {
    if x >= least { total = total + x }
  }
  total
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
- An expression goes on in the next line after an operator, before `and` or `or`, and
  anywhere inside parentheses. Not before a `+` or a `-` outside them.
- The types are `Int`, `Float`, `Bool`, `String`, `Nil`, lists (`[Int]`,
  `[[Int]]`), maps (`[String: Int]`) and your structs. Write them only on function signatures,
  on the fields of a struct and on empty lists and maps; everything else is inferred. `[]` and `[:]` need none where
  something else says it: as the result of a function, or next to the other branch of an `if`.
- Conditions and `and`, `or`, `not` take a `Bool`. `0`, `""` and `nil` are
  not false.
- Any type can have a `?`: `Int?`, `[Int]?`, `[Int?]`. Return an `Int?` when there may be nothing to
  give, never a `-1` or an empty text. It can't be used as an `Int` until it is checked:
  `if at != nil { ... }`, or `if at == nil { return ... }` and all that comes after, or the other side
  of an `and` or an `or`. A `requires at != nil` or an `assert` works too. There is nothing to unwrap.
- Only names and their fields can be checked (`at`, `answer.steps`): first give a name to the result of
  a call or to an item of a list. Assigning to it, there or later in the same loop, asks for another check.
  In a clause, items can be checked too: `xs[i] == nil or xs[i] > 0`.
- A value for when it is missing: `let n = if at == nil { 0 } else { at }`.
- `m[k]` gives a plain value and stops if `k` isn't there. A `var` with a `?` can be changed in place
  once it is checked: `if lot != nil { lot.price = 3 }`. An item with a `?` can't: copy it into a `var`,
  check it, change it and assign it back.
- `==` and `!=` take two values of the same type, or two numbers.
  `< <= > >=` take two numbers or two strings, ordered by Unicode number (`"Z" < "a"`).
- `+` adds numbers, or joins two strings or two lists. Nothing converts automatically:
  use `str(x)`, `int(x)` and `float(x)`.
- `int(s)` takes only digits with an optional `-`; `float(s)` also a point and an
  exponent. No spaces. `is_int(s)` is also false for a number that doesn't fit in 64 bits, and
  true for `"-0"` and `"007"`: to refuse them, ask also for `str(int(s)) == s`.
  `int` of a Float drops its decimals.
- `split` gives the empty parts too: `split("a  b", " ")` is `["a", "", "b"]`, and
  `split("", ",")` is `[""]`. Only `split("", "")` is empty.
- `input()` gives the same list every time, without the ends of line (`\n` or `\r\n`). With no
  input it is `[]`, and the end of the last line doesn't add an empty one. It can't ask and wait
  for an answer.
- Functions live at the top level only, in any order (a call may come before
  the declaration). A function sees its parameters and the other functions,
  never variables declared outside it. Parameters are immutable. Calls are
  positional, with no default values, and arguments must match exactly: an
  `Int` doesn't fit a `Float` parameter.
- Recursion stops with an error past 10,000 nested calls: go through long lists with a loop.
- Functions are not values: no lambdas, closures or passing functions
  around.
- An `if` without `else` is `nil`, and its value can't be used.
- An inner block may reuse an outer name; the same block can't declare a
  name twice.
- List positions start at 0; a negative index is an error. There are no
  methods: add with `xs = xs + [v]`, change with `xs[i] = v`, remove with
  `xs = remove(xs, i)`. `len` works on lists and maps, not on strings.
- `sort`, `remove` and `xs[a..b]` give a new value and change nothing. A slice out of the list
  is an error (it never gives fewer items), and `xs[a..a]` is empty. A slice can't be assigned.
- `m[a][b] = v`, `grid[i][j] = v`, `e.name = v` and `xs[i].items[j] = v` change what is inside.
- A `struct` is declared at the top level, one field per line, before or after its use. It is a
  value, like a list. It has no default values, methods or constructor: write a function that
  gives one. It can't contain itself, not even in a list: keep them all in one list and use
  positions. `==` works, `<` doesn't, and it can't be the key of a map.
- Use a struct when values go together: for what a function gives when it has two things to say, or
  instead of several lists with the same positions.
- `sort(es, amount)` sorts structs by one field, an `Int`, `Float` or `String`. Those with the same
  value keep their order, so to sort by age and then by name inside each age:
  `sort(sort(ps, name), age)`. The field is written as it is, never in quotes or in a variable.
- To sort a number from largest to smallest, give the struct a field with the number negated
  and sort by it. Going through the result from its end also reverses those with the same value.
- A map key is an `Int`, a `String` or a `Bool`. Keys keep the order they were
  added in. `keys(m)` is a list, and the only way to go through a map; for another order,
  `sort(keys(m))`. `in` works on maps, not on lists.
- A `for` reads its list once, at the start. Its names can't be assigned.
- `print expr` is the only output. To put several things on a line, join them:
  `print name + ": " + str(n)`.
- Strings have no index. For a character or a length, go through `split(s, "")`.
- Inside a string, a quote is `\"`, a new line `\n`, a tab `\t` and a backslash `\\`. There are no others.
- `return if c { a } else { b }` works: an `if` can go wherever a value goes.

## Contracts

- Every `requires` goes before the first `ensures`, one clause per line.
  Several clauses must all hold. They are proven before the program runs, for
  every input.
- A clause, like a loop `invariant`, is a `Bool` formula: values, names,
  arithmetic, comparisons, `and`, `or`, `not`, `in`, lists, maps, structs and their fields, `forall`,
  `exists`, `sum`, and Aura's own functions (`len`, `keys`, `sort`, `is_int`, `split`...) except
  `input`.
  No other calls, `if` or blocks. For "if a then b", write `not a or b`.
- A condition you need in several clauses goes in a `predicate`, at the top level: one condition,
  with no `-> Bool`, that sees only its parameters and can use other predicates but not itself. It works only in
  contracts, invariants and asserts, never in ordinary code:

```aura
predicate ordered(xs: [Int]) {
  forall i in 0..len(xs): forall j in i..len(xs): xs[i] <= xs[j]
}

fn first_half(xs: [Int]) -> [Int]
  requires ordered(xs)
  ensures ordered(result)
{
  xs[0..len(xs) // 2]
}
```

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
- About a `T?`, say both cases: `ensures result == nil or result < len(xs)` and, if `nil` means
  something, that too: `ensures result != nil or forall y in xs: y != x`.
- An index inside a clause must be in range, and a key must be in its map, for
  the clause to hold: `requires k in m` before `m[k]`, or
  `not (k in m) or m[k] > 0`.
- When a function adds up, counts, moves or shares out amounts, promise it with a `sum`:
  `ensures sum(l.units for l in result) == sum(l.units for l in lots) - qty`. "It isn't negative" or "it is at
  least each one" lets wrong totals through. In the invariant, say the sum so far (over `xs[0..i]`), or how the
  whole one has changed. It adds only `Int`s, and takes one `for` and one `if`.
- About a map, write clauses over its keys: `forall k in keys(m): m[k] >= 0`. When
  a loop fills one, say that the keys so far are in it (`forall j in 0..i: xs[j] in m`)
  and what is true of every key in it.
- About `sort(xs)`, the solver knows that it is in order and that it has the items of `xs`, each
  one as many times. So `ensures result == sort(xs)` says all of it.
- A loop that only has `e.amount = ...` for a struct `e` forgets that field, not the others. With a
  list it forgets everything: after `es[i].amount = ...`, say in the invariant what stays, such as
  `forall k in 0..len(es): es[k].name == old[k].name`.
- When the solver gives up (`E408`), the error names the loops and calls that the clause depends
  on. First check that their `invariant` and `ensures` say enough: an `assert` can't prove what
  they leave out.
- `assert clause` is proven where it stands and can be used afterwards: a step that helps the
  solver. The same clause, written the same way, holds in the rest of the block until something in it changes.
- `exists` is the hardest for the solver. If it gives up on one, say where the item is
  (`xs[at] == x`) instead of that it is somewhere.
- About the number in a text, the solver knows what its characters say: with 6 of them it is under
  1000000, without a `-` it isn't negative, and up to 18 digits always are an `Int`. For anything else,
  check the number with an `if`.
- When items move by a distance that isn't fixed, give it a name and say where each one is now
  before asking for more: `let shift = first + 1 - next`, and then
  `assert forall k in next..len(old): new[k + shift] == old[k]`.
- When every item moves one place, say it from the side that you will read later, or from
  both: `out[k + 1] == xs[k]` and `out[k] == xs[k - 1]`. Building the list with slices needs
  no loop:

```aura
fn insert(xs: [Int], at: Int, x: Int) -> [Int]
  requires 0 <= at and at <= len(xs)
  ensures len(result) == len(xs) + 1 and result[at] == x
  ensures forall k in 0..at: result[k] == xs[k]
  ensures forall k in at..len(xs): result[k + 1] == xs[k]
{
  xs[0..at] + [x] + xs[at..len(xs)]
}
```

An error comes with values that break the clause. First ask whether they can
really happen:

- They can: it is a bug. `E403` is fixed in the caller, `E404` in the body,
  `E406` in the loop, `E407` in the code before the `assert`.
- They can't: a fact is missing. Strengthen the loop's `invariant` or the
  callee's `ensures`, never the clause that failed.

- Never weaken or delete a contract to make a program pass. If you think the
  contract itself is wrong, say so and explain why.

## Where to put what the program promises

- Nothing proves what is printed, and an `invariant` isn't a promise: it only says how a loop works, and whoever
  changes the loop can change it. So a loop that reads the input, or a function that prints, decides nothing. A
  function with contracts does the work of one line and returns the new state and what to print, and the
  loop prints it as it comes, with no `if`:

```aura
struct Step {
  money: Int
  line: String
}

# Attends one line: an amount to put in, or to take out if it is negative.
fn attend(money: Int, line: String) -> Step
  requires money >= 0
  ensures result.money >= 0
  ensures result.money == money or result.line == str(result.money)
{
  if not is_int(line) { return Step(money: money, line: "UNKNOWN") }
  let left = money + int(line)
  if left < 0 { return Step(money: money, line: "REFUSED") }
  Step(money: left, line: str(left))
}

var money = 0
for line in input()
  invariant money >= 0
{
  let step = attend(money, line)
  money = step.money
  print step.line
}
```

- A rule that is always true of the state is a `predicate`, in the `requires` and the `ensures` of that function.
- Promise what is printed too: that there is a line for each item (`len(result.lines) == len(items)`), and
  what each one says. Returning a struct for each line, with its numbers, makes that easier than a `String`.
- When a result comes from several steps that the `ensures` can't work out again, return the steps too, in the
  same struct: with the share of each month next to the total, it can say that each share is right and that
  the total is their `sum`.

## Where it can stop, and loops that never end

`aura check --stops` reports every operation that can stop the program with an error,
with values that cause it: overflow (`E301`), division by zero (`E302`), a NaN being ordered
(`E305`), an index out of range (`E306`), a missing key (`E307`), a conversion that fails
(`E308`). It also reports every `while` that it can't prove to end (`E411`). Nothing reported means it is
proven that none of this can happen. It says nothing about recursion that goes too deep, or memory.

For each report, decide which it is:

- The values can happen and the program should work: handle the case in the code
  (`if len(xs) == 0 { ... }`, `if k in m { ... }`, `if is_int(s) { ... }`).
- The caller should never send them: add a `requires`, and check the callers again.
- They can't happen: say why in the loop's `invariant` or the callee's `ensures`.

An overflow is reported wherever nothing limits the numbers. Fix it where the numbers come
from outside; in a small script, it is fine to leave it and say so. The same goes for a report about
input that you were promised won't come, such as a line with fewer parts. Don't add limits
that aren't true just to silence it.

A `while` ends if some number goes down every turn and can't go below zero. Aura finds it alone in most loops, such as
`len(xs) - i` in `while i < len(xs)`. For each `E411`, in this order:

- Is there a turn that doesn't move on? The hint says on which line it ends. It is often a `continue` before
  `i = i + 1`.
- Does something else limit it? Say it in an `invariant` with a comparison of `Int`s, not inside a predicate:
  `invariant steps <= 1000`, `invariant i >= 0`. If what changes comes from a function, its `ensures` has to say
  how: `ensures result > at`.
- Does it follow links (a parent, the next node, a queue that grows)? Data with a cycle hangs it. Use a `for` with a
  limit that is always enough, and `break` when it is done:

```aura
fn chain(parents: [String: String], name: String) -> [String] {
  var out = [name]
  var at = name
  for _ in 0..len(parents) {
    if not (at in parents) { break }
    at = parents[at]
    out = out + [at]
  }
  out
}
```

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
| `s.split(",")` | `split(s, ",")` | E104 |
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
| `var best = nil` | `var best: Int? = nil` | E209 |
| `xs[find(xs, 7)]` when `find` gives an `Int?` | `let at = find(xs, 7)`, and then `if at != nil { ... }` | E227 |
| `at!`, `at?.x`, `at ?? 0` | `if at != nil { ... }`, `if at == nil { 0 } else { at }` | E102, E106 |
| `[1, nil]` with no type | `let xs: [Int?] = [1, nil]` | E220 |
| `for i in n` | `for i in 0..n` | E218 |
| `for k in m` | `for k in keys(m)` | E218 |
| `x in xs` with a list | a `for`, or `exists y in xs: y == x` in a contract | E218 |
| `var m: [String: Int] = []` | `var m: [String: Int] = [:]` | E217 |
| `{"a": 1}` | `["a": 1]` | E106 |
| `m[k] + 1` when `k` may be missing | `if k in m { m[k] + 1 } else { 1 }` | E307 |
| `[1.5: "a"]` | an `Int`, `String` or `Bool` key | E223 |
| `xs + 4` | `xs + [4]` | E203 |
| `xs.append(4)` | `xs = xs + [4]` | E104 |
| `xs[-1]` | `xs[len(xs) - 1]` | E306 |
| `xs[1..]` | `xs[1..len(xs)]` | E104 |
| `remove(xs, item)` | `remove(xs, i)`, with its position | E219 |
| `remove(m, k)` when `k` may be missing | `if k in m { m = remove(m, k) }` | E307 |
| `sort(m)` with a map | `sort(keys(m))` | E215 |
| `7.5 % 2` | `%` takes two `Int`s | E203 |
| `x = 0` inside `for x in xs` | `xs[i] = 0` with `for i, x in xs` | E221 |
| `Expense("bread", 3)` or `Expense{...}` | `Expense(name: "bread", amount: 3)` | E225, E106 |
| `class` or `record` | `struct` | E106 |
| `sort(es, "amount")` | `sort(es, amount)` | E214 |
| `sort(es)` with structs | `sort(es, amount)`, by one field | E215 |
| `requires is_ok(x)` with a `fn` | a predicate: `predicate is_ok(x: Int) { x > 0 }` | E401 |
| `if is_ok(x) { ... }` with a predicate | the condition itself: `if x > 0 { ... }` | E409 |
| `sum(xs)` or `len(x for x in xs)` in a contract | `sum(x for x in xs)`, `sum(1 for x in xs)` | E212, E104 |
| `let t = sum(x for x in xs)` | a `for` that adds them, and the `sum` in the `ensures` | E409 |
| `while at != nil { at = parents[at] }` | a `for` with a limit and a `break` | E411 |
| `requires 0 <= x <= 9` | `requires 0 <= x and x <= 9` | E204 |
| `{` on the line after `if`, `while` or `for` | `{` on the same line | E105 |

## Not in Aura yet

Sorting from largest to smallest, upper and lower case, files, command arguments, function
values, methods, types with several shapes, `match` and modules don't exist. Don't invent them: if
a task needs one, say so.

## Error codes

`E1xx` are syntax errors, `E2xx` type errors, `E3xx` runtime errors (also given by `--stops`) and
`E4xx` contract errors;
`E300` is a bug in Aura itself. Each code, with an example and its fix:
<https://github.com/SupernovaIa/aura/blob/main/docs/errors.md>.

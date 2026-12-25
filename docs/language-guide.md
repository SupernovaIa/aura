# Language Guide

A tour of everything Aura can do today. Aura's syntax is inspired by Python and
Ruby: no semicolons, newlines separate statements, and `#` starts a comment.

## Running code

```sh
aura run program.aura          # check and prove, then run
aura run --vm program.aura     # the same, without machine code: slower
aura check program.aura        # the same, without running
aura check --json program.aura # errors as JSON, for tools and agents
aura check --stops program.aura # also report where it can stop with an error, or never end
aura fmt program.aura          # format in place (--check only reports)
aura                           # start the REPL
```

From the repository, put `cargo run --` in front of `aura`'s arguments
(`cargo run -- run program.aura`).

Errors give a code, the place and the line, and often a hint:

```
error[E207]: Cannot assign to 'total': it was declared with `let`
 --> program.aura:2:1
  |
2 | total = 5
  | ^^^^^^^^^
  = help: declare it with `var` to make it mutable
```

Every code is explained, with an example, in [errors.md](errors.md).

In the REPL, type one item per line; a block left open with `{` keeps reading
lines until its braces close. The value of a bare expression is echoed back.
Press `Ctrl-D` to exit.

## Types are checked before running

Every value has a type, and Aura checks all of them before a program starts.
If anything doesn't fit, nothing runs and you get every type error at once.
You only write types on function signatures and the fields of a struct (and on an empty list or map); everywhere
else Aura works them out (`let pi = 3.14159` is a `Float`).

```aura error
let x = 1 + "a"  # error: Cannot add Int and String
let y = not 3    # error: The operand of `not` must be a Bool, found an Int
```

This also covers code that never runs, like the branch of an `if false`.
Errors that depend on values (dividing by zero, `Int` overflow) still
happen while running.

## Comments

Comments start with `#` and run to the end of the line.

```aura
# This is a comment
print "hi"  # trailing comments work too
```

## Values

Aura has these kinds of value:

| Type    | Examples                    |
|---------|-----------------------------|
| Int     | `42`, `-7`, `1000`          |
| Float   | `3.14`, `1e3`, `2.0`        |
| String  | `"hello"`, `"line\nbreak"`  |
| Boolean | `true`, `false`             |
| Nil     | `nil`                       |
| List    | `[1, 2, 3]`, `[]`           |
| Map     | `["ada": 36]`, `[:]`        |
| Struct  | `Point(x: 1, y: 2)`         |

Any of them can also be missing, if its type says so with a `?`. See
[Values that may be missing](#values-that-may-be-missing).

Numbers come in two types: `Int` (signed 64-bit) and `Float` (64-bit). A number
literal is an `Int` unless it has a `.` or an exponent, in which case it is a
`Float` (`42` is an Int; `42.0` and `1e3` are Floats). Strings support the
escapes `\n`, `\t`, `\"`, and `\\`.

## Variables

Declare a binding with `let` (immutable) or `var` (mutable). Only a `var` can
be reassigned with `=`, and it keeps the type of its first value.

```aura
let name = "Aura"  # immutable
var count = 10     # mutable
count = count + 1  # ok
```

These are errors: reassigning a `let`, assigning to a name that was
never declared, giving a `var` a value of another type, and declaring the
same name twice in the same block.

## Arithmetic

The usual operators, with standard precedence, plus parentheses for grouping:

```aura
print 2 + 3 * 4    # 14
print (2 + 3) * 4  # 20
print -5 + 2       # -3
```

Arithmetic between two `Int`s produces an `Int`. If either operand is a `Float`,
the `Int` is promoted and the result is a `Float`:

```aura
print 2 + 3    # 5     (Int)
print 2 + 3.0  # 5.0   (Float)
```

There are two division operators:

```aura
print 10 / 4    # 2.5   -> / is always true division (Float)
print 10 // 4   # 2     -> // is floor division (Int here)
print 7.0 // 2  # 3.0   -> // on Floats floors to a Float
```

`%` is what is left of `//`, between two `Int`s. It has the sign of the divisor, so with a
positive one it is never negative:

```aura
print 17 % 5  # 2
print -1 % 7  # 6
```

An expression can go on in the next line after an operator, before an `and` or an `or`,
and anywhere inside parentheses. `aura fmt` breaks the ones that don't fit in a line.

Dividing by zero is a runtime error, and `Int` overflow is a runtime error too
(rather than wrapping silently).

## Strings

The `+` operator concatenates strings:

```aura
let greeting = "Hello" + ", " + "world"
print greeting  # Hello, world
```

`+` requires both operands to be the same kind (two numbers, two strings or two
lists of one type); mixing them is an error. `str` turns any value into text:

```aura
let total = 3
print "Total: " + str(total)  # Total: 3
```

`int` and `float` go the other way. A String that isn't a number stops the
program, so ask first with `is_int` or `is_float`:

```aura
let answer = "42"
if is_int(answer) { print int(answer) + 1 }  # 43
print float("2.5")                           # 2.5
print int(2.9)                               # 2: without its decimals
print float(3)                               # 3.0
```

`split` gives the parts of a String as a [list](#lists), and `join` puts them
together. With an empty separator, `split` gives the characters:

```aura
print split("a,b,c", ",")        # ["a", "b", "c"]
print join(["2026", "12"], "-")  # 2026-12
print split("aura", "")          # ["a", "u", "r", "a"]
print len(split("aura", ""))     # 4
```

To build a long String in a loop, add its parts to a list and `join` them at the
end: adding to a String copies it each time.

## Comparisons and booleans

Comparison operators return a boolean:

```aura
print 10 > 3      # true
print 5 <= 5      # true
print 2 + 2 == 4  # true
print "a" != "b"  # true
```

`==` and `!=` compare two values of the same type, or two numbers
(`1 == 1.0` is true). Comparing different types, like `1 == "a"`, is an error,
since the answer would always be `false`. `< <= > >=` take two numbers or two
strings. Strings are ordered character by character, by their Unicode number:
capitals go before small letters, and `"é"` after `"z"`.

```aura
print "apple" < "pear"   # true
print "Zebra" < "apple"  # true
```

The logical operators are words: `and`, `or` and `not`. They take `Bool`
values only (there is no truthiness: `not 0` is an error), and `and` / `or`
short-circuit, so the right side only runs when it is needed.

```aura
print not false              # true
print 1 < 2 and 2 < 3        # true
print false and 1 // 0 == 0  # false, the division never runs
print not 1 == 2             # true: `not` applies to the whole comparison
```

## Printing

`print` evaluates an expression and writes it to standard output, followed by a
newline.

```aura
let pi = 3.14159
let r = 2.0
print "Area:"
print pi * r * r
```

## Blocks

Braces make a block. A block is a scope: bindings declared inside end at the
closing brace, and an inner block may declare a name that already exists
outside, hiding it until the block ends. A block evaluates to its last item.

```aura
let y = {
  let t = 4
  t * 2
}
print y  # 8
```

## if / else

No parentheses around the condition, and the braces are always required.
The condition must be a `Bool`.

```aura
let x = -3
if x > 0 { print "positive" } else if x < 0 { print "negative" } else { print "zero" }
```

`if` is an expression, so it can produce a value:

```aura
let a = 3
let b = 7
let larger = if a > b { a } else { b }
```

An `if` without `else` evaluates to `nil`, and its value can't be used:

```aura error
let a = 5
let sign = if a > 0 { 1 }  # error: this `if` has no `else`
```

## while

`while` repeats its block while the condition, a `Bool`, is true. `break`
leaves the innermost loop and `continue` jumps to its next turn. A loop
evaluates to `nil`. There is no `loop` keyword: write `while true`.

```aura
var i = 0
while true {
  i = i + 1
  if i == 2 { continue }
  if i > 4 { break }
  print i  # 1, 3, 4
}
```

A loop can state an **invariant**: something true every time the loop
reaches its condition. It goes between the condition and the block, one line
for each, and is
proven before running, like the contracts below.

```aura
let n = 3
var k = 0
while k < n
  invariant 0 <= k
  invariant k <= n
{
  k = k + 1
}
```

## Lists

A list holds items of one type, in order. `[Int]` is the type of a list of
`Int`s. Positions start at 0, and `len` says how many items there are.

```aura
var primes = [2, 3, 5]
print primes[0]         # 2
print len(primes)       # 3
primes[0] = 1           # change an item
primes = primes + [7]   # add one at the end
print primes            # [1, 3, 5, 7]
print primes == [1, 3]  # false
```

An empty list doesn't show its type. When nothing else says it, write it in the
declaration:

```aura
var names: [String] = []
names = names + ["Ada"]
```

Lists are values, like numbers: a copy is independent, and a function can't
change the caller's list. Copying is cheap, since the items are only copied
when one of the two changes.

```aura
var a = [1, 2, 3]
let b = a
a[0] = 9
print b  # [1, 2, 3]
```

`xs[a..b]` is the list of the items from position `a` up to `b`, which is left out.
Both ends are always written. `remove(xs, i)` is the list without the item at
position `i`:

```aura
let xs = [10, 20, 30, 40]
print xs[1..3]        # [20, 30]
print xs[1..len(xs)]  # [20, 30, 40]
print remove(xs, 0)   # [20, 30, 40]
```

`sort` gives the items from smallest to largest. It takes a list of `Int`s, of
`Float`s or of `String`s:

```aura
print sort([3, 1, 2])               # [1, 2, 3]
print sort(["pear", "fig", "fig"])  # ["fig", "fig", "pear"]
```

None of them changes the list: they give another one. To change a variable, assign
it: `xs = sort(xs)`.

A list can hold lists, as in `[[1, 2], [3, 4]]`, and `grid[1][0] = 5` changes
an item inside. An index below 0 or past the end is a runtime error, and so is a
slice that goes out of the list.

## Maps

A map holds a value for each key. `[String: Int]` is the type of a map from
`String`s to `Int`s.

```aura
var ages = ["ada": 36, "alan": 41]
print ages["ada"]    # 36
ages["ada"] = 37     # change a value
ages["grace"] = 85   # add a key
print "bob" in ages  # false
print len(ages)      # 3
print keys(ages)     # ["ada", "alan", "grace"]
```

Reading a key that isn't there stops the program. Ask first with `in`:

```aura
let ages = ["ada": 36]
let name = "bob"
let age = if name in ages { ages[name] } else { 0 }
```

`remove(m, k)` is the map without the key `k`. That key also has to be there:

```aura
var stock = ["pears": 0, "figs": 4]
if "pears" in stock { stock = remove(stock, "pears") }
print stock  # ["figs": 4]
```

To go through a map, go through its keys. They keep the order they were added
in:

```aura
var counts: [String: Int] = [:]  # an empty map needs its type
for word in ["to", "be", "or", "not", "to", "be"] {
  counts[word] = if word in counts { counts[word] + 1 } else { 1 }
}
for word in keys(counts) {
  print word
  print counts[word]
}
```

A key is an `Int`, a `String` or a `Bool`; a value, anything but `nil`, also a
list or another map. Like lists, maps are values: a copy is independent. Two
maps are equal when they have the same keys with the same values, in any order.

## Structs

A struct is a type of your own: a value with named fields, each one with its type.

```aura
struct Expense {
  name: String
  amount: Int
}

var bread = Expense(name: "bread", amount: 3)
print bread.amount  # 3
bread.amount = 4
print bread  # Expense(name: "bread", amount: 4)
```

Making one takes every field, with its name, in any order. There are no default values. If you
write the same ones often, make a function that gives a struct.

Structs are values, like lists: a copy is independent, and two are equal if all their fields are.
They can be in lists, in maps and in other structs, and `=` changes what is inside:

```aura
struct Point {
  x: Int
  y: Int
}

struct Line {
  color: String
  points: [Point]
}

var line = Line(color: "red", points: [Point(x: 0, y: 0), Point(x: 5, y: 2)])
line.points[1].y = 3
line.points = line.points + [Point(x: 9, y: 9)]
print line.points[1]  # Point(x: 5, y: 3)
```

`sort` puts a list of structs in order of one field, an `Int`, a `Float` or a `String`. Its second
argument is the name of the field, as it is. Those with the same value keep the order they had:

```aura
struct Person {
  name: String
  age: Int
}

let people = [
  Person(name: "Bo", age: 30),
  Person(name: "Ada", age: 36),
  Person(name: "Al", age: 30),
]
for p in sort(people, age) { print p.name }              # Bo, Al, Ada
for p in sort(sort(people, name), age) { print p.name }  # Al, Bo, Ada
```

A struct is declared at the top level, before or after its use. It has no methods and no order of its own,
it can't be the key of a map, and it can't contain itself, not even inside a list.

## Values that may be missing

An `Int?` is an `Int`, or `nil` when there is none. Any type can have a `?`:

```aura
fn find(names: [String], name: String) -> Int? {
  for i, other in names {
    if other == name { return i }
  }
  nil
}

let names = ["ada", "alan", "grace"]
let at = find(names, "alan")
if at != nil {
  print "after " + names[at - 1]  # after ada
}
print find(names, "bob")  # nil
```

It can't be used as an `Int` until you check that it is there: `names[find(names, "bob")]` is an error
before the program runs. Once checked, it is an `Int`, with nothing to take out of it. This also
checks it:

```aura
fn total(price: Int, discount: Int?, extra: Int?) -> Int {
  if discount == nil { return price }  # after this, `discount` is there
  if extra != nil and extra > 10 { return price - 10 }
  let more = if extra == nil { 0 } else { extra }
  price - discount - more
}

print total(100, 20, nil)  # 80
```

It works with names and with fields, such as `answer.steps`. Give a name to anything else, like the
result of a call or an item of a list. Assigning to a `var` starts again: after `x = nil` it
isn't there, and after `x = 3` it is.

An `Int` fits wherever there is an `Int?`. Write the type when something starts with `nil`, because
nothing else says what it can hold later:

```aura
var longest: String? = nil
var steps: [Int?] = [3, nil, 5]
steps[0] = nil

struct Answer {
  steps: Int?
  notes: [String]?
}

var answer = Answer(steps: nil, notes: ["slow"])
answer.steps = 4
print answer  # Answer(steps: 4, notes: ["slow"])
```

What is inside can be changed in place once it is checked:

```aura
struct Lot {
  price: Int
}

fn raise(lot: Lot?) -> Lot? {
  var new = lot
  if new != nil { new.price = new.price + 1 }
  new
}

print raise(Lot(price: 3))  # Lot(price: 4)
```

In a contract, where there is no `if`, say both cases: `result == nil or result > 0`. There an item needs
no name: `forall i in 0..len(xs): xs[i] == nil or xs[i] > 0`.

Two of them can be compared, and `nil` is only equal to `nil`. `str` needs a value that is there.

## Input

`input()` gives the lines of the standard input, as a list of `String`s. With no input the list
is empty:

```aura
var sum = 0
for line in input() {
  if is_int(line) { sum = sum + int(line) }
}
print sum
```

Run it with `aura run sum.aura < numbers.txt`. It reads all the lines at once, and
calling it again gives the same ones, so it can't hold a conversation. It doesn't
work in the REPL.

## for

`for` goes through a list, or through a range of `Int`s that stops before its
end. With two names, the first one is the position.

```aura
let words = ["zero", "one", "two"]
for word in words { print word }
for i, word in words {
  if i > 0 { print word }
}
for i in 0..3 { print i }  # 0, 1, 2
```

`break`, `continue` and `invariant` work as in `while`. The list is read once,
at the start: changing it inside doesn't change the loop. The names of a `for`
can't be assigned.

## Functions

Declare a function with `fn`, a type on every parameter and, after `->`, the
type it returns. The result is the body's last expression; `return` leaves
early.

```aura
fn clamp(x: Int, lo: Int, hi: Int) -> Int {
  if x < lo { return lo }
  if x > hi { hi } else { x }
}

print clamp(42, 0, 10)  # 10
```

A function that returns nothing omits `-> Type`:

```aura
fn greet(name: String) {
  print "Hello, " + name
}
```

The types you can write are `Int`, `Float`, `Bool`, `String`, `Nil`, lists,
like `[Int]`, maps, like `[String: Int]`, and your [structs](#structs). The rules:

- Functions are declared at the top level only, and can be called before
  their declaration, so two functions can call each other.
- A function sees only its parameters and the other functions, never
  variables declared outside it.
- Parameters are immutable; copy one into a `var` to change it.
- Calls are positional: `name(a, b)`. The number of arguments and their
  types must match the signature, and the result must match the return type.
  There is no promotion here: an `Int` passed for a `Float` is an error.
- Functions are not values: they can't be stored in a variable or passed to
  another function.
- Recursion works; more than 10,000 nested calls is an error.

Signatures and calls may span several lines, with a trailing comma:

```aura
fn add3(a: Int, b: Int, c: Int) -> Int {
  a + b + c
}
```

## Contracts

A function can say what it **requires** from its caller and what it
**ensures** about its result. Clauses go between the signature and the body,
and in an `ensures`, `result` is the returned value.

```aura
fn mid(lo: Int, hi: Int) -> Int
  requires 0 <= lo and lo <= hi
  ensures lo <= result and result <= hi
{
  lo + (hi - lo) // 2
}

print mid(10, 20)  # 15
```

Aura **proves** contracts before the program runs, for every possible input.
If one can't be proven, nothing runs, and the error shows values that break
it:

```
error[E403]: This call can break `requires 0 <= lo and lo <= hi` of 'mid' (lo = 9, hi = 3)
```

Proving needs [Z3](https://github.com/Z3Prover/z3) installed (`brew install
z3`, `apt install z3`); a program without contracts runs without it. The REPL
doesn't prove anything: it checks contracts as it runs.

- Several clauses of each kind are fine, and all must hold. Every `requires`
  goes before the first `ensures`.
- A clause is a `Bool` made of values, names, arithmetic, comparisons, `and`,
  `or`, `not`, `in`, lists, maps, structs, `forall`, `exists` and `sum` (below), predicates
  (below), and the functions that Aura brings, except `input`. It can't call other
  functions or contain `if`, `while` or blocks.
  Loop invariants follow the same rule.
- It sees only the parameters and, in an `ensures`, `result`.
- Integers in a contract are exact: `a + b <= max` never overflows.
- A function that never returns never breaks its `ensures`.

Each function is proven on its own. A call is seen only through the
function's contract, and a loop only through its invariant. So a function
that others rely on needs an `ensures`, and a loop needs an invariant that
says enough about the variables it changes:

```aura
fn sum_to(n: Int) -> Int
  requires n >= 0
  ensures result == n * (n + 1) // 2
{
  var i = 0
  var total = 0
  while i < n
    invariant i <= n
    invariant total == i * (i + 1) // 2
  {
    i = i + 1
    total = total + i
  }
  total
}
```

When the loop ends, `i < n` is false and `i <= n` is true, so `i` is `n`, and
the invariant about `total` becomes the `ensures`.

`assert` states something that must be true at that point. It is proven too,
and helps the solver with a step in between:

```aura
fn f(x: Int) -> Int
  requires x > 2
  ensures result > 4
{
  let y = x * x
  assert y > 8
  y - 4
}
```

`forall` and `exists` talk about every item of a list, or about some item. They
go through the same things as a `for`, and work only in contracts, invariants
and asserts:

```aura
fn max(xs: [Int]) -> Int
  requires len(xs) > 0
  ensures forall x in xs: x <= result
  ensures exists x in xs: x == result
{
  var best = xs[0]
  for i, x in xs
    invariant forall k in 0..i: xs[k] <= best
    invariant exists y in xs: y == best
  {
    if x > best { best = x }
  }
  best
}

print max([3, 9, 2])  # 9
```

A **predicate** gives a name to a condition, to use it in several contracts:

```aura
predicate ordered(xs: [Int]) {
  forall i in 0..len(xs): forall j in i..len(xs): xs[i] <= xs[j]
}

fn smallest(xs: [Int]) -> Int
  requires ordered(xs) and len(xs) > 0
  ensures forall x in xs: result <= x
{
  xs[0]
}

print smallest([2, 3, 5])  # 2
```

It means the same as its condition written there. It holds only one, so join several with
`and`; it sees only its parameters, and it can use other predicates but not itself. Like `forall`, it
works only in contracts, invariants and asserts. An error shows what it means next to the
clause that fails.

A long clause can break before `and` and `or`, and after the `:` of a `forall`. `aura fmt`
does it when it doesn't fit in a line:

```aura
fn insert(xs: [Int], at: Int, x: Int) -> [Int]
  requires 0 <= at and at <= len(xs)
  ensures len(result) == len(xs) + 1 and result[at] == x
  ensures forall i in 0..len(xs):
    i < at and result[i] == xs[i] or i >= at and result[i + 1] == xs[i]
{
  xs[0..at] + [x] + xs[at..len(xs)]
}
```

`sum` adds up something of every item, or only of some. It is what promises that nothing is lost, or
that a total is the right one. To count, add ones:

```aura
struct Lot {
  item: String
  units: Int
}

fn stock(lots: [Lot], item: String) -> Int
  ensures result == sum(lot.units for lot in lots if lot.item == item)
{
  var units = 0
  for i, lot in lots
    invariant units == sum(lot.units for lot in lots[0..i] if lot.item == item)
  {
    if lot.item == item { units = units + lot.units }
  }
  units
}

fn arrive(lots: [Lot], lot: Lot) -> [Lot]
  ensures sum(l.units for l in result) == sum(l.units for l in lots) + lot.units
  ensures sum(1 for l in result if l.item == lot.item) > 0
{
  lots + [lot]
}

print stock(arrive([], Lot(item: "tea", units: 5)), "tea")  # 5
```

After `for` it takes the same as a `for` or a `forall`: `x in xs`, `i, x in xs` or `i in 0..n`. What it adds is
an `Int`: not a `Float`, whose sum depends on the order. In the invariant of a loop, the sum so
far goes over `xs[0..i]`. Like `forall`, it works only in contracts, invariants and asserts;
elsewhere, `sum` is a name like any other.

About `sort(xs)`, a clause can rely on this: it is in order, and it has the items of `xs`, each
one as many times.

In the invariant of a `for`, the position `i` means "the items before `i` are
done". When the loop ends, `i` is `len(xs)`, so what was true of the items
before `i` is true of all of them. The item itself, `x`, isn't available there.

With a map, talk about its keys. `m[k]` in a clause needs `k` to be there, so
say that first:

```aura
fn take(stock: [String: Int], item: String) -> [String: Int]
  requires item in stock and stock[item] > 0
  ensures keys(result) == keys(stock)
  ensures forall k in keys(stock): k == item or result[k] == stock[k]
{
  var left = stock
  left[item] = left[item] - 1
  left
}
```

The fields of a struct are used as in the code. If a loop only changes some fields, the others are
still known after it, with no invariant:

```aura
struct Account {
  owner: String
  money: Int
}

fn save(account: Account, months: Int) -> Account
  requires account.money >= 0
  ensures result.owner == account.owner
  ensures result.money >= 0
{
  var new = account
  for month in 0..months
    invariant new.money >= 0
  {
    new.money = new.money + 10
  }
  new
}
```

That works with a variable that holds a struct. With a list of structs, `accounts[i].money = 0` in a loop
forgets the whole list, and the invariant has to say what stays.

The functions about text also work in a clause:

```aura
fn double(s: String) -> Int
  requires is_int(s)
  ensures result == int(s) * 2
{
  int(s) * 2
}
```

The solver knows little about them: that `int(str(n))` is `n`, that joining undoes
splitting, that `split` gives at least one part (with an empty separator, one for each
character), and the result when the arguments
are written in the program. It also knows what the characters of a text say of its number:

```aura
fn price(s: String) -> Int?
  ensures result == nil or 0 <= result and result <= 999999
{
  if not is_int(s) { return nil }
  let characters = split(s, "")
  if characters[0] == "-" or len(characters) > 6 { return nil }
  int(s)
}

print price("250")  # 250
```

The texts of a counterexample are real: `int` and `split` give for them what the error says. If the
solver only finds cases that no text gives, the error is `E408`. Then check the result with an `if`, and
it is known from there on.

### Where to put them

Nothing proves what a program prints, and a loop's `invariant` isn't a promise: it says how the loop works, and
whoever changes the loop can change it too. So it is better if the loop that reads the input decides
nothing. A function does the work of each line and returns what to print:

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

When the result comes from several steps that a clause can't work out again, the function can return the steps too, and
its `ensures` can talk about them.

See [what Aura guarantees](guarantees.md), and what it doesn't.

## Where a program can stop

A contract says what is true when a function returns. It may not get there: a sum can
overflow, a divisor can be zero, an index can be out of range. `aura check --stops`
looks for every place where that can happen:

```aura
fn average(xs: [Int]) -> Float {
  var total = 0
  for x in xs { total = total + x }
  total / len(xs)
}

print average([3, 4])
```

```
error[E302]: `total / len(xs)` can divide by zero (len(xs) = 0, xs = [])
```

It also says that `total + x` can overflow. Both are true for some list, so decide what
the function should do with them: deal with the case (`if len(xs) == 0 { ... }`), or
leave it out with a `requires`, which every caller then has to meet:

```aura
fn average(xs: [Int]) -> Float
  requires 0 < len(xs) and len(xs) <= 1000000
  requires forall x in xs: 0 <= x and x <= 1000000
{
  var total = 0
  for i, x in xs
    invariant 0 <= total and total <= i * 1000000
  {
    total = total + x
  }
  total / len(xs)
}

print average([3, 4])
```

Now `--stops` reports nothing, and that is a proof: none of these errors can
happen. It doesn't cover too many nested calls, input that isn't text or running
out of memory.

`aura run` doesn't look for these places. It stops with the error if it gets to one.

## Loops that never end

`aura check --stops` also looks for them. A `for` always ends. A `while` does if some number goes down every turn
and can't go below zero, and most have one in their condition: in `while i < len(xs)` it is what is left,
`len(xs) - i`. Aura looks for it, with nothing to write. This one can go round forever:

```aura
fn count_down(n: Int) {
  var i = n
  while i != 0 {
    print i
    i = i - 1
  }
}
```

```
error[E411]: Can't prove that this loop ends
  = help: `i` goes down every turn, but it may go below zero: if it can't, say so in an `invariant`; ...
```

With `requires n >= 0` and `invariant i >= 0` it is proven. The numbers of the invariants count too, so they are
also the way to say what limits a loop whose condition doesn't.

Sometimes there is no such number. Going from each person to their boss ends only if nobody is above
themselves, and nothing in the program says so. Give it a limit with a `for`:

```aura
fn top(bosses: [String: String], name: String) -> String {
  var at = name
  for _ in 0..len(bosses) {
    if not (at in bosses) { break }
    at = bosses[at]
  }
  at
}

print top(["ana": "luis", "luis": "eva"], "ana")  # eva
```

## What's not here yet

Reading files, sorting from largest to smallest and passing functions as values
are not implemented yet. See the [roadmap](roadmap.md).

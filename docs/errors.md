# Errors

Every error Aura reports has a stable code (D18): a code never changes
meaning and is never reused. `E1xx` are syntax errors, `E2xx` type errors
(found before anything runs), `E3xx` runtime errors and `E4xx` contract
errors.

`aura check` and `aura run` find `E403`, `E404`, `E406` and `E407` before
running, with values that break the clause (D20). The REPL finds them as it
runs, and a false invariant is `E303` there.

`aura check --stops` also finds, before running, where a program can give `E301`,
`E302`, `E305`, `E306`, `E307` or `E308`, with values that cause it (D28), and the loops
that may never end, `E411` (D37).

Each entry has an example that produces the error and how to fix it. A test
runs every example and checks that it gives its code, so this page can't
drift from the language.

## E101 — Unexpected character

A character that isn't part of Aura's syntax.

```aura
let price = 10 $
```

Remove it. Aura has no `$`, `&` or `;`.

## E102 — `!` used for negation

Negation is the word `not` (D15); `!` only appears in `!=`.

```aura
let ready = true
print !ready
```

Write `not ready`.

## E103 — Unterminated string

A string opened with `"` that never closes.

```aura
print "hello
```

Close it with `"`.

## E104 — Unexpected token

The parser expected an expression (a value, a name, a call, `if`, `while`, a
block…) and found something else, or found a stray token such as a `}`
without its `{`.

```aura
let x = )
```

Check for a missing value or an extra closing bracket. A slice needs both ends:
`xs[1..len(xs)]`, not `xs[1..]`. There are no methods: `split(s, ",")`, not `s.split(",")`. Only the
fields of a struct go with their name, never the arguments of a function. Only `sum` takes a `for` inside
its parentheses, in a contract, with one `for` and one `if` at most.

## E105 — Expected token

A specific token is missing: the message says which (`(`, `)`, `{`, `}`,
`[`, `]`, `=`, `:`, `,`, `in` or a name).

```aura
fn half(x Float) -> Float { x / 2.0 }
```

Add what the message asks for: here, `x: Float`.

## E106 — Expected end of line

Two items on the same line. Items are separated by newlines; there are no
semicolons.

```aura
print 1 print 2
```

Put each item on its own line. To declare a type with fields the word is `struct`, not `class`,
and making one takes parentheses: `Point(x: 1, y: 2)`.

## E107 — `break` or `continue` outside a loop

```aura
print 1
break
```

Use them inside a loop's body, or remove them.

## E108 — `return` outside a function

```aura
return 1
```

`return` only works inside a function body. At the top level, the last item
is the program's value.

## E109 — Function or struct inside a block or function

Functions and structs are declared at the top level only (D16, D31).

```aura
if true {
  fn helper() { }
}
```

Move it out, to the top level of the file. It can still be used
from anywhere, even before its declaration.

## E110 — Repeated parameter or field

```aura
fn add(a: Int, a: Int) -> Int { a }
```

Give each one its own name.

## E111 — Unknown type

The types are `Int`, `Float`, `Bool`, `String` and `Nil`, lists of them, like
`[Int]`, maps, like `[String: Int]`, and the structs that the program declares. A `?` after
one says that it can be `nil` (D35): `Int?`. Two add nothing, nor does `Nil?`.

```aura
fn f(x: Number) { }
```

Use one of them: here, `Int` or `Float`.

## E201 — Undefined variable

```aura
print total
```

Declare it first with `let` (immutable) or `var` (mutable). A function only
sees its parameters, never variables declared outside it (D16).

## E202 — Function used as a value

Functions are not values (D16): they can be called but not stored or
passed.

```aura
fn one() -> Int { 1 }
let f = one
```

Call it: `one()`.

## E203 — Operator can't take these types

Arithmetic takes numbers (`Int` and `Float` mix, giving a `Float`), and `+`
also joins two strings or two lists. `%` takes two `Int`s. Nothing converts
automatically.

```aura
let label = "total: " + 3
```

Make both sides the same kind: `"total: " + str(3)`. In a contract, a `sum` adds `Int`s: to count the items
that meet a condition, `sum(1 for x in xs if x > 0)`.

## E204 — Values can't be compared

`==` and `!=` take two values of the same type, or two numbers. `<`, `<=`,
`>` and `>=` take two numbers or two strings (D17, D30).

```aura
print 1 == "1"
```

Compare values of the same type. Comparing different types would always be
`false`, so it is reported as a mistake. The same goes for `x == nil` when `x` is an `Int`: only
something of type `Int?` can be `nil`.

## E205 — Expected a Bool

Conditions and `and`, `or`, `not` take a `Bool`. There is no truthiness:
`0`, `""` and `nil` are not `false` (D15).

```aura
let count = 3
if count { print "some" }
```

Write the comparison you mean: `if count > 0`.

## E206 — Already declared in this block

```aura
let x = 1
let x = 2
```

Use another name, or declare it with `var` and assign to it. An inner block
may hide an outer name; the same block can't declare it twice.

## E207 — Assigning to a `let`

```aura
let total = 0
total = 5
```

Declare it with `var` to make it mutable.

## E208 — Assigning to a parameter

Parameters are immutable, like `let` (D16).

```aura
fn inc(x: Int) -> Int {
  x = x + 1
  x
}
```

Copy it into a `var` first: `var y = x`.

## E209 — Assigning a value of another type

A `var` keeps the type of the value it was declared with (D11).

```aura
var count = 0
count = "none"
```

Assign a value of the same type, or use a new variable. One that starts with `nil` needs its type:
`var best: Int? = nil`.

## E210 — `if` branches with different types

Both branches of an `if` with `else` must have the same type, even when the
value isn't used (D17).

```aura
let size = if true { 1 } else { "big" }
```

Make both branches give the same type. `return`, `break` and `continue` fit
any type, so `if c { return 1 } else { 2 }` is fine. If one of them is `nil`, the type has to be
written where the value goes: `let x: Int? = if c { 1 } else { nil }`.

## E211 — Using the value of an `if` without `else`

An `if` without `else` has no value (D15).

```aura
let sign = if true { 1 }
```

Add an `else` branch.

## E212 — Undefined function

```aura
print square(3)
```

Declare it with `fn`, at the top level of the file.

## E213 — Function or struct declared twice

```aura
fn f() { }
fn f() { }
```

Give each one its own name. There is no overloading. A struct can't have the name of a function
or of a type that Aura already has either.

## E214 — Wrong number of arguments

```aura
fn add(a: Int, b: Int) -> Int { a + b }
print add(1)
```

Pass exactly the parameters the signature lists. There are no default
values (D16).

## E215 — Argument of the wrong type

There is no promotion when calling: an `Int` doesn't fit a `Float`
parameter (D16).

```aura
fn half(x: Float) -> Float { x / 2.0 }
print half(3)
```

Pass a value of the parameter's type: `half(3.0)`. The functions that Aura brings
give it too: `sort` takes a list of `Int`, `Float` or `String`, and `remove` a list or
a map. To sort structs, say by which field: `sort(people, age)`.

This is also the code when a field gets a value of another type: `Point(x: 1.5, y: 2)`, if `x` is
an `Int`.

## E216 — Wrong return type

The body's last expression and every `return` must match the return type. A
function with no `-> Type` returns `Nil`.

```aura
fn answer() -> Int { "42" }
```

Return the declared type, or change the signature. If a function without a
return type gives a value, add `-> Type` to its signature. One that returns an `Int?` has to
end with something too: `nil`, when there is nothing to return.

## E217 — Empty list or map without a type

Nothing says what `[]` is a list of, or what `[:]` has as keys and values.

```aura
var found = []
```

Write the type in the declaration: `var found: [Int] = []`, or
`var ages: [String: Int] = [:]`. It isn't needed where the type is known, as in
an argument or an assignment. An empty map is `[:]`, never `[]`.

## E218 — Not a list or a map

Only a list has items for a `for` to go through and slices, and only lists and maps
have something at an index and a length. A string is neither. `in` and `keys` work
only on maps.

```aura
let total = 10
for i in total { print i }
```

To count, use a range: `for i in 0..total`. To go through a map, use its keys:
`for k in keys(m)`. To know if a list has an item, go through it with a `for`
or, in a contract, write `exists y in xs: y == x`.

## E219 — An index must be an Int

This includes the start and the end of a range or a slice, and the position that
`remove` takes: `remove(xs, 0)` removes the first item, not the item `0`.

```aura
let xs = [1, 2, 3]
print xs[1.0]
```

Use an `Int`. `//` between two `Int`s gives one, and `/` never does.

## E220 — Item of the wrong type

Every item of a list has the same type, and so does every value of a map. There is no promotion:
an `Int` doesn't fit in a list of `Float`s. An item can be `nil` only if the type of the list says so:
`let xs: [Int?] = [1, nil]`.

```aura
let xs = [1.5, 2]
```

Write every item in the same type: `[1.5, 2.0]`.

## E221 — Assigning to the name of a `for`

The loop gives those names their value on each turn.

```aura
var xs = [1, 2, 3]
for x in xs { x = x * 2 }
```

To change the list, assign its item: `for i, x in xs { xs[i] = x * 2 }`. To
work with another value, copy it into a `var`.

## E222 — Key of the wrong type

Every key of a map has the same type, and only a key of that type can be in it.

```aura
let ages = ["ada": 36]
print ages[0]
```

Use a key of the map's type: `ages["ada"]`. A map has no positions; the first
key is `keys(ages)[0]`.

## E223 — A type that can't be a key

A key is an `Int`, a `String` or a `Bool`. A `Float` can't be one because a NaN
isn't equal to itself.

```aura
let names = [1.5: "one and a half"]
```

Use one of those three types.

## E224 — No such field

The struct has no field with that name, or the value isn't a struct.

```aura
struct Point {
  x: Int
  y: Int
}

let p = Point(x: 1, y: 2)
print p.z
```

Use one of its fields: the hint says which ones there are.

## E225 — A struct made wrong

Making a struct takes all of its fields, each one once and with its name (D31).

```aura
struct Point {
  x: Int
  y: Int
}

let p = Point(1, 2)
```

Write them all, in any order: `Point(x: 1, y: 2)`. There are no default values.

## E226 — A struct that contains itself

Not directly, nor inside a list, a map or another struct (D31).

```aura
struct Tree {
  value: Int
  children: [Tree]
}
```

Keep them all in one list, and in each one the positions of the others:
`children: [Int]`.

## E227 — Something that can be `nil`

An `Int?` is an `Int` or `nil`, so it can't be used as an `Int` until the program has checked that it
is there (D35).

```aura
fn find(names: [String], name: String) -> Int? {
  for i, other in names {
    if other == name { return i }
  }
  nil
}

let names = ["ada", "alan"]
print names[find(names, "alan")]
```

Give it a name and check it. Inside, it is an `Int`:

```
let at = find(names, "alan")
if at != nil { print names[at] }
```

`if at == nil { return ... }` works too, for all that comes after, and so does a
`requires at != nil`. If you did check it, look at what changed it since: an assignment, or a loop
that changes it on another turn. To change something inside a `var` that can be `nil`, check it first
too: `if lot != nil { lot.price = 3 }`. An item of a list has no name of its own: copy it into a `var`, check it,
change it and assign it back.

A clause has no `if`. Say what happens when it is `nil`, and there an item needs no name:
`forall i in 0..len(xs): xs[i] == nil or xs[i] > 0`.

## E300 — Internal type error

The interpreter found a type error while running. The type checker should
have caught it first, so this is a bug in Aura. It has no example.

## E301 — Integer overflow

`Int` arithmetic is checked: a result that doesn't fit in 64 bits is an
error, never a silent wrap (D9).

```aura
let big = 9223372036854775807
print big + 1
```

Keep values in range, or use a `Float` if precision isn't needed.

## E302 — Division by zero

```aura
let parts = 0
print 10 // parts
```

Check the divisor first: `if parts != 0 { … }`. It applies to `/`, `//` and `%`.

## E303 — Loop invariant violated

An `invariant` must hold every time the loop reaches its condition (D15).
Only the REPL gives this error: `aura run` and `aura check` prove invariants
first, and report `E406`.

```aura
var i = 0
while i < 3 invariant i < 2 {
  i = i + 1
}
```

Fix the loop or the invariant: here, `i <= 3`.

## E304 — Too many nested calls

More than 10,000 calls in progress at once, almost always a recursion that
never stops.

```aura
fn down(n: Int) -> Int { down(n + 1) }
print down(0)
```

Make sure the recursion reaches a case that returns without calling again.

## E305 — Comparing NaN

A `Float` that is not a number (NaN) can't be ordered: neither compared with
`<` nor sorted.

```aura
let huge = 1e308 * 10.0
let nan = huge - huge
print nan < 1.0
```

Avoid operations that give NaN, such as subtracting infinity from itself.

## E306 — Index out of range

Positions go from 0 to `len(xs) - 1`. A negative index doesn't count from the
end. A slice `xs[a..b]` needs `0 <= a`, `a <= b` and `b <= len(xs)`: it never gives
fewer items than it says. `remove(xs, i)` needs a position of the list.

```aura
let xs = [1, 2, 3]
print xs[3]
```

Check it first (`if i < len(xs)`), or go through the list with `for`. The last
item is `xs[len(xs) - 1]`.

## E307 — Missing key

Reading or removing a key that the map doesn't have stops the program. There is no
default value.

```aura
let ages = ["ada": 36]
print ages["alan"]
```

Ask first: `if name in ages { ages[name] } else { 0 }`. In a function, a
`requires name in ages` leaves it to the caller. Assigning needs nothing:
`ages[name] = 1` adds the key.

## E308 — Not a number

`int` and `float` turn a String into a number, and this one isn't written as
one: digits with an optional `-`, and for `float` also a decimal point and an
exponent. There can't be spaces or a `+`, and the number has to fit. `int` of a
`Float` also fails when it is too large, or a NaN.

```aura
print int("12 apples")
```

Ask first: `if is_int(s) { int(s) } else { 0 }`. In a function, a
`requires is_int(s)` leaves it to the caller.

## E309 — The input can't be read

`input()` gives the lines of the standard input. It fails when they aren't
UTF-8 text, and always in the REPL, where the standard input is what you type.
It has no example, since it doesn't depend on the program.

Put the program in a file and give it the input:
`aura run prog.aura < data.txt`.

## E401 — Not allowed in a contract

A `requires`, an `ensures` or an `invariant` is a formula: values, names,
arithmetic, comparisons, `and`, `or`, `not`, `in`, parentheses, lists, maps,
`forall`, `exists`, predicates and the functions that Aura brings, except `input`. It can't
call other functions or contain blocks, `if` or `while` (D19).

```aura
fn double(x: Int) -> Int { x * 2 }
fn f(x: Int) -> Int
  requires double(x) < 10
{
  x
}
```

Write the condition itself, `requires x * 2 < 10`, or give it a name with a `predicate` (D32).

## E402 — Parameter called `result`

In an `ensures`, `result` is what the function returns, so a function with
one can't have a parameter with that name.

```aura
fn next(result: Int) -> Int
  ensures result > 0
{
  1
}
```

Rename the parameter.

## E403 — Broken `requires`

A call can fail to meet what the function requires. The error points at the
call and shows values that break it.

```aura
fn divide(a: Int, b: Int) -> Int
  requires b != 0
{
  a // b
}
print divide(1, 0)
```

Fix the caller: check the value before calling, or add the same `requires` to
the function that makes the call.

## E404 — Broken `ensures`

A function can return something its contract rules out.

```aura
fn larger(a: Int, b: Int) -> Int
  ensures result >= a and result >= b
{
  a
}
print larger(1, 2)
```

Fix the body. Change the contract only if it promises the wrong thing.

## E405 — Number too large to check a contract

Integers in a contract are exact (D19). At runtime they are computed with 128
bits, and this one doesn't fit. Only the REPL gives this error: `aura run`
proves contracts first and doesn't evaluate them. No sum or product of two `Int`s gets there.

```aura
fn cube(x: Int)
  requires x * x * x > 0
{}
cube(9223372036854775807)
```

Bound the values in an earlier clause: `requires x < 1000000`.

## E406 — Invariant can't be proven

A loop's `invariant` can be false when the loop starts, or after one turn. The
message says which. After a turn, it also shows the values from before it: `(i = 3); before
that turn, i = 2`.

```aura
var i = 0
while i < 3 invariant i < 3 {
  i = i + 1
}
```

Fix the loop or the invariant: here, `i <= 3`. If the values shown can't
happen, the invariant leaves something out. The verifier only knows what the
invariant says about the variables the loop changes, so add the missing fact. The hint says
which loops and calls the clause depends on, and which variables no invariant talks about.

## E407 — `assert` can fail

```aura
fn f(x: Int) {
  let y = x * 2
  assert y > x
}
```

Fix the code before it, or the `assert`. Here it fails when `x` is 0 or less.

## E408 — The solver gave up

Z3 could neither prove the clause nor find a case where it fails, in any of the ways that Aura asks. With
`aura check --stops`, the same about an operation that can stop the program. It usually
means multiplying variables together, or a `forall` or an `exists` that needs a
step in between.

```aura
fn f(a: Int, b: Int, c: Int)
  requires a > 1 and b > 1 and c > 1
{
  assert a * a * a + b * b * b != c * c * c
}
```

When the clause depends on a loop or a call, the hint names them. Look there first: often what is
missing is a fact in an `invariant`, or in the `ensures` of the function that is called, and no
`assert` can prove what they leave out. If they say enough, add an `assert` with a simpler
step before it, or write a simpler clause. The clause may still be true, or false.

An `exists` is the hardest to prove. Say where the item is instead: `result[i - 1] == xs[i]`, and not
that some item of `result` is equal to `xs[i]`.

It can also mean that the only cases it found are impossible, because it knows little about what
`int` or `split` give (D36). If the clause is true, check it in the program with an `if`, and it will be known
from there on.

## E409 — `forall`, `exists`, `sum` or a predicate outside a contract

They are for contracts, invariants and asserts, which can talk about every
item at once. Ordinary code uses a `for` (D23).

```aura
let xs = [1, 2, 3]
let all_positive = forall x in xs: x > 0
```

Write a function with a loop, and use the `forall` in its `ensures`. The same goes for a
predicate (D32) and for `sum(x for x in xs)` (D38).

## E410 — A predicate that uses itself

Directly or through another one. Proving something about any depth is more than the solver can
do (D32).

```aura
predicate ordered(xs: [Int]) {
  len(xs) < 2 or xs[0] <= xs[1] and ordered(xs[1..len(xs)])
}
```

Say it about every item with a `forall`: here, `forall i in 1..len(xs): xs[i - 1] <= xs[i]`.

## E411 — A loop that may never end

Only with `aura check --stops`. A `while` ends if some number goes down every turn and can't go below zero,
such as `len(xs) - i`. Aura looks for it in the condition and in the invariants (D37), and here there is none.

```aura
fn first_zero(xs: [Int]) -> Int {
  var i = 0
  while i < len(xs) {
    if xs[i] < 0 { continue }
    if xs[i] == 0 { return i }
    i = i + 1
  }
  -1
}
```

The hint says which number was expected to go down, and where the turn that doesn't lower it ends. Here it is the
`continue`, which goes round again without `i = i + 1`.

If the loop does end, say what limits it in an `invariant`: with `invariant jumps <= 100`, Aura tries `100 - jumps`. If
what changes comes from a function, its `ensures` has to say how. When no number says it, such as when going from one
name to the next in a map, use a `for` with a limit, which always ends:

```
for _ in 0..len(parents) {
  if at == nil { break }
  at = parents[at]
}
```

It doesn't mean that the loop never ends, only that Aura can't prove that it does.

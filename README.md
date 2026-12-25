# Aura

A small, fast, verified programming language designed to be written by AI
agents, with a Python/Ruby-flavored syntax, implemented in Rust.

> Functions state what they require and what they guarantee, and a program
> only runs once those contracts are proven. Inspired by Anthropic's
> [Rattle](https://github.com/anthropics/rattle), at a much smaller scale.
> See the [design](docs/design.md) for the goals and the decisions behind them.
>
> Today Aura checks types, proves contracts with Z3, and runs programs as
> machine code on Apple Silicon and x86-64 (Linux and macOS), and in its own virtual
> machine elsewhere. See the [roadmap](docs/roadmap.md) for what comes next.

## Quick start

You need Rust and, to prove contracts, [Z3](https://github.com/Z3Prover/z3)
(`brew install z3` or `apt install z3`).

```sh
# Run a file
cargo run -- run examples/hello.aura

# Check a file without running it (add --json for machine-readable errors)
cargo run -- check examples/hello.aura

# Also find every place where it can stop with an error, such as an overflow
cargo run -- check --stops examples/hello.aura

# Format files in place (--check only reports)
cargo run -- fmt examples/*.aura

# Open the interactive REPL
cargo run
```

## A taste of Aura

```aura
print "Hello, Aura!"

let radius = 3
let pi = 3.14159
print pi * radius * radius

# Typed functions; the result is the last expression
fn larger(a: Int, b: Int) -> Int {
  if a > b { a } else { b }
}

print larger(3, 7)  # 7

# A contract, proven before the program runs
fn mid(lo: Int, hi: Int) -> Int
  requires lo <= hi
  ensures lo <= result and result <= hi
{
  lo + (hi - lo) // 2
}

print mid(10, 20)  # 15

# `if` is an expression
let a = 3
let b = 7
print if a > b { a } else { b }  # 7

# `while`, with invariants: what is true on every turn
let n = 5
var i = 0
var total = 0
while i < n
  invariant 0 <= i and i <= n
  invariant total == i * (i + 1) // 2
{
  i = i + 1
  total = total + i
}
print total  # 15

# Lists are values: a copy is independent. `forall` talks about every item
fn doubled(xs: [Int]) -> [Int]
  ensures len(result) == len(xs)
  ensures forall i in 0..len(xs): result[i] == xs[i] * 2
{
  var out: [Int] = []
  for i, x in xs
    invariant len(out) == i
    invariant forall k in 0..i: out[k] == xs[k] * 2
  {
    out = out + [x * 2]
  }
  out
}

print doubled([1, 2, 3])  # [2, 4, 6]

# A new list each: in order, a part of it, without one item
print sort([3, 1, 2])             # [1, 2, 3]
print [10, 20, 30, 40][1..3]      # [20, 30]
print remove(["a", "b", "c"], 0)  # ["b", "c"]

# Maps too. A missing key stops the program: ask first with `in`
var ages = ["ada": 36]
ages["alan"] = 41
print if "bob" in ages { ages["bob"] } else { 0 }  # 0
print keys(ages)                                   # ["ada", "alan"]

# Structs: values with named fields. Changing one never changes a copy
struct Expense {
  name: String
  amount: Int
}

var expenses = [Expense(name: "bread", amount: 3), Expense(name: "milk", amount: 1)]
expenses[0].amount = 4
print sort(expenses, amount)[0].name  # milk

# `Int?` is an Int or `nil`. It can't be used until you check that it is there
fn find(xs: [Expense], name: String) -> Int?
  ensures result == nil or 0 <= result and result < len(xs) and xs[result].name == name
{
  for i, x in xs {
    if x.name == name { return i }
  }
  nil
}

let at = find(expenses, "milk")
if at != nil { print expenses[at].amount }  # 1

# Text and input: `aura run sum.aura < numbers.txt`
var sum = 0
for line in input() {
  if is_int(line) { sum = sum + int(line) }
}
print "The sum is " + str(sum)
```

Source files use the `.aura` extension. There are more programs in
[`examples/`](examples/).

## Documentation

Full documentation lives in [`docs/`](docs/):

- [Design](docs/design.md) — goals and design decisions
- [Language Guide](docs/language-guide.md) — a tour of the language
- [Grammar](docs/grammar.md) — syntax reference and grammar
- [Errors](docs/errors.md) — every error code, with an example and a fix
- [Architecture](docs/architecture.md) — how Aura is built
- [Guarantees](docs/guarantees.md) — what a verified program promises, and what it trusts
- [Roadmap](docs/roadmap.md) — what's done and what's next

## Status

Milestones 1 to 14 are complete: numbers, strings, booleans, `let` / `var`
bindings, `if` / `else` and `while` as expressions, loop invariants, typed
functions with recursion, a static type checker that reports
every type error before running, errors with stable codes and positions
(also as JSON), `aura check`, `aura fmt`, an Agent Skill, a REPL and file
execution, and contracts (`requires` / `ensures` / `assert`) proven before the
program runs, a bytecode compiler and VM, lists with `for`, `forall` and
`exists`, maps, and functions for text, conversions and the standard input.
Milestone 11 is native code, for Apple Silicon and x86-64. With milestone 12,
`aura check --stops` finds where a program can stop with an error. Milestone 13 adds
what the first programs written by agents missed: structs, predicates, remainders,
sorting, slices, removing, values that may be missing and finding the loops that may never end. Milestone 14
adds sums to contracts.
See the [roadmap](docs/roadmap.md) for details. Run the tests with
`cargo test`.

## For agents

[`skills/aura/SKILL.md`](skills/aura/SKILL.md) is an
[Agent Skill](https://agentskills.io) that teaches the language and the
write, check, fix loop. To use it with Claude Code, copy or link the
`skills/aura` folder into `~/.claude/skills/` (or a project's
`.claude/skills/`).

## License

MIT — see [LICENSE](LICENSE).

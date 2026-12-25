# Design

This document is the source of truth for Aura's design. It records *what* we
decided and *why*, so we stop improvising. When a new decision is made, add it
here before implementing it.

## Philosophy

> **Aura** is a small, fast, **verified** language designed to be written by
> AI agents. Functions state what they require and what they guarantee, and a
> program only runs once those contracts are proven. Proven facts make the
> program faster too: a check that is proven to always pass is never executed.

Aura started as a learning vehicle (a tree-walking interpreter for exploring
language design). Since 2026-12-20 it has a new goal, inspired by Anthropic's
[Rattle](https://github.com/anthropics/rattle), at a much smaller scale:

- **Fast.** Programs run fast. Aura is compiled, not interpreted (D10).
- **Verified.** Contracts are proven automatically by an SMT solver before the
  program runs; nobody writes proofs by hand (D12).
- **Easy for agents.** An agent writes correct Aura on the first try more
  often when the language is familiar, has one way to do each thing and
  reports errors it can act on (D13, D14).
- **Minimalist.** Few concepts, few keywords, little ceremony. Minimalism
  means fewer ideas, not fewer characters: rare symbols to save keystrokes
  make agents fail more (D13).
- **Cheap to write.** Programs should cost an agent few tokens. This matters,
  but less than everything above.

### Tie-breakers

When two options compete, prefer, in order:

1. **Correctness** — the option that can be verified beats the one that can't.
2. **Runtime speed** — the faster program beats the shorter one.
3. **Uniformity** — one rule that always applies beats several special cases;
   one way to do each thing.
4. **Familiarity for agents** — what looks like Python or Rust beats a novel
   notation, even if the novel one is more elegant.
5. **Brevity** — fewer tokens to write the same program.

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

### D7 — Execution model: tree-walking interpreter *(superseded by D10)*

Aura is **interpreted** via a tree-walking evaluator, not compiled. The
interpreter walks the AST and evaluates it directly.

*Why:* it is the most transparent lens for *understanding* how a language runs
(no bytecode layer in the way) and the fastest to iterate on for *experiments*.
Aura does not chase performance, so we don't pay for the cost of interpretation.
Execution model and typing discipline are independent axes (see D8): adding a
type checker does not require compiling.

A bytecode compiler + VM is filed as a *performance-only* laboratory experiment
(see the roadmap parking lot); it is not a language-design concern.

### D8 — Typing: dynamic + strong now, static + strong later *(superseded by D11)*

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

*Since D12:* the overflow check becomes a proof obligation. Where the verifier
proves an operation can't overflow, the runtime check is dropped.

### D10 — Execution model: compiled *(2026-12-20, supersedes D7)*

Aura is **compiled**, in two stages:

1. **Bytecode + VM.** The compiler turns the typed AST into bytecode for a
   virtual machine written in Rust. This is the first fast backend.
2. **Native code.** Later, a second backend emits machine code (see Q9).

The current tree-walking interpreter stays as the **reference
implementation** while it is useful: the VM's output is tested against it.
It may be retired once the VM has its own test suite.

*Why:* speed is now a goal (tie-breaker 2), and a tree-walker can't deliver it.
Bytecode first because it is the smallest step that gives a real speed-up and
keeps the backend simple while the language is still changing.

### D11 — Typing: static + strong, typed signatures *(2026-12-20, supersedes D8)*

Aura is **statically and strongly typed**. Types are written on function
signatures (parameters and return type) and **inferred** everywhere else.
`let`/`var` bindings take no annotation (since D23 they accept one, for empty
lists). There is no dynamic fallback.

```
fn area(radius: Float) -> Float {
  let pi = 3.14159      # inferred: Float
  pi * radius * radius
}
```

*Why:*

- **Speed:** values don't carry their type at runtime and operations don't
  check it.
- **Verification:** the solver needs to know each value's type (D12).
- **Agents:** a typed signature lets an agent use a function without reading
  its body. Inside the body, inference keeps the code short (Rust's choice).

The dynamic core of milestone 1 moves to static types when functions arrive.

### D12 — Contracts, proven before running *(2026-12-20)*

A function can state what it **requires** from its caller and what it
**ensures** about its result (`result` names the return value). Contracts are
ordinary Aura boolean expressions, and they are optional.

```
fn mid(lo: Int, hi: Int) -> Int
  requires 0 <= lo and lo <= hi
  ensures lo <= result and result <= hi
{
  lo + (hi - lo) // 2
}
```

Two stages:

1. **Checked at runtime.** Contracts are evaluated on entry and exit; a
   failure is an error. This fixes the syntax and semantics early.
2. **Proven at compile time.** A verification pass translates each function
   and its contracts into formulas for an SMT solver (Z3). If a contract
   can't be proven, the program doesn't compile, and the error shows the
   counterexample the solver found.

Rules:

- **Modular.** At a call site, the verifier uses the callee's contract, never
  its body. Changing a body only re-verifies that function.
- **Implicit obligations.** Overflow (D9) and, later, index bounds are proof
  obligations even without a written contract. When proven, the runtime check
  is dropped. When not proven, the runtime check stays. *(Changed by D28:
  proving them is optional, and the checks always stay.)*
- **No hand-written proofs.** The solver does the proving. When it can't, the
  author adds a hint, such as an `assert` inside the body, never a proof.
- **First subset:** `Int` and `Bool` arithmetic, `if`, calls and loops with
  invariants. Proving that recursion ends comes later (D19).

*Out of scope*, unlike Rattle: a verified compiler, a formal model of the
processor, dependent types. Aura trusts its compiler and its solver.

*Why:* this is the core idea of Rattle (a program that doesn't run unless it
does what it promises) at a size one person can build. A proven contract also
costs nothing at runtime, since it isn't checked there.

### D13 — Minimalism: fewer ideas, not fewer characters *(2026-12-20)*

- **One way** to do each thing. If an existing construct already covers a
  case, we don't add another.
- **Few keywords.** Every new keyword or construct needs a reason recorded in
  this document.
- **Familiar surface** (D1): no rare symbols or abbreviations to save
  keystrokes.
- **No ceremony:** no semicolons, no type annotations outside signatures
  (D11), no mandatory contracts (D12).

*Why:* agents write best what looks like the code they have seen most, and a
small language fits in one short skill. Brevity matters (it saves tokens), but
it ranks last among the tie-breakers.

### D14 — Built for agents *(2026-12-20)*

The tools matter as much as the syntax:

- **Diagnostics** carry a stable error code, a line and a column, and a
  machine-readable form (`--json`). A failed contract includes the solver's
  counterexample.
- **One formatter**, with no options, so all Aura code looks the same.
- **`aura check`** verifies a program without running it.
- **An Agent Skill** in the repository teaches the language to agents, kept
  in sync with the language guide (Rattle ships two).

*Why:* an agent fixes what it can read. Precise, structured errors make the
loop "the agent writes, Aura verifies, the agent fixes" converge fast.

### D15 — Control flow *(2026-12-21, resolves Q3)*

**`if` / `else`.** No parentheses around the condition; braces are always
required. Chains use `else if`; there is no `elif` keyword.

```
if x > 0 { print "positive" } else if x < 0 { print "negative" } else { print "zero" }
```

**`if` is an expression** (D2). Both branches must have the same type, and
the `if` evaluates to the branch taken. An `if` without `else` evaluates to
`nil`, and its value can't be used.

```
let m = if a > b { a } else { b }
```

**Conditions are `Bool`.** There is no truthiness: `if 0` and `if "text"` are
type errors. This replaces the old truthiness rule (only `nil` and `false`
falsy).

**One loop: `while`.** `for x in …` arrives with collections (Q6). There is
no `loop` keyword: `while true` covers it. A loop evaluates to `nil`.

**`break` and `continue`**, both without a value.

**Loop invariants** go between the condition and the body, the same place
`requires` takes in a function (D12). They are checked at runtime first and
proven later, like contracts.

```
var i = 0
while i < n invariant 0 <= i and i <= n {
  i = i + 1
}
```

**Logical operators are words:** `and`, `or`, `not`. `and` and `or`
short-circuit (the right side is only evaluated when needed). `not` replaces
`!`; `!=` stays.

**No `match` yet.** `else if` covers `Int`, `Bool` and `String`. Pattern
matching comes with user-defined types.

**Blocks are scopes.** A binding declared inside `{ }` ends at the closing
brace. An inner block may declare a name that already exists outside, which
hides the outer one until the block ends. Declaring the same name twice in
the same block is an error.

Since milestone 4 the type checker enforces these rules before running
(D17).

*Why:*

- **Bool conditions:** no surprises for an agent, simpler formulas for the
  verifier, and no runtime type test on every branch.
- **`else if` over `elif`, `while true` over `loop`:** one way to do each
  thing, no extra keywords (D13).
- **`break` / `continue`:** without them, agents write flag variables and
  the code gets worse; two familiar keywords are worth it.
- **Loops yield `nil`:** a value out of a loop (`break value`) is rare and
  adds complexity.
- **Invariant placement now:** fixing the syntax early avoids changing it
  when the verifier arrives (milestone 7).
- **Word operators:** readable, Python-like, and consistent with how
  contracts are written.
- **Scopes and shadowing:** the most predictable rule for an agent.

### D16 — Functions *(2026-12-21, resolves Q4)*

**Declaration.** `fn`, a type on every parameter and a return type after
`->`. A function that returns nothing omits `-> Type` (its type is `Nil`).
Contracts (D12) go between the signature and the body.

```
fn clamp(x: Int, lo: Int, hi: Int) -> Int
  requires lo <= hi
  ensures lo <= result and result <= hi
{
  if x < lo { return lo }
  if x > hi { hi } else { x }
}
```

**The result is the body's last expression** (D2), as in Rust. `return` is
for leaving early. An `ensures` must hold on every way out.

**Types that can be written:** `Int`, `Float`, `Bool`, `String` and `Nil`.

**Top level only.** Functions are declared at the top level of a file, never
inside another function or a block. A function can be called before its
declaration, so the order in the file doesn't matter and two functions can
call each other.

**Functions are not values (for now).** A function can't be stored in a
variable or passed to another function, and there are no anonymous functions
(lambdas) or closures. To be revisited with collections (Q6), where `map` and
`filter` would want them.

**Parameters are immutable**, like `let`. To change one, copy it:
`var y = x`.

**A function sees only its parameters and the other functions.** It can't
read or write variables declared outside it. Global constants may come
later if they prove necessary.

**Calls are positional:** `name(a, b)`. No default values, no named
arguments, no variable number of arguments (D13). The number and types of
the arguments are checked at runtime in milestone 3 and before running from
milestone 4 on.

**Recursion is allowed.** Too many nested calls is a clear runtime error,
never a crash. Proving that a recursive function terminates comes later.

**`print` works inside functions.** It is the only way a function affects
anything outside itself.

*Why:*

- **Not values, no outside variables:** a direct call is faster than calling
  whatever a variable holds; the verifier has no hidden state to reason about
  (everything that affects the result is in the signature); and an agent can
  understand each function on its own.
- **Strict first:** both restrictions can be relaxed later without breaking
  code; adding them once code depends on their absence would.
- **Last expression plus `return`:** keeps D2 and still allows the early
  exits agents write all the time.
- **Top level, any order:** one place to look for functions, no ordering
  mistakes, mutual recursion for free.
- **Positional calls only:** one way to call a function.

### D17 — The type checker *(2026-12-21)*

How D11 works in detail. A program is type-checked as a whole before any of
it runs.

**Numbers.** D9 promotion stays: `Int` mixed with `Float` in arithmetic gives
a `Float`, and the checker knows it before running. `Int // Int` is an `Int`,
`/` is always a `Float`. Outside arithmetic there is no promotion: an `Int`
argument for a `Float` parameter, or an `Int` result from a `-> Float`
function, is an error (D16).

**`if` branches.** Both branches of an `if` with `else` must have the same
type, whether or not its value is used. An `if` without `else` is `Nil`, its
branch may have any type, and using its value (in a binding, an argument, an
operand, `print` or a function's result) is an error (D15).

**Jumps don't count.** `return`, `break` and `continue` never finish, so they
don't take part in the type of the branch or block they are in.
`if c { return 1 } else { 2 }` is an `Int`, and a block that always reaches a
`return` matches any return type. Internally they have a type of their own
(nothing comes out of them); it can't be written.

**Equality and comparisons.** `==` and `!=` take two values of the same type,
or two numbers (`1 == 1.0`). Anything else, like `1 == "a"`, is an error,
since its answer would always be `false`. `< <= > >=` take numbers only.

**Bindings keep their type.** A `var` keeps the type of the value it was
declared with, and parameters keep their written type.

**All errors at once.** The checker reports every type error it finds in one
run, in source order, and nothing runs if there is any. After an error it
carries on without repeating it: a name that failed doesn't make each later
use fail again.

**Runtime checks stay in the tree-walker.** It is the reference
implementation (D10), so it keeps checking types as it runs. The VM
(milestone 8) relies on the checker and skips them. Errors that depend on
values stay at runtime: overflow, division by zero, invariants, too many
nested calls.

**The REPL** checks each input against what earlier inputs declared.

Since D18, every type error carries its line and column.

*Why:*

- **Same branch types always:** one rule, no exceptions to remember, and it
  is Rust's rule, which agents know.
- **Jumps with a type of their own:** early `return` is common, and without
  this every `if` holding one would need a dummy value.
- **Different-type equality is an error:** it is always `false`, so writing
  it is a mistake. This settles the cross-type part of Q8.
- **All errors at once:** an agent fixes them in one pass instead of one run
  per error.

### D18 — The agent toolkit *(2026-12-21)*

How D14 works in its first cut (milestone 5).

**Positions.** Every token and every AST node records where it starts and
ends, as line and column, both counted from 1. Every error carries one:
syntax, type and runtime errors alike.

**Error codes.** A letter and three digits, grouped by stage: `E1xx` syntax
(lexer and parser), `E2xx` types (the checker), `E3xx` runtime. `E4xx` is
kept for contracts (D12). A code never changes meaning and is never reused.
Every code is listed in `docs/errors.md` with an example and how to fix it,
and a test fails if the code raises one that isn't listed there.

**What an error looks like.** In the terminal, in Rust's style: the code and
message, the file with line and column, the source line with the span
marked, and an optional `help:` line. Hints that today sit inside the message
(such as "use `var` to make it mutable") move to `help:`.

```
error[E203]: Cannot add Int and String
 --> prog.aura:3:9
  |
3 | let x = 1 + "a"
  |         ^^^^^^^
```

**`--json`.** One JSON document with the list of diagnostics, on standard
error like every diagnostic: standard output only ever carries the
program's own output, so `aura run --json` keeps the two apart. Each
diagnostic has a code, severity, message, help, file, start, end (the
position just past the last character) and stage. Severity is always
`error` for now; warnings (an unused variable, say) come later. With no
errors the list is empty. The JSON is written by hand: Aura keeps no
dependencies.

**Commands.**

```
aura run file.aura      # check, then run (--vm: without machine code, D27)
aura check file.aura    # check only, never runs
aura fmt file.aura      # format in place
aura fmt --check file   # only report whether it is formatted
aura                    # the REPL
```

`aura file.aura` stops working and answers with an error suggesting
`aura run`. Exit codes: `0` success, `1` the program has errors, `2` the
command was misused (a missing file, an unknown flag). Syntax errors still
stop at the first one; type errors are all reported at once (D17).

**`aura fmt`, with no style options.**

- 2-space indentation, spaces around binary operators, `{` on the same line
  (a function body's `{` on the next line is moved up; the grammar only
  allows it there), `} else {` on one line.
- A block with a single simple item (no block, `if` or `while` inside)
  stays on one line if it fits: `if x < lo { return lo }`. Blocks with
  several items, and function bodies, take several lines; an empty one is
  `{}`.
- At most one blank line in a row, none at the start or end of a block, and
  always one around each function.
- Comments are kept, both on their own line and at the end of a line.
  Trailing comments on consecutive lines line up, two spaces after the
  longest line's code.
- A signature or a call stays on one line if it fits in 100 characters;
  otherwise one element per line with a trailing comma. A list with a
  comment inside is always split, so the comment keeps its place.
- Numbers, strings and parentheses stay as written. `-> Nil` is dropped,
  since it is the default.
- `--check` changes nothing and fails if the file isn't formatted. It is
  for CI, not a style option.
- Formatting twice gives the same result as formatting once, and the
  formatted program is the same program: tests guard this, and `aura fmt`
  itself re-parses its output and refuses to write a file whose program or
  comments would change.
- A file with a syntax error is left untouched and the error is reported.

**The Agent Skill** lives in `skills/aura/SKILL.md` in the repository: the
language in short, the mistakes agents tend to make (no truthiness, `not`
instead of `!`, `let` versus `var`, an `if` without `else`), and the loop:
write, `aura check --json`, fix, `aura run`. A test runs `aura check` on
every code example in the skill and the language guide, so neither drifts
from the language. Examples are marked ```` ```aura ```` (must pass) or
```` ```aura error ```` (must fail, to show a mistake), and must also be
formatted. The README's sample is checked the same way.

**Program tests.** `tests/programs/` holds whole programs. Each `.aura` file
sits next to its expected output (`.out`) or its expected diagnostics
(`.err.json`), or both when a program prints and then fails at runtime.
`AURA_BLESS=1 cargo test --test programs` writes them from the current
behaviour, to review in the diff.

**Out of scope for now:** warnings, a call trace in runtime errors,
`aura explain` (`docs/errors.md` covers it) and recovering after a syntax
error to report more than one.

*Why:*

- **Positions everywhere:** an agent can only fix what it can locate, and
  with several type errors at once a message without a line is little use.
- **Stable codes:** an agent (and the skill) can rely on what a code means
  across versions, and search the error list for it.
- **Rust's format:** agents already know how to read it.
- **Subcommands only:** one way to run a file (D13), and `check` must exist
  without running anything.
- **A formatter with no options:** all Aura code looks the same, so agents
  learn one style and diffs show only real changes.
- **Examples checked by a test:** a skill that teaches wrong syntax is worse
  than none.

### D19 — Contracts in detail *(2026-12-23, resolves Q11)*

How D12 works, first at runtime (milestone 6) and then proven (milestone 7).

**Clauses.** `requires` and `ensures` go between the signature and the body,
each followed by one `Bool`. A function can have several of each, and all of
them must hold. Every `requires` comes before the first `ensures`.

```
fn clamp(x: Int, lo: Int, hi: Int) -> Int
  requires lo <= hi
  ensures lo <= result
  ensures result <= hi
{
  if x < lo { return lo }
  if x > hi { hi } else { x }
}
```

`aura fmt` puts each clause on its own line, one level in, and the body's
`{` on the line after the last one.

**A contract is a formula, not code.** It can hold values, names, arithmetic,
comparisons, `and`, `or`, `not` and parentheses. It can't call functions or
contain blocks, `if` or `while` (`E401`). Loop invariants follow the same
rule; until now they could call functions.

**Names.** A contract sees the parameters and, in an `ensures`, `result`: the
returned value. Parameters are immutable (D16), so an `ensures` always talks
about the values the function was called with. `result` isn't a keyword, but
a function with an `ensures` can't have a parameter with that name (`E402`).

**Integers are mathematical.** In a contract, `Int` arithmetic never
overflows: `a + b <= max` is about the exact sum. The runtime computes with
128 bits, and a number that doesn't fit even there is an error (`E405`),
never a wrong answer. `Float` works as in ordinary code.

**Who is to blame.** A broken `requires` is the caller's mistake: the error
points at the call, and the body doesn't run (`E403`). A broken `ensures` is
the function's: the error points at the clause (`E404`). Both show the clause
and the values that broke it.

**No chained comparisons.** Write `lo <= x and x <= hi`, in contracts as
anywhere else.

**Decided now, built with the verifier (milestone 7):**

- **`ensures` only speaks about calls that return.** A function that never
  returns meets any `ensures`. Proving that functions end is a separate
  feature, and until it exists the documentation says so.
- **Hints** are `assert`: an item with the same rules as a clause, which is
  proven at that point and can be used from there on.
- **"False" and "don't know" are different errors.** When the solver finds a
  counterexample, the error shows it. When it gives up, there is none to
  show, and the hint is to add an `assert`. The program is rejected in both
  cases.
- **A clause that fails to evaluate doesn't hold.** A division in a clause
  needs its divisor proven not to be zero, by an earlier clause or the left
  side of an `and` / `or`.
- **`//` rounds down**, while Z3's integer division rounds differently for
  negative divisors. The translation has to account for it.
- **Tests that must not prove.** Each verified test program comes with broken
  versions that the verifier must reject.

Quantifiers (`forall`) wait for collections (Q6).

**The verifier comes before the VM.** Milestones 7 and 8 swap places, and
loops with invariants move from milestone 9 into the verifier's.

*Why:*

- **No calls:** a function can print, fail or never return, so a contract
  that calls one could change what the program does or prove nothing. Rattle
  draws the same line. Calls to functions known to be harmless can be allowed
  later without breaking code.
- **Mathematical integers:** otherwise a contract about overflow would
  overflow itself. It is also what the solver reasons about best.
- **Several clauses:** one fact per line, and the error names the one that
  failed.
- **No chains:** `a <= b and b <= c` already says it (D13).
- **Verifier first:** it is what sets Aura apart, and it tells the VM which
  checks it can drop. Without loops it could verify very little.

### D20 — The verifier *(2026-12-23)*

How contracts are proven before a program runs (stage 2 of D12).

**When.** `aura check` and `aura run` prove every contract after checking
types. If one can't be proven, nothing runs. The code at the top level is
verified like the body of a function. The REPL doesn't prove anything: it
checks contracts as it runs, with the real values.

**Z3 is a separate program.** Aura writes its questions in SMT-LIB, the
solvers' common language, and runs `z3` once per program. Building Aura still
needs nothing else, and a program without contracts doesn't need Z3 either.
If it is needed and missing, the command says how to install it and exits
with `2`.

**What a function knows.**

- **Its `requires`**, and in each branch, the condition that led there.
- **Calls through contracts.** The caller proves each `requires` and may then
  use each `ensures`. Nothing else is known about the result.
- **Loops through the invariant.** It is proven when the loop starts and
  after any one turn. Afterwards, the invariant and the exit condition are all
  that is known about the variables the loop assigns. A loop without an
  invariant says nothing about them.
- **What has already worked.** After `a // b`, `b` isn't zero; after `x + 1`,
  the sum fits in an `Int`. Otherwise the program would have stopped there.

**`assert`** is an item with the same rules as a clause. It is proven where it
stands and can be used from there on: a step that helps the solver.

**When a clause holds.** When it evaluates to `true` without an error. One
that divides by zero or orders a NaN doesn't hold, whatever the rest says.

**Errors.** `E403` (`requires`), `E404` (`ensures`), `E406` (invariant) and
`E407` (`assert`) come with a counterexample: values that break the clause.
`E408` means the solver gave up, so there is none. After a call or a loop the
verifier knows less than the real program does, so a counterexample may be
impossible in practice: the hint then says to strengthen the invariant or the
callee's `ensures`.

**Same answer everywhere.** The solver's limit counts steps, not seconds, and
each question starts from nothing, so an answer doesn't depend on the
computer's speed or on the rest of the program. (A 20-second limit per
question remains as a safety net.)

**Strings and Floats** are covered too, with Float rounding and NaN as they
are at runtime. The solver doesn't know which `Float` an `Int` variable
becomes, only that equal ones give equal results.

**The tree-walker still checks contracts** as it runs, as it does with types
(D17): if a proven clause ever failed there, it would be a bug in Aura.

**Tests.** Each verified program in the tests has broken versions that must be
rejected. Another test writes random programs and compares each verdict with
running them on every input.

**Left for later:** proving that overflow and division by zero can't happen (D28).

*Why:*

- **A separate program:** linking Z3 as a library would make Aura slow and
  hard to build, for a gain that a small language doesn't need.
- **No way to skip the proof:** an unproven program that runs would make the
  promise in the README false.
- **Steps, not seconds:** a program that proves on one machine and fails on
  another would be useless to an agent.

### D21 — Several invariants per loop *(2026-12-23, extends D15)*

A loop can have several `invariant` clauses. All of them must hold, and
`aura fmt` lays them out like a function's contract: one per line, one level
in, with the body's `{` on the line after the last one. A loop with a single
invariant follows the same layout. Without any, `{` stays on the `while` line.

```
while i < n
  invariant 0 <= i and i <= n
  invariant total == i * (i + 1) // 2
{
  i = i + 1
  total = total + i
}
```

*Why:* the verifier only knows what the invariant says about what a loop
changes (D20), so real loops need several facts. One per line is easier to
read, and an error points at the one that failed. One layout for every clause
means one rule to remember (D13).

### D22 — Bytecode and VM *(2026-12-23)*

How stage 1 of D10 works. `aura run` checks and verifies a program, compiles
it to bytecode and runs it in a virtual machine. The REPL keeps using the
tree-walker.

**Registers, not a stack.** Each instruction names where its operands are and
where the result goes (`Add d, a, b`), so there are fewer of them and less
copying than in a stack machine. Each call has its own registers, and a call
starts the new ones where the arguments already are.

**Types decide the instruction.** The compiler knows every type (D11), so
there is an `Add` for `Int` and another for `Float`, and values carry no tag:
a number is 64 bits and nothing else. Strings live in a second set of
registers and are freed when nothing uses them. `nil` takes no space.

**Contracts leave no code.** `requires`, `ensures`, `invariant` and `assert`
are proven before running (D20), so the VM never evaluates them.

**What it still checks:** overflow, division by zero, ordering a NaN and
10,000 nested calls. Its errors have the same code, message and position as
the tree-walker's.

**Those checks stay, even when they could be proven unnecessary.** D12 planned
to drop them. We measured the most that could give, removing *all* of them:
up to a quarter less time in a loop of pure `Int` arithmetic, and nothing in
the other four benchmarks. In a VM, reading each instruction costs more than
checking it, and starting Z3 to prove it costs more than it saves. It goes to
native code (D25), where a check is a large part of an addition.

**Speed.** On an Apple Silicon Mac, against the tree-walker:

| Benchmark | Tree-walker | VM | Faster |
|-----------|------------:|---:|-------:|
| calls     | 487 ms | 25 ms | 19x |
| loops     | 410 ms | 18 ms | 23x |
| primes    | 296 ms | 25 ms | 12x |
| floats    | 485 ms | 28 ms | 17x |
| strings   |  76 ms | 14 ms |  5x |

The programs are in `benchmarks/`.

**Tests.** Every program in the tests runs in both, and so do random programs
that mix every type with blocks, assignments and jumps in the middle of
expressions. Output and errors must be identical.

*Why:*

- **The tree-walker in the REPL:** it already keeps variables from one line to
  the next, and nobody types a program where speed matters.
- **No `unsafe` code:** Rust checks every register access. It costs some
  speed, but a compiler bug can't corrupt memory.
- **Strings apart:** it needs no garbage collector and doesn't decide the
  memory model of collections, which is still open (Q10).

### D23 — Lists *(2026-12-23, resolves Q8 and Q10, and Q6 for lists)*

**A list is a value.** `let b = a` gives `b` its own list: changing one never
changes the other, exactly as with an `Int`. The same goes for passing a list
to a function or returning it. Only a `var` can change.

```
var a = [1, 2, 3]
let b = a
a[0] = 9
print b  # [1, 2, 3]
```

*Why:* with shared lists, as in Python, a function could change a list that
somebody else holds, and every contract would have to say which lists it
leaves alone. With values there is nothing to say, the verifier needs no model
of memory, and an agent can read a function without wondering who else holds
its data.

**It is still fast.** Copies share their items until one of them changes
(reference counting, no garbage collector). When nobody else holds the list,
which is the usual case, a change is made in place. There can be no cycles, so
memory is always freed.

**Types and literals.** `[Int]` is a list of Ints, and `[[Int]]` a list of
those. Every item has the same type, and it can't be `nil`. An empty list
takes its type from where it goes (an argument, a `return`, an assignment). If
nothing says it, the declaration does:

```
var found: [Int] = []
```

So `let` and `var` accept a type, which amends D11. It is needed only there.

**Operations**, and nothing else for now:

| Code | What it does |
|------|--------------|
| `xs[i]` | the item at `i`, from 0 |
| `xs[i] = v`, `grid[i][j] = v` | change one item |
| `xs + ys` | a new list; `xs = xs + [v]` adds an item in place |
| `xs == ys` | the same items in the same order (Q8) |
| `len(xs)` | how many items |

There are no methods: `+` already joins strings, and one way to add an item is
enough. A negative index is an error, not a position from the end: in a proof,
an index that is wrong by one must not become a valid one.

**An index out of range stops the program** (`E306`), like an overflow (D20):
the check stays, and what comes after may rely on having passed it. In a
contract, it must be proven.

**`for` has three forms:**

```
for x in xs { ... }       # each item
for i, x in xs { ... }    # each position and its item
for i in 0..n { ... }     # each Int from 0 to n - 1
```

A range exists only there; it isn't a value. The list and the ends of a range
are read once, before the first turn, so changing them inside doesn't change
the loop. The names can't be assigned.

The invariants of a `for` see the position, which goes from the start to the
end, both included: at the start of turn `i`, the items before `i` are done,
and after the last turn `i` is `len(xs)`. The item isn't in scope there, since
after the last turn there isn't one. The verifier already knows where the
position can be, so there is no need to write `0 <= i and i <= n`.

**`forall` and `exists`** go through the same things as a `for`, in contracts,
invariants and asserts:

```
fn max(xs: [Int]) -> Int
  requires len(xs) > 0
  ensures forall x in xs: x <= result
  ensures exists x in xs: x == result
```

What follows the `:` goes as far as it can: use parentheses to stop it before.
Every item is looked at, also when one has already decided the answer, so a
clause that fails for one of them (an index out of range) never holds.

**In the verifier**, a list is an array of items plus a size, and `forall` and
`exists` are the solver's own quantifiers. With them the solver can give up
more often (`E408`). When a clause with lists fails, Aura asks again for a
counterexample with short lists and small numbers.

**Speed**, on the same Mac as D22. Python 3 takes 26 ms and 20 ms in the same
two programs:

| Benchmark | Tree-walker | VM |
|-----------|------------:|---:|
| lists: sieves that grow and change | 1148 ms | 11 ms |
| grid: multiplying two 80 x 80 matrices | 244 ms | 17 ms |

*Left out for now:* taking part of a list, removing items, `len` of a string,
lists of functions, and `forall` in ordinary code.

### D24 — Maps *(2026-12-23, resolves Q6)*

A map holds a value for each key: `[String: Int]` is the type of a map from
Strings to Ints. It is a value, like a list (D23): a copy is independent, and
nothing is shared.

```
var ages = ["ada": 36, "alan": 41]
ages["grace"] = 85
if "ada" in ages { print ages["ada"] }
for name in keys(ages) { print name }
```

| Code | What it does |
|------|--------------|
| `m[k]` | the value of `k`, which must be there |
| `m[k] = v` | change the value of `k`, or add it |
| `k in m` | whether `k` is there |
| `len(m)` | how many keys |
| `keys(m)` | the keys, as a list |
| `m == n` | the same keys with the same values, in any order |

**Reading a key that isn't there stops the program** (`E307`), like an index
out of range. `k in m` asks first.

*Why not `nil`?* Then every read would be "an Int or nil", and Aura has no such
type: a missing key would turn into a type error far from the mistake, or
into a new kind of type only for this. And in a proof, "the key is there" is
a fact like any other: `requires k in m` gives it to the function, and the
branch of an `if k in m` has it.

*Why not a default?* A word that isn't in a count and one that was counted zero
times are different things, and a silent zero hides the difference.

**Keys** are `Int`, `String` or `Bool`. A `Float` can't be one, since a NaN
isn't equal to itself, and neither can a list or a map: nothing needs it yet.
Values can be of any type except `nil`.

**Order.** Keys keep the order they were added in, and changing a value doesn't
move its key. So a program prints the same every time, which a test or an
agent can rely on. `==` ignores the order, because two maps with the same
answers to every question should be equal. In a literal with a repeated key,
the last value wins, as if each pair had been assigned.

**An empty map** is `[:]`, and takes its type from where it goes, like `[]`.

**`keys(m)` is the only way to go through a map.** It gives a list, so `for`,
`forall`, `exists` and everything said about lists already work, positions
included. `for k in m` would need a second kind of `for` and leave a doubt
about what it gives. For the same reason `in` works only on maps: on a list it
would look at every item, which `exists` says better in a contract. `keys`, like `len`, can't be the name
of a function.

**In the verifier**, a map is the list of its keys, the position of each one in
that list, and an array with the values. `k in m` says that the position of
`k` is inside the list and that `k` is the key there, which needs no
quantifier. An assignment with a new key adds it at the end.

A claim about strings
usually only asks which ones are equal, so the solver first gets an unknown type
in their place; its own theory of strings gave up on a program as plain as counting
words.

**Speed**, on the same Mac. Python 3 takes 5 ms and 7 ms in the same two
programs:

| Benchmark | Tree-walker | VM |
|-----------|------------:|---:|
| words: counting words | 67 ms | 7 ms |
| memo: Collatz chains with known lengths | 224 ms | 3 ms |

*Left out for now:* removing a key, joining two maps, and `in` for lists.

### D25 — Our own native backend, after the library *(2026-12-23, resolves Q9)*

Stage 2 of D10 will be **our own**: it translates the bytecode straight to
machine code, one machine register per VM register as far as they go, with no
optimizer. First for Apple Silicon, then for x86-64 Linux. Anywhere else, the VM
keeps running programs, and it stays as what the native code is tested against.

We measured it before deciding, with the benchmarks made larger and every
check in place. "Own" is hand-written code of the kind a direct translation would
give, so the real one can be somewhat slower:

| | VM | Own | Cranelift | `clang -O2` |
|---|--:|--:|--:|--:|
| calls | 1555 ms | 106 ms | 197 ms | 91 ms |
| loops | 420 ms | 39 ms | 60 ms | 22 ms |
| primes | 519 ms | 42 ms | 51 ms | 39 ms |
| floats | 741 ms | 60 ms | 42 ms | 36 ms |

*Why not Cranelift:* it isn't clearly faster than that, it brings 39 packages to a
project with none, and building Aura would go from 4 seconds to a minute.
*Why not LLVM:* calling `clang` adds about 40 ms to each program, more than most of
ours take to run.

*What it costs:* `unsafe` code, whatever the choice. Today a compiler bug can't
corrupt memory; then it could. The random programs, compared with the VM, are
the defence.

Dropping the checks that are proven (D12) looked worth 13% to 33% more in these
measurements. With the real generator it is much less, and it was discarded (D28).

**The library comes first.** A program that can't read its data or turn a number into
text is limited by that, not by its speed, and every operation added after
the native backend has to be written twice.

### D26 — Text, conversions and input *(2026-12-23)*

Eight functions that Aura brings, like `len` and `keys`:

| Function | What it gives |
|----------|---------------|
| `str(x)` | any value as text, as `print` writes it |
| `int(x)` | the `Int` in a String, or a `Float` without its decimals |
| `float(x)` | the `Float` in a String, or an `Int` as a `Float` |
| `is_int(s)`, `is_float(s)` | whether `int(s)` or `float(s)` works |
| `split(s, separator)` | the parts of `s`, as a list |
| `join(parts, separator)` | the parts in one String |
| `input()` | the lines of the standard input, as a list |

```
for line in input() {
  for word in split(line, " ") {
    if is_int(word) { print "number " + str(int(word) * 2) }
  }
}
```

**What can fail stops the program, and there is a way to ask first**, as with
indexes and keys (D23, D24). `int("abc")` is `E308`, and `is_int` asks. With no
special result for a failure there is nothing to forget to look at, and a contract can
say it: `requires is_int(s)`.

**A number in a String** is written as in Aura, with an optional `-`: `"42"`, `"-7"`,
and for `float` also `"2.5"` and `"1e3"`. No spaces and no `+`. A number that
doesn't fit in an `Int` isn't one for `is_int`.

**Nothing converts on its own.** `"total: " + 3` is still an error, and its help
says `str`.

**`split` with an empty separator gives the characters**, so a String needs no
indexes, no length and no loop of its own: `split(s, "")` is a list, and lists
have all that. A character is a Unicode code point. Whatever the separator,
`join(split(s, x), x)` is `s`.

**`input()` gives all the lines at once**, without their line breaks. Calling it again
gives the same list, so it is a value like any other: the verifier needs no
notion of time, and a program with the same input does the same. The price is
that a program can't have a conversation; that isn't what agents write. In the
REPL, where the standard input is what you type, it is an error (`E309`).

**In contracts** they can all be used, except `input`. To the solver they are functions
of which it only knows what we tell it: that `int(str(n))` is `n`, that joining
undoes splitting, that `split` gives at least one part, and their result when
the arguments are written in the program. So it can prove what follows from
that, and a counterexample may be impossible; the error says so.

*Left out for now:* ordering Strings, upper and lower case, removing spaces, part of a
String or a list, files and the arguments of the command.

### D27 — How the native code works *(2026-12-23)*

The first backend of D25, for Apple Silicon. `aura run` turns the bytecode into machine
code in memory and jumps to it. It writes no file and needs no other program.

**Only numbers, jumps, calls and lists have machine code of their own.** What each other
instruction does is in one Rust function, `Runtime::apply`, which the VM uses for
everything and the machine code calls for the rest: maps, text, printing. The same goes
for the cases that are rare, such as an index out of range or a list with no room left.

*Why:* those operations take much longer than the call, so nothing is lost. There is one
place for each operation and for each error message, and a new function of the library
works in both on the first day. D25 feared having to write everything twice.

**One home per register.** Each number register of the bytecode has a machine register for
the whole function, or a place in memory when there are none left. The ones used most
choose first, and a loop counts as ten turns. The ones that are still needed after a call
go in registers that calls respect. There is no other optimization.

**Its own stack.** The 10,000 nested calls of `E304` need a known amount of memory, so
Aura reserves it before starting. Running out is not possible, and the limit is
the same as in the VM.

**What it relies on.** Rust doesn't promise where a list keeps its length or its items.
Aura looks at a real one at the start, and if anything isn't as expected, the VM runs the
program. The VM also runs the ones that don't fit: a function with more than 1 MB of
machine code.

**`aura run --vm`** runs a program in the VM. It is there to find out whether a
strange result comes from the machine code.

**Speed**, without starting the process and with the translation included:

| Benchmark | Tree-walker | VM | Machine code | Faster than the VM |
|-----------|------------:|---:|-------------:|-------:|
| calls     |  480 ms | 32.2 ms |  2.2 ms | 15x |
| loops     |  503 ms | 15.4 ms |  1.3 ms | 12x |
| primes    |  311 ms | 23.5 ms |  1.6 ms | 15x |
| floats    |  563 ms | 26.1 ms |  2.0 ms | 13x |
| lists     | 1356 ms | 10.5 ms |  1.0 ms | 10x |
| grid      |  231 ms | 15.7 ms |  4.1 ms |  4x |
| memo      |  164 ms |  2.9 ms |  1.5 ms |  2x |
| words     |   69 ms |  6.8 ms |  6.3 ms | same |
| text      | 1678 ms | 17.4 ms | 15.6 ms | same |
| strings   |   91 ms | 12.7 ms | 13.1 ms | same |

`fib(38)` takes 0.14 s of processor, and 0.12 s written in C with the same
checks and `clang -O2`. The last three spend their time creating strings and looking for
them in maps, which is Rust either way.

**Tests.** Every program that was compared with the tree-walker now runs in four ways: the
tree-walker, the VM, machine code, and machine code with one register of each
kind, which finds the mistakes of the cases with none left. After each run, every string
of the program must have one owner: with more, memory is never freed, and with
fewer, it is freed while in use. 19 mistakes made on purpose are all caught.

*Left for later:* x86-64 Linux (D29).

### D28 — Where a program can stop *(2026-12-23, changes D12)*

`aura check --stops` also reports every place where the program can stop with a runtime
error, with values that make it happen. If it reports nothing, it is proven that none
of those errors can happen, whatever the input.

```
error[E302]: `total / len(xs)` can divide by zero (len(xs) = 0, xs = [])
```

**What it covers:** integer overflow (`E301`), division by zero (`E302`), ordering a NaN
(`E305`), an index out of range (`E306`), a missing key (`E307`) and a conversion that
doesn't work (`E308`). It uses the code the error has at runtime. `E408` means the
solver could neither prove it nor find a case. As with contracts (D20), values that come
from a loop or a call may be impossible in practice, and an `invariant` or an `ensures`
settles it.

**What it doesn't:** too many nested calls (`E304`), input that isn't text (`E309`),
running out of memory, and never ending. The first and the last need a proof that
recursion and loops end. Since D37 there is one for loops.

**It is optional, and only in `check`.** Most programs that work can stop for some input:
`a + b` overflows unless something limits `a` and `b`. Requiring the proof would fill
every function with limits. `aura run` neither asks nor gets slower.

**One report per place.** After an operation that can stop, the code below takes for
granted that it didn't, as the verifier already did (D20). So one cause isn't reported
ten times.

**The runtime checks stay, proven or not.** D12 wanted to drop them to gain speed. Measured
with the real generator (D27), that isn't worth it:

| Benchmark | Without any check | Without the ones that can be proven |
|-----------|------------------:|------------------------------------:|
| calls     | 0% | 0% |
| floats    | 0% | 0% |
| grid      | 4% | 0% |
| lists     | 11% | 0% |
| primes    | 16% | 6% |
| loops     | 16% | up to 16% |

The processor predicts the jump of a check that never fails, so it costs almost nothing.
Asking Z3 costs about 10 ms to start and 8 ms per question, more than these programs
take to run. And a mistake in the verifier would become memory corruption, when today the
check is still there.

**Tests.** The random programs run on every small input. The first place where one stops must
be one that was reported. In programs without loops or calls, something that is reported must
also happen in one of the runs.

*Why do it at all:* a contract says what a function promises when it returns, and nothing about
whether it gets there. An agent wants to know which inputs break its program before anyone
finds them, and it gets them written down.

### D29 — Machine code for x86-64 *(2026-12-23)*

The second backend of D25. It works on Linux, and on Macs with an Intel processor, which
follow the same rules for calling functions. On anything else the VM still runs the
programs.

**One translator, two assemblers.** Turning each bytecode instruction into machine code
is the same work on both: where each register lives, what goes in a detour, who owns a
list. Only the last step changes. `translate.rs` asks for operations such as "add these
two and leave the result there", and `arm.rs` and `x86.rs` write them. What one machine
does in a special way (dividing, noticing an overflow, comparing with a NaN) is one operation for
the translator too, so it never asks which machine it is on.

*Why not a translator for each:* 900 lines twice, and every mistake to be found twice. The cost is
an extra copy between registers here and there on x86-64, whose instructions
write over one of their operands.

**Fewer registers.** x86-64 has 16 for integers and Arm has 31. Eight are left for the
program's integers, three of which survive a call. No float register survives a call, so a float that
is needed after one waits in memory.

**It needs SSE4.1** to round down, which every processor since 2008 has. Without it,
the VM runs the program.

**Tests on real machines.** GitHub Actions runs every test on Linux x86-64 and on Apple
Silicon at each push, including the random programs in the four ways of D27. An Intel Mac
runs them too.

**Speed** on a Linux machine of GitHub Actions, measured as in D27:

| Benchmark | VM | Machine code | Faster than the VM |
|-----------|---:|-------------:|-------:|
| calls     | 52.8 ms |  4.9 ms | 11x |
| loops     | 39.3 ms |  3.9 ms | 10x |
| primes    | 23.0 ms |  2.9 ms |  8x |
| floats    | 44.4 ms |  3.0 ms | 15x |
| lists     | 20.8 ms |  1.4 ms | 15x |
| grid      | 45.7 ms |  6.5 ms |  7x |
| memo      |  4.2 ms |  2.7 ms |  2x |
| words     | 16.4 ms | 16.1 ms | same |
| text      | 30.9 ms | 28.1 ms | same |
| strings   | 13.5 ms | 13.3 ms | same |

On Apple Silicon nothing changed: programs run as many instructions as before.

### D30 — What the first programs missed *(2026-12-24)*

Three agents that had never seen Aura wrote nine programs with only its skill. All nine
worked. This is the first part of what they had to work around: `%`, ordering strings,
sorting, removing and slices, and two mistakes in the tools. Structs and named
conditions, which they missed more, come later and each with its own design.

**`%` is the remainder of `//`.** `a == a // b * b + a % b` always holds, so the result has the
sign of `b`: `-7 % 3` is `2`. Only between two `Int`s. It stops the program when `b` is zero
and it never overflows.

*Why not with Floats:* no program needed it, and rounding breaks the equality above.

**Strings have an order**, character by character by their Unicode number: `"B" < "a"`,
and `"a" < "ab"`. It is the order that sorting bytes gives, it depends on no language or country,
and it is the same on every machine. It isn't how a dictionary sorts `"Ñ"`.

**`sort(xs)`** gives a new list, from smallest to largest. It takes a list of `Int`, `Float` or
`String`; a NaN stops the program, as comparing it does. A clause can use it. What the
verifier knows about the result: it is in order, and it has the items of `xs`, each one
as many times. Sorting by something else (the amount of an expense) waits for
structs (D31): today what is sorted is a number or a text, with nothing attached.

**`remove(m, k)`** gives the map without that key, and **`remove(xs, i)`** the list without the
item at that position. As when reading, a key or a position that isn't there stops the
program (`E307`, `E306`): `if k in m { m = remove(m, k) }`. The other keys keep their order.

*Why a function and not a statement:* a change is always `x = ...`, as with `xs = xs + [v]`. When
the value has no other owner it changes where it is, without a copy.

**`xs[a..b]`** gives the items from position `a` up to `b`, which is left out, as in `for i in a..b`.
Both ends are written always: `xs[1..len(xs)]`. It stops the program (`E306`) unless
`0 <= a <= b <= len(xs)`. In Python a slice that goes too far gives fewer items and nobody finds
out; here that would be the only access that hides a mistake. Only for lists: a string has no
positions (`split(s, "")` gives its characters). It can't be assigned.

**A long condition breaks at `and` and `or`.** A line can end in an operator, or start with
`and` or `or`; inside parentheses it can start with any operator. `aura fmt` writes

```
  ensures len(result) == len(xs)
    and forall i in 0..len(xs):
      result[i] == xs[len(xs) - 1 - i]
```

Until now it could only break inside the arguments of a call, and the only call was often `len`.

**In the solver.** `%`, slices and removing from a list are written out exactly. Removing
a key moves all the ones after it, and written out that way Z3 gave up; so it is a
function with facts about each position, which say the same. `sort` is a
function of which only the facts above are known, with the position each item comes from
and goes to, so that "it has the same items" needs no search. The order of strings is a
number for each one: that is enough for all that clauses ask, and avoids Z3's theory of
strings (D24). The numbers also say which made-up strings to show in a counterexample.

**Three mistakes, fixed.** The verifier didn't know that every part of `split(s, "")` is a
character and that there is at least one unless `s` is empty: it gave counterexamples that can't
happen. `--stops` said that `len(xs) + 1` can overflow, with a list that fits in no memory: now it
knows that a list takes 8 bytes for each item, and never more than 2^63. And when it
can't decide whether a number overflows, the advice now says first that it may be real.

### D31 — Structs *(2026-12-24)*

A struct is a value with named fields, each one with its type:

```
struct Expense {
  name: String
  amount: Int
}

var e = Expense(name: "bread", amount: 3)
e.amount = 4
print e  # Expense(name: "bread", amount: 4)
```

It is what the first agents missed most (D30). Without it, a function that finds a value and
where it ends returned `[value, position]`, and a list of expenses was two lists that nothing
kept together.

**The word is `struct`,** as in Rust, Go, C and Swift. Swift's is almost this one: it is made in
the same way and it is a value. `record` would suggest Java's, which can't change.

**It is a value**, like a list (D23): a copy is independent, a function can't change its caller's,
and only a `var` can change. `e.amount = 4`, `es[i].amount = 4` and `a.b.c = 4` change what is
inside.

**Making one takes every field, with its name.** There are no default values, and no making it by
position: in `Transfer("ana", "luis", 50)` nothing says who pays, and swapping two fields of the
same type goes unnoticed. The names can go in any order, since they say it all. The values are
worked out in the order they are written.

**Declaring one** is for the top level only, before or after its use, as with functions. Fields go one per
line; a comma after each one is also accepted, and `aura fmt` removes it. There has to be at least one,
and none can be `nil`. A field can hold a list, a map or another struct, but a struct can't hold itself, not
even inside a list: contracts about it would need to talk about any depth. That waits until
something needs trees.

**Operations.** `==` compares field by field, `str` and `print` write it as the program does,
and lists and maps can hold structs. A struct isn't ordered with `<`, and can't be the key of a map. There
are no methods: `area(r)`, as always.

**`sort(es, amount)`** sorts a list of structs by one field, an `Int`, a `Float` or a `String`.
Those with the same value keep the order they had, so sorting by name and then by amount
sorts by both. The second argument is the name of a field, never a variable; it is the only
place in Aura where a name means that. The alternatives were a function as a value, which Aura doesn't have
(D16), or the name inside a string, which looks like data.

**In contracts**, a field is used as in the code: `ensures result.amount >= 0`,
`forall e in es: e.amount > 0`. It always exists, so there is nothing to prove before reading
it. Making one also works in a clause.

**A loop forgets only the fields that it changes.** If its body only has `e.amount = ...`,
everything else about `e` is still known after the loop, with no invariant.

**In the solver** a struct is a datatype with one constructor. Two are equal if their fields are, each
with the equality of its type, so a NaN is still different from itself. A counterexample shows them
as the program writes them.

**When running**, a struct is like a list with its fields, shared until someone changes it.

*Left out for now:* default values, methods, conditions that a struct always meets (they come after
named conditions), matching on them, sorting from largest to smallest, and structs that contain
themselves.

### D32 — Predicates *(2026-12-24)*

A predicate is a condition with a name, to use in contracts:

```
predicate ordered(xs: [Int]) {
  forall i in 0..len(xs): forall j in i..len(xs): xs[i] <= xs[j]
}

fn insert(xs: [Int], x: Int) -> [Int]
  requires ordered(xs)
  ensures ordered(result)
```

One of the first programs written by an agent (D30) had to write out "this list is in order" six
times. That is noise for whoever reads the contracts, which is the part of a program that
has to be read, and one of the copies can be slightly different.

**The word is `predicate`,** as in Dafny, which agents know. It isn't a kind of `fn`: a
function is code that runs and can fail, loop or stop the program, and a clause is a formula (D19). Letting a
clause call functions would need to prove first that they always end.

**It holds one condition,** with everything a clause can have (D19) and other predicates. It sees
only its parameters, it is always a `Bool`, so it doesn't say so, and it has no contract of its own. Two
conditions are joined with `and`: on two lines, one of them could seem to be ignored.

**It is used only where a condition is proven:** `requires`, `ensures`, `invariant`, `assert`
and other predicates. Anywhere else it is an error (`E409`), as with `forall`: running one can go
through a list many times, and nobody would see it in the code.

**It can't use itself,** not even through another one (`E410`). Proving something about any depth
needs induction, which Z3 doesn't do.

**It means what it says, written there.** The verifier puts the condition in the place of its
name, with the arguments in the place of the parameters. So it proves exactly the same as with the
condition written out, and a condition that can't be worked out (`xs[i]` with an `i` out of range)
fails where the predicate is used, as if it were written there. Its Ints have no limits, as in
any clause. The alternative was to give it to the solver as a function with a definition: shorter
questions, but the solver has to decide when to look inside, and gives up more often.

**An error shows both.** The message has the clause as it is written, `ensures ordered(result)`, with
the values that break it, and the help says what the predicate means.

It is declared at the top level, before or after its use, and shares its names with functions and
structs. When running, `aura run` leaves nothing of it, as with the contracts. The REPL works it out.

*Left out for now:* names for numbers inside functions (`1000000000` written five times is the
same problem, but in ordinary code too), conditions that a struct always meets, and saying which part of
a predicate fails.

### D33 — Errors that say where to look *(2026-12-24)*

In the second trial, all three agents lost more time on `E408` than on anything else. It always
asked for an `assert`, and what was missing was usually a fact in an invariant or in the
`ensures` of a function.

**Origins.** The verifier forgets a value in two places: what a loop changes, and what a call
gives. Each forgotten value remembers which, and what is worked out from it does too. So an error
can name the contracts that a clause depends on, first those that say nothing about it:

```
say it in an `ensures` of 'next' (it has none about its result), or an `invariant` of the loop on line 3
```

`E408` says this, and so does the hint of the counterexamples that may be impossible (D20). It is
where a fact may be missing, not a promise that one is. It doesn't look at the conditions on the
way to the clause.

**Where it gave up.** `E408` also says whether it was when the loop starts, after a turn, in a
call, or for what the function returns on a line.

**The turn that breaks an invariant.** `E406` shows the values from before that turn: the position, the
item and the variables that the loop changes, but only those that the clause depends on.

**The same clause twice.** A clause that is already a fact holds, without asking Z3. It could give
up on it even so: a `forall` in an `assert` and the same one in the `ensures` were two different
formulas, because positions are named after their place in the source. Now they are compared
with the positions numbered. Z3 still gets the old names: giving it the new ones changed the order in which it
tries things, and it gave up on two programs that it used to prove.

### D34 — Asking in more than one way *(2026-12-24)*

A program of the first trial stopped being proven when milestone 13 added two facts about strings.
Nothing was wrong with them: in that program they said nothing at all. But the order in which Z3
tries things changed, and it got lost. Whether a hard question gets an answer depends a lot on
such details, so the same proof can come and go with changes that have nothing to do with it.

**When Z3 gives up on a contract, Aura asks again in four other ways**, each with a fifth of the
work: another way to choose the next case, using each `forall` sooner, and two other seeds. They
run at the same time, and the first one in the list that has an answer decides, so the same
program still gets the same answer on any machine (D20). A proof is a proof whichever way finds it,
and so is a counterexample.

Measured with the 40 programs of the trials, the examples and the benchmarks, and with copies
of them without one `assert` or one invariant (147 that compile): there were 43 `E408` and now there
are 17, 4 more programs are proven, and nothing was lost. A program that is proven at once takes
the same; one with an `E408` takes about a second more.

*Rejected:* leaving out the facts that say nothing. It fixes this program, by luck: what gets lost next
would be another one. More work for the first way: what it finds is often found by another with a
tenth of the work.

`check --stops` doesn't ask again: it has many more questions, and most of its unknowns are real.

### D35 — Values that may be missing *(2026-12-24)*

`Int?` is an `Int` or nothing, and nothing is `nil`:

```
fn find(names: [String], name: String) -> Int?
  ensures result == nil or 0 <= result and result < len(names)
{
  for i, other in names {
    if other == name { return i }
  }
  nil
}

let at = find(names, "ana")
if at != nil {
  print names[at]
}
```

Without it, the agents of both trials returned `-1` or `[-1]`, or a struct with a `found` field, and
nothing stopped the caller from using the `-1` as a position. Every language has this need, and
the two known mistakes are to let any value be missing (Java's `null`) and to ask for a
ceremony to take the value out.

**`T?` works with any type** that isn't one already: `[Int]?` is a list or nothing, and `[Int?]` is a
list where any item can be missing. There is no `T??`. A key of a map can't be missing.

**It has to be checked before using it.** `names[at]`, `at + 1` or giving `at` to a function that takes an
`Int` is an error before running (`E227`) until something says that it isn't `nil`. After that, the name
is a plain `Int`: there is nothing to unwrap and no second name. What says it:

- `if at != nil { ... }`, and the `else` of `if at == nil`;
- what comes after `if at == nil { return ... }`, or any branch that never gets to the end;
- the other side of an `and` or an `or`: `at != nil and at > 3`, `at == nil or at > 3`;
- the body of `while at != nil`, and what comes after `while at == nil`, if it has no `break`;
- a `requires`, an `assert` or an `invariant`;
- giving it a value: after `best = 3`, or an `if` with a value on both sides, `best` is an `Int`.

An `ensures` says nothing inside its own function, which still has to make it true.

It works for names and for their fields, `answer.steps`. An item of a list or the result of a call
needs a name first. A clause can't give names, and nothing changes while it is read, so there it works for
items too: `xs[i] == nil or xs[i] > 0`. It has to be the same index, written the same way. Changing a `var` forgets what was known of it, and a loop starts by
forgetting what its body changes.

**An `Int` can go wherever an `Int?` is expected,** and so can `nil`. Not a `[Int]` where a `[Int?]` is.
The type is never guessed from a `nil`: `var best = nil` can't hold an `Int` later, and
`if c { 5 } else { nil }` needs a type where it goes. It is `var best: Int? = nil`.

**Operations.** `==` and `!=` compare two `T?`, or a `T?` and a `T`: `nil` is only equal to `nil`. `print`
shows `nil`; `str` doesn't take it, because a text with a "nil" inside is almost always a mistake.
What is inside a `T?` can be changed in place where it surely isn't `nil`: `if lot != nil { lot.price = 3 }`.
Not in an item, `lots[i].price`, which has no name: copy it into a `var` and assign that.

**The known types come from the checker,** which writes down where a value becomes a `T?` and where
one is read as a `T`. The interpreter needs neither: its values already know what they are.

**In the solver** a `T?` is a datatype with two constructors, nothing and some value, so `result == nil or
result < len(names)` means what it says. The checker has already made sure that the value is there when it is
read.

**When running** it takes no memory of its own. It lives where lists and texts do, which can already be
empty: that is `nil`. A number sits there as it is.

`m[k]` still stops the program if `k` isn't in the map (D24). Returning `V?` would ask for a check even
where the program has just asked `k in m`, or the contract says so.

*Rejected:* a type `Option` with `Some(x)` and `None`, which needs `match` to take the value out and
gives everything two names. *Left out for now:* an operator with a value for when it is missing, `at ?? 0`
(an `if` does it), and types with several shapes, with `match`, which would be for errors too.

## D36 — Counterexamples with real texts

`int`, `is_int`, `float`, `is_float`, `split` and `str` have no definition for the solver, only some facts
(D26). It fills in the rest as it likes, so a counterexample could be impossible:

```
error[E404]: 'price' can break its `ensures result == nil or result <= 1000000` (result = 1000001) when text = "a"
```

In the third trial, two agents of three got one of these. One of them removed a contract that was true. The
other had a real mistake, but with a value that said nothing about it.

**A counterexample is checked with the real functions.** When there is one, Aura asks again, with two more
facts: each text is one of a few, and what the functions give for those is what they really
give. If there is a case, it is real as far as those functions go, and that is the one shown. If not, the
solver knows too little to say that the clause fails: it is `E408`, "every case it found is
impossible", and not `E404`.

**The texts to try come from the first case.** If it takes `text` for the number 1000001, `"1000001"` is
tried; if it splits `line` into `"add"` and that, `"add 1000001"`. With them go a few usual ones (`""`, `"0"`,
`"-1"`, `"a b"`) and the parts of all of them, up to 200. No text of more than a few characters would be
found by trying.

**More facts about numbers.** The clause above is true if the text has six characters at most, and
now it can be proven. For a text with `is_int` whose characters the program also looks at:

- with `n` characters, up to 18, the number is between `-10^(n-1)` and `10^n`;
- it is negative only if it starts with `-`, and the rest are digits;
- from 1 to 18 digits are always an `Int` that isn't negative.

These facts are only there in questions that mention both `is_int` and `split(s, "")`, so the others are the same
as before.

**What it doesn't do.** `join` isn't checked, nor `int` of a Float, nor what is said of every item with a
`forall`. There the hint still says that the values may be impossible. A case can also be impossible
because of a loop or a call, whose contract says too little (D20).

*Tested* with random clauses about two texts. What is proven has to be so for every text of a list, and every
counterexample without that hint has to break the clause when it runs. Of 500, 74 were proven, 342
had a real counterexample and in 84 the solver didn't know. In another run, it said 22 times that every case it
found was impossible, and one of those clauses could fail.

*Rejected:* giving Z3 the definition with its own `str.to_int`. Its theory of strings goes round in circles
with lists (D30), which is where `split` leaves the text.

## D37 — Loops that end

A `while` can go round forever, and nothing said so. `aura check --stops` accepted this, which hangs when two
people are each other's boss:

```
while boss != nil {
  people = people + [boss]
  boss = bosses[boss]
}
```

**A loop ends if some number goes down every turn and can't go below zero.** `aura check --stops` looks for it. If
it finds none, it is `E411`, "can't prove that this loop ends". As with everything that can stop a program
(D28), it is optional: a contract still only speaks of calls that return (D19).

**Nothing new to write.** Aura takes the numbers to try from the loop's condition and its invariants:

- the distance between the two sides of a comparison, and each side: `n - i`, `n` and `i` for `i < n`;
- what is left of a list that the condition looks at: `len(xs) - i` for `xs[i]`;
- a `Bool` of the condition, as 1 or 0, for `while pending`.

So an invariant is also the way to tell it: `invariant done <= 10000` makes it try `10000 - done`.

**More than one number.** A program that jumps back needs two: the jumps that are left and, if there was none, the
lines that are left. Aura keeps the numbers that never go up. If in every turn one of them goes down, the loop ends.
If not, it looks at the turns that leave them all as they were, and starts again with the other numbers.

**When there is no such number**, a `for` with a limit always ends, since its list and its range don't change (D23):

```
for _ in 0..len(bosses) {
  if boss == nil { break }
  people = people + [boss]
  boss = bosses[boss]
}
```

**It never says that a loop hangs.** The error has no values: Aura can't tell a loop that never ends from one that
it doesn't understand. It says which number it expected to go down, and on which line the turn that doesn't
lower it ends, which is what shows a `continue` that forgot `i = i + 1`.

**Recursion is left out.** One that never ends stops by itself at 10,000 calls (`E304`). So with nothing reported, a
program always finishes: it gets to its end or stops with one of the errors that `--stops` doesn't cover. It may still
take longer than anyone would wait.

**Not inside predicates.** An invariant that is a predicate gives no number to try: write that comparison by
itself. The same goes for a value of a `T?`, which can be `nil` when the turn ends.

*Tested* with random loops that change a few small numbers in any way, some of them one inside another. Every one
that is proven has to end when it runs with every small input. Of 2,400, about 790 were proven and all of them
ended; about 250 end and Aura can't prove it, and about 950 don't end. The rest had an invariant that
isn't true.

*Measured* on the 20 `while` loops that the agents wrote in the three trials: 14 are proven as they are,
and the other 6 go through a graph and were accepted once written with a `for`.

*Rejected:* a `decreases` clause, as in Dafny. With the numbers taken from the invariants it would say nothing that an
`invariant` can't. *Also rejected:* asking for it in every `check`: a small script would have to prove
things that nobody needs.

## D38 — Sums in contracts

A clause could not add up a list or count its items. A function that gives the units left of an item could only
promise something vague:

```
fn units_in_stock(lots: [Lot], item: String) -> Int
  ensures result >= 0
  ensures forall lot in lots: lot.item != item or lot.units <= result
```

Four programs were written in Python and in Aura, and the same 61 mistakes were planted in both. Python's tests caught
between 57 and 59, and Aura's contracts, 48. In all four programs, something central was left without a promise for this
reason, and it explains three of the mistakes that got through.

```
fn units_in_stock(lots: [Lot], item: String) -> Int
  ensures result == sum(lot.units for lot in lots if lot.item == item)
```

**Python's form,** which everyone who reads Aura knows. What comes after `for` is the same as in a `for` or a
`forall`: `x in xs`, `i, x in xs` or `i in a..b`. The `if` is optional.

**Counting is adding ones:** `sum(1 for tool in tools if tool.lent)`. With a `count` besides there would be two ways to say it.

**Only Ints.** The sum of some Floats depends on the order, so a loop that adds them in another one would break a promise
that looks true. As in any clause, the Ints have no limits (D19).

**Only in contracts,** as `forall` (`E409`). Ordinary code has loops, where an overflow has a line to point to.

**`sum` is still a free name.** It only means this when a `for` comes inside its parentheses.

**What the solver is told.** It knows nothing of sums, and it can't do induction. For every different sum in the
program (the same value and condition, about any list), there is a function of what it uses and of its two ends, with
these facts:

- it is 0 if it goes through nothing, and otherwise the sum up to the item before, plus the last one;
- it isn't negative, unless some item is, and the same goes for being less than another one;
- of two sums of the same kind with the same ends, either every item gives the same and so do they, or only one
  item is different and so is the difference, or there are two different items.

The first is what a loop needs, and the last is what a change needs: `lots[i].units = 0`, a new key of a map, or another item to
look for. All the facts are true, so they can't prove anything false.

Building it took a few more, each one only in the questions that need it: where lists are joined, cut or an item is
removed, a sum is the one of each part, wherever the part is now; `sort` doesn't change a sum that only
depends on the items; and two sums of different kinds are compared item by item, which also makes two ways
to write the same one equal.

**Counterexamples.** With facts about any list, the solver says "I don't know" instead of finding a case, and it takes a long
time to say it. So the first question doesn't look for one (it is Z3's `mbqi`): 20 wrong programs that took two minutes in all
take 17 seconds. Some proofs do need it, so the other ways of asking (D34) keep it. Then it is
asked with short lists, first of 2 items and then of 6, where a sum is written out item by
item (D36 does something similar with texts).

**Checked against the program that runs.** The facts are written by hand, and a wrong one would prove anything. Random
functions that change a list, with random clauses about sums, are proven and also run with small inputs: no
clause that was proven has failed. Of 236 clauses, 110 were false, and 108 of them came with a case. Of the
other 126, 87 were proven and 39 got no answer.

*Rejected:* a `sum(xs)` of a whole list for ordinary code. It is a loop of three lines, and what agents miss is the promise.
*Also rejected:* `sum lot in lots: lot.units`, like `forall`: it isn't clear where it ends in the middle of a formula.

*Left out for now:* calling a function inside a sum, as anywhere in a clause, and the highest and lowest of a list, which `forall` and
`exists` already say.

## Values (current)

| Type    | Notes                                   |
|---------|-----------------------------------------|
| Int     | signed 64-bit (`i64`), checked overflow |
| Float   | 64-bit IEEE-754 (`f64`)                 |
| String  | escapes `\n \t \" \\`                    |
| Boolean | `true` / `false`                        |
| Nil     | `nil`                                    |
| List    | `[1, 2]`, of type `[Int]`; a value, never shared (D23) |
| Map     | `["a": 1]`, of type `[String: Int]`; a value too (D24) |
| Struct  | `Point(x: 1, y: 2)`, of a type that the program declares; a value too (D31) |
| `T?`    | a value of type `T`, or `nil` (D35) |

**Truthiness:** none since D15. Conditions and `and` / `or` / `not` take a
`Bool`.

## Open questions (to decide, roughly in order)

- ~~**Q1 — Numbers**~~ → resolved by **D9**: `Int` (i64) + `Float` (f64),
  Python-style division, checked overflow.
- ~~**Q2 — Type system**~~ → resolved by **D8**: dynamic + strong now, static +
  strong type checker as a later milestone (path A now, B later).
- ~~**Q3 — Control flow**~~ → resolved by **D15**: `if`/`else if`/`else` as
  an expression, `Bool` conditions, `while` with `break`/`continue` and
  invariants, word operators, block scopes.
- ~~**Q4 — Functions**~~ → resolved by **D16**: `fn name(x: T) -> T`,
  result is the last expression plus early `return`, top level only, not
  values (for now), immutable parameters, no outside variables, positional
  calls.
- **Q5 — Error handling:** exceptions vs a `Result`-like value vs panics. So far,
  what can fail stops the program and there is a way to ask first (D23, D24,
  D26). Open until something can't be asked before, such as writing a file.
- ~~**Q6 — Collections**~~ → resolved by **D23** (lists) and **D24** (maps).
  Function values and lambdas (D16) stay out until something needs them.
- **Q7 — Naming conventions:** `snake_case` vs `camelCase`; keyword list.
- ~~**Q8 — Equality & ordering**~~ → resolved by **D17** and **D23**:
  structural, between values of one type or two numbers. Strings have an order
  since **D30**; lists and maps don't.
- ~~**Q9 — Native backend**~~ → resolved by **D25**: our own, after the library.
- ~~**Q10 — Memory model**~~ → resolved by **D23**: values that are never
  shared, with reference counting underneath.
- ~~**Q11 — Contract syntax**~~ → resolved by **D19**: `requires` /
  `ensures` clauses that are formulas over mathematical integers, no chained
  comparisons, `assert` for hints, quantifiers left for collections (Q6).

## Milestone alignment

Design decisions gate implementation. Milestones 2 (control flow, D15),
3 (functions, D16), 4 (the type checker, D17), 5 (the agent toolkit, D18),
6 (contracts at runtime, D19) and 7 (the verifier, D20) are done. Milestone 8
(the bytecode VM, D22) is done too. Milestone 9 brings
collections: lists (D23) and maps (D24). Milestone 10 is the library (D26), and
native code (D25, D27) is milestone 11. Milestone 12 is finding where a program can stop
(D28). The second half of milestone 11, x86-64, is designed in D29. Milestone 13, what the
first programs written by agents missed, is in D30 to D37. Milestone 14, contracts that add up, is in D38.
See [roadmap.md](roadmap.md).

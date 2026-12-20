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
`let`/`var` bindings take no annotation. There is no dynamic fallback.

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
  is dropped. When not proven, the runtime check stays.
- **No hand-written proofs.** The solver does the proving. When it can't, the
  author adds a hint, such as an `assert` inside the body, never a proof.
- **First subset:** `Int` and `Bool` arithmetic, `if`, and calls. Loops
  (with invariants) and recursion (with termination) come later.

*Out of scope*, unlike Rattle: a verified compiler, a formal model of the
processor, dependent types. Aura trusts its compiler and its solver.

*Why:* this is the core idea of Rattle (a program that doesn't run unless it
does what it promises) at a size one person can build. Proven contracts also
make programs faster, since a proven check is never executed.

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

Until the static type checker exists (milestone 4), the type rules above are
checked at runtime where possible: a non-`Bool` condition is a runtime error.
Rules about types that never run (both branches, using an `if` without
`else`) are enforced once the checker lands.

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
  when the verifier arrives (milestone 8).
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

## Values (current)

| Type    | Notes                                   |
|---------|-----------------------------------------|
| Int     | signed 64-bit (`i64`), checked overflow |
| Float   | 64-bit IEEE-754 (`f64`)                 |
| String  | escapes `\n \t \" \\`                    |
| Boolean | `true` / `false`                        |
| Nil     | `nil`                                    |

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
- **Q5 — Error handling:** exceptions vs a `Result`-like value vs panics.
- **Q6 — Collections:** lists, maps; literals, indexing, iteration. Also
  revisit function values and lambdas here (D16).
- **Q7 — Naming conventions:** `snake_case` vs `camelCase`; keyword list.
- **Q8 — Equality & ordering:** structural vs identity; comparing across types.
- **Q9 — Native backend:** Cranelift, LLVM or our own, and when it pays off
  over the VM (D10).
- **Q10 — Memory model:** garbage collection, reference counting or
  ownership. It decides speed, and how much the verifier must reason about.
- **Q11 — Contract syntax:** chained comparisons (`0 <= lo <= hi`),
  quantifiers over collections (`forall`), how hints are written (D12).

## Milestone alignment

Design decisions gate implementation. Milestone 2 (control flow) is done
(D15); milestone 3 (functions) is unblocked by D16. See
[roadmap.md](roadmap.md).

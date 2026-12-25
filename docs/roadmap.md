# Roadmap

Aura grows in small, self-contained milestones. Each one should leave the
language in a working, runnable state.

## Milestone 1 — Expressions and variables ✅ (done)

- Values: `Int` (i64), `Float` (f64), strings, `true`/`false`, `nil` (D9)
- Arithmetic `+ - * /` and `//` with precedence, promotion, and grouping
- Comparisons `< <= > >= == !=`
- Unary `-` and `!` (`!` replaced by `not` in milestone 2)
- String concatenation with `+`
- Variables (`name = value`; `let` / `var` since milestone 2)
- `print`
- `#` comments
- REPL and file execution

## Milestone 2 — Control flow ✅ (done)

Designed in D15.

- [x] `if` / `else if` / `else` as an expression
- [x] `Bool`-only conditions; remove truthiness
- [x] `and` / `or` (short-circuit) and `not`, replacing `!`
- [x] `while` loops, evaluating to `nil`
- [x] `break` and `continue`
- [x] `invariant` on loops, checked at runtime
- [x] Blocks and lexical scopes, with shadowing in inner blocks
- [x] Echo the value of bare expressions in the REPL
- [x] `let` / `var` bindings (D4), needed for block scopes
- [x] Multi-line blocks in the REPL
- [x] Update the language guide (truthiness and `!` sections)
- [x] End-to-end tests (`cargo test`)

## Milestone 3 — Functions, typed ✅ (done)

Designed in D16.

- [x] Decide Q4 (function syntax beyond typed signatures)
- [x] `fn` declarations at the top level, with typed parameters and an
      optional `-> Type`
- [x] Calls before the declaration (functions are collected before running)
- [x] Result is the body's last expression; `return` for early exit
- [x] Immutable parameters; a function sees only its parameters and the
      other functions
- [x] Positional calls; argument count and types checked at runtime
- [x] Return value checked against the declared type at runtime
- [x] Recursion, with a clear error when calls nest too deep
- [x] Reject `fn` inside a block or function, and `return` outside a function
- [x] Update the language guide and grammar
- [x] End-to-end tests and `examples/functions.aura`

## Milestone 4 — Static type checker ✅ (done)

A new pass between the parser and the backend (D11), designed in D17.

- [x] Type inference inside function bodies
- [x] Move the milestone 1 dynamic core to static types
- [x] Type-error diagnostics, every error in one run
- [x] Both `if` branches agree; an `if` without `else` has no usable value
- [x] `return`, `break` and `continue` fit any type
- [x] Comparing different types is an error (except numbers)
- [x] The REPL checks each input against earlier ones
- [x] Update the language guide and the architecture

## Milestone 5 — Agent toolkit, first cut ✅ (done)

Early, so agents can write Aura while the rest is built (D14), designed in
D18. Three parts, one commit each.

Part 1 — diagnostics and commands:

- [x] Line and column on every token and AST node
- [x] Stable error codes (`E1xx` syntax, `E2xx` types, `E3xx` runtime),
      listed in [errors.md](errors.md); tests check every code is listed
      and every example gives its code
- [x] Rust-style errors with the source line and a `help:` line
- [x] `--json` diagnostics
- [x] `aura run`, `aura check`, exit codes `0` / `1` / `2`

Part 2 — the formatter:

- [x] `aura fmt` and `aura fmt --check`, with no style options
- [x] Comments kept; signatures and calls wrapped past 100 characters
- [x] Tests: formatting is idempotent and keeps the program the same
- [x] The examples are formatted, and a test keeps them so

Part 3 — the skill and program tests:

- [x] The Aura Agent Skill in `skills/aura/SKILL.md`
- [x] A test that checks every code example in the skill, the guide and the
      README, and that they are formatted
- [x] Program tests in `tests/programs/` (`.out` and `.err.json`), plus the
      examples running cleanly

## Milestone 6 — Contracts at runtime ✅ (done)

Stage 1 of D12, designed in D19.

- [x] Decide Q11 (contract syntax details)
- [x] `requires` / `ensures`, with `result`
- [x] Contracts checked on function entry and on every way out
- [x] Contracts and invariants can't run code, and use mathematical integers
- [x] Errors with the broken clause and its values
- [x] `aura fmt` lays out contracts

## Milestone 7 — Contracts proven at compile time ✅ (done)

Stage 2 of D12, designed in D19 and D20.

- [x] Translate functions and contracts to Z3: `Int`, `Bool`, `Float`,
      `String`, `if`, calls, `return`
- [x] Modular verification: calls use the callee's contract
- [x] `assert` as a hint for the solver
- [x] Loops with invariants, `break` and `continue`
- [x] Several `invariant` clauses per loop (D21)
- [x] Counterexamples in diagnostics, and a different error when the solver
      gives up
- [x] `aura check` and `aura run` verify
- [x] Broken versions of the test programs, which must not prove
- [x] Random programs, to compare the verifier with the interpreter
- [x] [A page](guarantees.md) on what Aura guarantees and what it trusts

## Milestone 8 — Bytecode compiler and VM ✅ (done)

Stage 1 of D10, designed in D22. The tree-walker stays as the reference
implementation and runs the REPL.

- [x] Bytecode format and VM in Rust
- [x] Compiler from the AST to bytecode
- [x] Differential tests: VM output and errors must match the tree-walker,
      also on random programs
- [x] Benchmarks: 5 to 23 times faster
- [x] Measure what dropping proven checks would give: too little in a VM, so
      it moves to native code

## Milestone 9 — Richer data (done)

Lists, designed in D23:

- [x] Decide Q10 (memory model): values that are never shared
- [x] Lists: literals, indexing, changing an item, `+`, `==`, `len`
- [x] `for` over a list, its positions or a range, with invariants
- [x] `forall` and `exists` in contracts, proven
- [x] Small counterexamples
- [x] Random programs with lists, for the verifier and the VM

Maps, designed in D24:

- [x] Decide what reading a missing key does: it stops the program
- [x] Maps: literals, reading, changing and adding keys, `in`, `keys`, `len`,
      `==`, in every stage
- [x] Contracts about maps, proven, with small counterexamples
- [x] Clauses about strings without Z3's theory of strings, which gave up on them
- [x] Random programs with maps, for the verifier and the VM

## Milestone 10 — Library (done)

Designed in D26:

- [x] `str`, `int`, `float`, `is_int`, `is_float`
- [x] `split` and `join`
- [x] `input`
- [x] All of them in contracts, except `input`

## Milestone 11 — Native code (done)

Stage 2 of D10, designed in D25.

- [x] Decide Q9 (native backend): our own
- [x] Native backend for Apple Silicon (D27)
- [x] Native backend for x86-64, on Linux and Intel Macs (D29)
- [x] Every test on the three machines at each push
- Discarded: dropping the runtime checks that are proven. It gained nothing in
  most programs (D28)

## Milestone 12 — Where a program can stop (done)

Designed in D28:

- [x] `aura check --stops`: overflow, division by zero, index out of range, missing
      key, failed conversion and ordering a NaN, proven or shown with values
- [x] Several questions to Z3 at once
- [x] Random programs, compared with running them on every small input

## Milestone 13 — What the first programs missed (done)

Three agents that didn't know Aura wrote nine programs with only its skill. All of them
worked, and this is what they had to work around.

Library and fixes, designed in D30:

- [x] `%`, the order of strings, `sort`, `remove` and slices, in every stage and in
      contracts
- [x] Long conditions that break at `and` and `or`
- [x] Facts that the verifier missed about `split(s, "")` and the length of a list
- [x] The gaps in the skill

Structs, designed in D31:

- [x] Values with named fields, in every stage and in contracts
- [x] `sort` by a field
- [x] A loop that only forgets the fields it changes
- [x] Random programs with structs, for the verifier and the VM

Predicates, designed in D32:

- [x] Conditions with a name, to use in contracts and in other predicates
- [x] Errors that say what they mean
- [x] Random programs with clauses moved to predicates, which must give the same

The same trial again, with three other agents and nine other programs:

- [x] All nine worked. The three agents used structs and predicates without being asked, and
      nobody needed parallel lists or repeated a condition
- [x] A question that Z3 refused, when a clause was about only one field of a struct

What the second trial missed, designed in D33:

- [x] `E408` that says where a fact may be missing: the loops and calls that the clause depends
      on, and the variables that no invariant talks about
- [x] A clause already proven settles the same clause written again
- [x] The values before the turn that breaks an invariant, in `E406`
- [x] Asking Z3 in other ways when it gives up, so that proofs don't come and go (D34)

Values that may be missing, designed in D35:

- [x] `Int?`: a value or `nil`, which can't be used until it is checked, in every stage and in
      contracts
- [x] Random programs with them, for the verifier and the VM, and others that use them without
      care, to look for a `nil` that the checker lets through

A third trial, with three other agents and nine other programs:

- [x] All nine worked, with 100 hidden inputs each. All of them used `T?` without being asked, and
      nobody returned a `-1` for "not found"

What the third trial missed:

- [x] Counterexamples with real texts, and what the characters of a text say of its number (D36)
- [x] Checking an item for `nil` in a clause: `xs[i] == nil or xs[i] > 0`
- [x] Changing something inside a `T?` that has been checked
- [x] `E408` about an `exists` that asks where the item is
- [x] The gaps in the skill
- [x] Loops that never end, which `--stops` accepted (D37). The three agents missed it

## Milestone 14 — Contracts that add up

The same 61 mistakes were planted in four programs in Python and in Aura. Python's tests caught between 57 and 59, and
Aura's contracts, 48. No mistake got past both.

Sums, designed in D38:

- [x] `sum(lot.units for lot in lots if lot.item == item)` in contracts, in every stage
- [x] Proven through loops, changes, `sort`, `remove`, slices and maps
- [x] Counterexamples with short lists
- [x] Random programs with sums, for the verifier
- [x] The mistakes that got through for lack of them, planted again

The three mistakes that needed a sum are caught now, two of them with a real case. On the way, Z3 turned out to
have loops where it never looks at its own time limit, so Aura stops it from outside.

Where to put what a program promises, with no change to the language:

- [x] The guide and the skill say it: a function does the work of each line and returns what to print, and the loop only
      prints it
- [x] Two new agents wrote two of the programs again. Of the same 31 mistakes, planted there, every one breaks an
      `ensures`

What is still accepted: mistakes in the loop that prints, and in the function that sends each command to its own one, such as
two arguments swapped. Nine of those were planted and none was rejected. An example of input and output catches seven.

## Known problems

- [ ] In the REPL, deep recursion inside nested blocks and expressions can
      overflow the native stack and crash before the 10,000-call limit reports
      `E304`. Seen in debug builds. `aura run` isn't affected: the VM doesn't
      use the native stack for calls, and machine code has one of its own.

## Ideas parking lot

Things worth considering later, no commitment:

- Names for numbers that functions can see, such as a limit used in several contracts
- Conditions that every value of a struct meets
- Saying which part of a predicate fails
- Types with several shapes, and pattern matching
- A module / import system
- Recursion with termination proofs
- `words(s)`: the parts between spaces, however many there are
- Upper and lower case, removing spaces
- Sorting from largest to smallest
- "If a then b" in clauses
- Calling the program's own functions in contracts, about calls that have returned. Tried by hand and it works, but
  the one planted mistake that seemed to need it is also caught if the function returns how it got to its result
- Proving that every item of a list still meets a condition with multiplications of variables after adding one more
- A copy of a struct with some fields changed
- Faster lists of structs: copying one costs about ten times more than one of `Int`s, because
  each struct is on its own in memory
- A limit on the lines of `input()`, so that counting them can't overflow for `--stops`
- Examples of input and output next to the program, that `aura check` runs
- Stopping the program with a message when its input is wrong
- Files, and the arguments of the command
- Joining strings where they are: `s = s + t` in a loop copies `s` each time
- Knowing without an invariant that `xs[i] = v` keeps the length of `xs`

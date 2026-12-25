# Architecture

Source text becomes a tree of nodes (the AST). The tree is checked and
verified, compiled to bytecode, and the bytecode runs as machine code, or in a
virtual machine where Aura can't write machine code yet.
The REPL runs the tree directly, with a **tree-walking interpreter** that is
also the reference the other two are tested against. See [design.md](design.md) for
the reasons.

## The pipeline

```
source text
    │ Lexer
    ▼
  tokens
    │ Parser
    ▼
   AST ──▶ Checker ──▶ type errors (all at once)
    │         │ ok
    │         ▼
    │      Verifier ◀──▶ Z3 ──▶ contract errors
    │         │ ok
    ▼         ▼
      Compiler ──▶ bytecode ──▶ machine code ──▶ output, or a runtime error
                          └───▶ VM ─────────────────┘
```

In the REPL, the AST goes from the checker straight to the interpreter.

## Modules

| File                  | Responsibility                                            |
|-----------------------|-----------------------------------------------------------|
| `src/token.rs`        | The `Token` enum — the vocabulary of the language.        |
| `src/lexer.rs`        | Scans characters into tokens. Handles numbers, strings, identifiers, operators, comments, and newlines. |
| `src/ast.rs`          | The `Expr` node type, plus `Function`, `Struct`, `Predicate`, `Param` and `Type`. Everything is an expression (D2), so there is no statement type. |
| `src/parser.rs`       | Recursive-descent parser: tokens → AST. Encodes operator precedence. |
| `src/checker.rs`      | Static type checker (D17): infers the type of every expression and collects all type errors before anything runs. |
| `src/contract.rs`     | Contract clauses (D19): what they may contain, and how they are evaluated, with exact integers. |
| `src/verifier.rs`     | The verifier (D20): turns each clause that must hold into a question for the solver. |
| `src/solver.rs`       | Runs `z3`, asks the questions and reads the answers and counterexamples. |
| `src/diagnostic.rs`   | Positions and spans, the error codes, and how errors print: for people (Rust style) or as JSON. |
| `src/fmt.rs`          | `aura fmt`: prints the AST back out in the one layout, putting the comments back in place. |
| `src/compiler.rs`     | From the AST to bytecode (D22): picks registers and typed instructions. |
| `src/bytecode.rs`     | The instructions, and what a compiled program is. |
| `src/object.rs`       | Strings, lists, maps and structs as the VM and the machine code hold them. |
| `src/runtime.rs`      | What each instruction does, except jumps, calls and returns. |
| `src/vm.rs`           | Runs bytecode: follows the jumps and the calls. |
| `src/native.rs`       | Native code (D27): the memory it runs in, and what it calls in Rust. The only module with `unsafe`. |
| `src/native/plan.rs`  | Which machine register each number register gets. |
| `src/native/translate.rs` | From bytecode to machine code. |
| `src/native/arm.rs`, `src/native/x86.rs` | How each machine writes every operation, bit by bit, and what its registers are for. |
| `src/native/asm.rs`   | What both have in common: conditions and labels. |
| `build.rs`            | Says whether there is machine code for the target, as `cfg(native)`. |
| `src/interpreter.rs`  | The tree-walker, for the REPL and the tests: walks the AST and evaluates it. Owns the variable environment and the `Value` type. |
| `src/main.rs`         | CLI entry point: file runner and REPL.                    |
| `src/tests.rs`        | End-to-end tests: Aura source in, printed output or error out (`cargo test`). |
| `src/verifier_tests.rs` | Programs that must prove, broken versions that must not, and random programs. |
| `src/vm_tests.rs`     | The VM and the machine code against the tree-walker, also on random programs, and the benchmark. |
| `tests/cli.rs`        | Tests of the `aura` command: subcommands, `--json` and exit codes. |
| `tests/programs.rs`   | Runs every program in `tests/programs/` and compares its output and diagnostics with the `.out` and `.err.json` next to it. |
| `skills/aura/`        | The Aura Agent Skill. Its examples are checked by `src/tests.rs`. |

## Key design points

### Structs and predicates are known before parsing

`P(x: 1)` makes a struct and `f(x)` calls a function, and a type can be used before its
declaration. So the parser first looks for every `struct NAME` in the tokens and creates its
`Struct`, still empty. There is only one for each declaration, kept until the end, and types
point to it: two structs are the same type if they are the same one. The REPL hands the ones it knows
to the parser of the next input.

Predicates (D32) are found in the same way, so `ordered(xs)` already points to its `Predicate` in
the tree. The verifier and the evaluator of clauses go into it from there, with the arguments
as the only names. The compiler never sees one.

### What can be `nil` is decided by the checker

It keeps a list of the variables and fields that aren't `nil` at each point (D35): a condition adds to
it, an assignment takes from it, and after an `if` only what both sides agree on stays. A loop starts
without what it changes on any turn. The result goes in the tree, in `Expr::change`: here a `T`
becomes a `T?`, or here a `T?` is read as a `T`. The verifier and the compiler obey it and check
nothing again, so a mistake there would read a number where there is none. A test writes
programs that use what may be `nil` without any care, and runs the ones the checker takes.

A block or an `if` keeps its own type as long as it can (`as_it_comes`): it becomes a `T?` as a whole, and that is how
the checker knows that `if x != nil { x } else { 0 }` is never `nil`.

### Newlines are significant

The lexer emits a `Newline` token to separate items (runs of blank lines
collapse into one). This is what lets Aura drop semicolons, Python/Ruby style.

### Precedence lives in the parser

Each precedence level is its own function in the parser (`or`, `and`, `not`,
`equality`, `comparison`, `term`, `factor`, `unary`, `index`, `primary`), each calling the next one
up. Higher-precedence operators are parsed deeper in the tree, so they bind
tighter. This is the standard recursive-descent technique.

### The environment

Bindings live in a stack of scopes, one `HashMap` per open block, innermost
last. Each binding records whether it was declared with `let` or `var`. A
lookup walks from the innermost scope outwards, which is what lets an inner
block hide an outer name. The outermost scope is global and survives between
REPL inputs.

Functions live apart from the scopes, in their own table: they are not values
(D16). `run` registers every top-level `fn` before executing anything, which
is why a call can come before its declaration. A call evaluates the arguments
in the caller's scope, then swaps the whole scope stack for a single frame
holding the parameters, so the body can't see the caller's variables. The
caller's scopes come back when the call ends, whatever happens.

### The type checker

The checker walks the whole AST once, with the same scope stack and function
table as the interpreter, but it holds types instead of values. Besides the
types a program can write, it has two of its own: `Never`, the type of
`return`, `break` and `continue` (they fit anywhere, because nothing comes
out of them), and `Unknown`, the type of something that already failed, which
is accepted everywhere so one mistake is reported once.

It also tracks whether each expression's value is used, which is what makes
an `if` without `else` fine as a statement and an error as a value.

In the REPL, the checker starts from the interpreter's global bindings and
functions, so it always agrees with what actually ran, even after an input
fails halfway at runtime.

The interpreter keeps its own runtime type checks: it is the reference
implementation, and a mismatch between the two would show up in its tests.

### Contracts

`contract.rs` evaluates `requires`, `ensures` and `invariant` clauses apart
from ordinary code, because they follow other rules: they can't run code, and
their integers are mathematical. It holds them in an `i128` and reports
`E405` when that overflows. The checker calls `contract::violations` before
typing a clause, so the evaluator only meets formulas.

A call evaluates every `requires` with the parameters as the only scope, runs
the body, and evaluates every `ensures` in the same scope plus `result`. A
`return` has been caught by then, so every way out is covered.

### The verifier

The verifier walks each function once, like the interpreter, but variables
hold formulas instead of values. Next to them it keeps a list of facts: the
`requires`, the condition of the branch it is in, what each call ensures. At
every clause that must hold it saves a question, "do these facts imply this
clause?", and then takes the clause as one more fact.

After an `if`, the two states become one: a variable that differs is worth
"this if the condition was true, that otherwise", and a fact from one branch
only counts when that branch was taken. This keeps the work proportional to
the size of the function, not to its number of paths. A path that ends in
`return`, `break` or `continue` has no value (`None`), so it drops out of the
join.

At a loop, every variable it assigns becomes unknown, and the invariant is
the only thing known about it. The body is then walked once, for any turn. A
`for` also has a position, unknown but between the start and the end.

A list is an array plus a size (D23): `xs[i] = v` is a `store`, adding known
items is one `store` each, and joining two unknown lists is a `lambda`. A
list written as `[a, b]` keeps its items apart, so comparing it with another
one or indexing it with a number needs no quantifier. What the array has
outside the size is never looked at.

A map is the list of its keys, an array with the position of each key in that
list, and an array with the values (D24). `k in m` asks whether the position of
`k` is inside the list and `k` is there, with no quantifier. The arrays also say
something about keys that aren't there, which means nothing.

A struct is a datatype with one constructor (D31). Like a list written as `[a, b]`, one whose
fields are known one by one keeps them apart, so reading a field gives its value and not a formula about
the whole struct. That is also how a loop forgets a field and not the rest: `changes` gives the
path of each assignment, and only what is at its end becomes unknown. The two sides of an `if` meet
field by field for the same reason.

A `T?` is a datatype too, with `none_` and `some_` (D35). When it is known which of the two it is, the
value is kept apart, like the fields of a struct.

The functions about text (D26) live in `builtin.rs`, which every stage shares. To
the solver they are functions without a definition, plus a few facts about each
call (`text_facts`). A test checks those facts against the real functions
with random strings. If the arguments are written in the program, the verifier
calls the real function and uses its result.

A counterexample can still give them results that they never give. So `verifier/texts.rs` asks again
for each one, with a few texts and what the real functions give for them (D36). The texts come from the
first counterexample: one that it takes for the number 1001 becomes `"1001"`, and one that it splits into
`add` and `1001`, `"add 1001"`.

When the solver gives up on a clause about lists or maps, Aura asks again with
at most two items in each one, written out one by one. That proves nothing, but
it often finds a case where the clause fails.

Z3's own theory of strings goes round in circles with lists and maps of
strings. So every question first goes with an unknown type `Text` in its
place, which only knows which strings are equal. That is enough unless the
question joins strings: then a proof still counts, and otherwise Aura asks
again with real strings. When the question orders strings (D30), `Text` is a whole
number: the ones written in the program get theirs in order, and `in_order` turns
the numbers of a counterexample back into strings with that order.

`sort`, and `remove` of a key, are functions with facts too, not definitions: see
`sorted_facts` and `removed_facts`. The facts only hold when the function works, so inside a
clause they go behind that condition.

Sums (D38) are in `verifier/sums.rs`. `value` takes out of each one what doesn't change from item to item, so
the same sum of two lists is one function with two arguments, and `declare` writes down what is true
of it. A question about sums goes first without looking for a case that fails (`models`), because
with those facts it takes long and finds none. The other ways do look, with less work. For a case, `short` takes
the facts away and writes every sum out, for lists of a few items.

Z3 has loops of its own where it doesn't look at the time. If it says nothing for a while, `solver.rs` stops it,
that question has no answer, and the rest go on in another process.

With `aura check --stops` (D28), every operation that can stop the program is one more
question, asked by `can_stop`. The facts it adds afterwards ("the sum fits in an `Int`")
are there with or without the option. These questions get fewer steps from the solver than
a contract does, because there are many more of them.

The same option asks whether each `while` ends (D37), in `verifier/ends.rs`. `numbers` takes the numbers to try from
the condition and the invariants. The verifier writes down their values as a turn starts and at every place where one
ends, with all that is known there, and `errors` asks if one of them goes down in every turn without
having been below zero. For the loops where none does, it looks for several that settle it together. The value at
the start is the one before the condition, since the condition can change something too.

The questions of the whole program are shared among up to eight `z3` processes, each
one separated from the next by `(reset)`. No answer depends on how they are shared. To prove a clause, Aura asks for values that meet the facts and
break the clause: "unsat" means there are none, so it is proven, and "sat"
comes with the counterexample.

The random programs run on every small input. The first clause that a run
breaks must be one that the verifier reported, since it proves each clause
relying only on the ones before. The same goes for the first place where a run stops,
with `--stops`.

To try the verifier on many more random programs than the tests do:
`AURA_FUZZ=600 AURA_SEED=7 cargo test random -- --nocapture`.

### The compiler and the VM

The compiler walks the AST once. Registers work like a stack: a variable
takes the next free one until its block ends, and a value needed on the way
goes above the variables and is released when it has been used. `expr` returns
where the value ended up, which avoids copies: reading a variable gives its
own register, and `x = x + 1` writes straight into `x`.

The delicate case is an expression that changes a variable that was already
read, as in `x + { x = 5  x }`. The left side is copied first if the right one
contains an assignment.

Conditions compile to jumps, not to values: `if a < b and c` needs no `Bool`
in a register. A loop's condition goes after its body, so each turn takes one
jump.

Numbers and objects (strings, lists, maps and structs) have separate registers. A list is
shared by every register that holds it, and a change copies it only if it has
another owner (`Rc::make_mut`). So a forgotten register would make every
change copy the whole list: the compiler emits a `Drop` when it releases a
register with a list, and a call empties its own registers when it returns.
For the same reason, `grid[i][j] = v` takes the row out, changes it and puts it
back. `xs = xs + [v]` has its own instruction.

A struct is a list of objects, one for each field, and a field with a number is an
`Object::Number`. The compiler knows every field's position, so
reading one checks nothing. `xs[i].name = v` takes the struct out of the list, as `grid[i][j] = v` does with the row.
Comparing needs the type, to know which numbers are Floats.

A `T?` lives in a register for objects, whatever `T` is (D35): `Object::Empty` is `nil`, a number is an
`Object::Number`, and the rest are as they were. So only numbers need an instruction to go in and out, and none
of them takes memory. The kinds without a pointer come first, so that sharing or dropping
an object still takes one comparison.

A map is two lists, its keys and its values, plus a hash table with the position
of each key, so `keys(m)` copies nothing. Reading `m[k]` takes two
instructions: one finds the position and the other reads the value. The hash
is a fast one that doesn't resist keys chosen to collide.

The VM keeps the registers of all calls in one array, and a call only moves
where its part starts. It uses no native stack, so deep recursion ends in
`E304`, never in a crash. Every instruction has a span next to it, which is
where a runtime error points.

### The machine code

`translate.rs` goes through each routine once and writes the machine code of one
instruction after another. It doesn't know which machine it is for: `arm.rs` and
`x86.rs` have the same operations with the same names (D29), and `native.rs` picks one.
The table at the top of each says what every machine register is for.

`plan.rs` runs before. It finds out which registers are still to be read at each
point (liveness), going backwards until nothing changes, and gives each one a home.
Every number register also has a slot in the stack, even if its home is a machine
register: `Runtime::apply` takes the registers as a slice, so before calling it the
operands are copied to their slots, and afterwards the result is brought back.

Objects stay in memory, in the same array of registers as in the VM. The machine code
counts the owners of a list itself, and calls Rust when the last one leaves.

What rarely happens is a *detour*: its code goes after the routine, so the normal path
has no jumps. If it calls Rust and comes back, it saves the registers a call destroys,
right there. A detour starts the instruction again from the beginning, so
nothing can change before the last point where one can leave.

An error ends the program from any depth: the code writes down what happened and goes
back to the stack of Rust, forgetting the calls in progress. Their
objects are in an array that Rust frees.

To add an instruction: write it in `Runtime::apply` and say in `Instr::numbers` which
registers it reads and writes. That is enough for both. If it matters for speed, give
it its own code in `translate.rs`. If that needs a new operation, write it in both
`arm.rs` and `x86.rs`. The result may go to the same register as any of the operands,
so read them all before writing it.

To compare the three on many more random programs, and to
measure them:

```sh
AURA_FUZZ=100000 AURA_SEED=7 cargo test --release random_programs_run -- --nocapture
cargo test --release benchmark -- --ignored --nocapture
```

A Mac with Apple Silicon can also try the code for x86-64, through Rosetta. One test at a
time, because when several threads free and reserve memory for code, Rosetta
sometimes runs the old one:

```sh
rustup target add x86_64-apple-darwin
cargo test --release --target x86_64-apple-darwin -- --test-threads=1
```

GitHub Actions runs every test on Linux x86-64, Apple Silicon and an Intel Mac.

### The formatter

`aura fmt` lexes with `tokenize_with_comments`, which keeps the comments
the parser never sees, parses, and prints the AST back out. Literals are
copied from the source by their span, so `1e3` and `"\t"` stay as written.
Each block, `if`, loop, call, list and map first tries its one-line form and falls
back to several lines when it doesn't fit in 100 columns or holds a comment.
Comments are written in source order: those before an item go above it, the
one at the end of its line after it, and any left at the end of a block
before its `}`. Nothing is dropped.

Before returning, it parses its own output and compares it with the
original: the AST without positions (spans print as `@line:col-line:col`
precisely so they are easy to strip) and the list of comments. If either
differs, the file is left untouched and the error says it is a bug.

### Call depth

The tree-walker uses the native stack for every nested call, so `main` runs it
on a thread with a 1 GiB stack (reserved, not used up front) and the
interpreter stops at 10,000 nested calls with a clear error.

### Errors

Every error is a `Diagnostic` (D18): a stable code, a span, a message and an
optional hint. The lexer records the span of every token and the parser
gives every AST node the span from its first token to its last, so any stage
can point at the exact source it is complaining about. Errors about a value
point at where the value comes from (`Expr::value_span`): the last item of a
block, not the whole block.

The lexer and the parser stop at their first error, the checker collects all
of them, and the VM and the interpreter stop at the first runtime error. `main` prints
them all to standard error, either in Rust's style (`diagnostic::render`) or
as one JSON document (`diagnostic::to_json`), and exits with `1`; a misused
command exits with `2`. Standard output only carries what the program
prints.

Inside the interpreter, `break` and `continue` travel the same way as errors:
evaluation returns a `Signal` (`Break`, `Continue`, `Return` or `Error`) that
passes up through blocks and `if`s until a loop (or, for `Return`, the
function call) catches it. The parser rejects a `break` or `continue` outside
a loop, a `return` outside a function and a `fn` inside a block before
anything runs.

The interpreter's own type checks report `E300`, an internal error: the
checker should have caught them first, so reaching one is a bug.

## Why this shape?

Each stage does one thing and can be tested alone, as in most language
implementations. Keeping the tree-walker next to the VM costs little and pays
for itself: two implementations that must agree catch mistakes that tests
written by hand miss.

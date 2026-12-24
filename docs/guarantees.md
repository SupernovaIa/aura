# What Aura guarantees

When `aura check` accepts a program, or `aura run` starts it, this is proven
for every possible input, not only the ones you tried:

- Every call meets what the function `requires`.
- Every time a function returns, what it `ensures` is true.
- Every loop `invariant` and every `assert` is true whenever it is reached.
- There are no type errors.

`aura check --stops` proves one thing more, when it reports nothing: the program
never stops with an overflow, a division by zero, an index out of range, a missing
key, a conversion that doesn't work or a NaN being ordered.

## What it doesn't guarantee

- **That the program ends.** A function that never returns never breaks its
  `ensures`, and neither does one that calls itself forever.
- **That it never stops with an error**, unless you ask with `--stops`. Even
  then, too many nested calls, input that isn't text and running out of memory can
  still stop it.
- **Anything you didn't write.** A function without an `ensures` promises
  nothing. A `requires` that no value can meet makes the rest of its contract
  meaningless: the function can never be called.
- **How long it takes, or how much memory it uses.**
- **The REPL.** It checks contracts as it runs, but proves nothing.

To trust a program you still need to read its contracts and the predicates they use, but not its
bodies.

## What you have to trust

- **Aura itself**: the parser, the type checker, the verifier's translation of
  the program, the compiler, the VM and the machine code. They are tested, not
  proven. Some of the tests write random programs, to check that the verifier's
  answers match what the programs do, and that the VM and the machine code do the
  same as a simpler interpreter.
- **The machine code in particular** (on Apple Silicon and x86-64). A mistake in it could
  corrupt memory, while the VM is written in Rust that can't. `aura run --vm`
  doesn't use it.
- **Z3**, the solver that does the proving.
- **The Rust compiler, the operating system and the processor.**

Rattle, which inspired Aura, trusts much less: it verifies its compiler down
to the machine code. That is out of scope here (D12).

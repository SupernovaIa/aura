# Language Guide

A tour of everything Aura can do today. Aura's syntax is inspired by Python and
Ruby: no semicolons, newlines separate statements, and `#` starts a comment.

## Running code

```sh
cargo run -- path/to/program.aura   # run a file
cargo run                           # start the REPL
```

In the REPL, type statements one per line. Press `Ctrl-D` to exit.

## Comments

Comments start with `#` and run to the end of the line.

```
# This is a comment
print "hi"   # trailing comments work too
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

Numbers come in two types: `Int` (signed 64-bit) and `Float` (64-bit). A number
literal is an `Int` unless it has a `.` or an exponent, in which case it is a
`Float` (`42` is an Int; `42.0` and `1e3` are Floats). Strings support the
escapes `\n`, `\t`, `\"`, and `\\`.

## Variables

Assign with `=`. No declaration keyword is needed, and a variable can be
reassigned to a value of any type.

```
count = 10
count = count + 1
name = "Aura"
```

Reading a variable that was never assigned is a runtime error.

## Arithmetic

The usual operators, with standard precedence, plus parentheses for grouping:

```
print 2 + 3 * 4        # 14
print (2 + 3) * 4      # 20
print -5 + 2           # -3
```

Arithmetic between two `Int`s produces an `Int`. If either operand is a `Float`,
the `Int` is promoted and the result is a `Float`:

```
print 2 + 3            # 5     (Int)
print 2 + 3.0          # 5.0   (Float)
```

There are two division operators:

```
print 10 / 4           # 2.5   -> / is always true division (Float)
print 10 // 4          # 2     -> // is floor division (Int here)
print 7.0 // 2         # 3.0   -> // on Floats floors to a Float
```

Dividing by zero is a runtime error, and `Int` overflow is a runtime error too
(rather than wrapping silently).

## Strings

The `+` operator concatenates strings:

```
greeting = "Hello" + ", " + "world"
print greeting          # Hello, world
```

`+` requires both operands to be the same kind (two numbers or two strings);
mixing them is a runtime error.

## Comparisons and booleans

Comparison operators return a boolean:

```
print 10 > 3            # true
print 5 <= 5            # true
print 2 + 2 == 4        # true
print "a" != "b"        # true
```

The `!` operator negates truthiness. Only `nil` and `false` are falsy;
everything else is truthy.

```
print !false            # true
print !nil              # true
print !0                # false  (0 is truthy)
```

## Printing

`print` evaluates an expression and writes it to standard output, followed by a
newline.

```
print "Area:"
print pi * r * r
```

## What's not here yet

Control flow (`if`/`while`), functions, and collections are on the
[roadmap](roadmap.md) but not implemented yet.

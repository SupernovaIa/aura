# Grammar

Aura's grammar as currently implemented, in a loose EBNF. Uppercase names are
terminals produced by the lexer.

## Lexical structure

```
INT        = DIGIT+
FLOAT      = DIGIT+ ( "." DIGIT+ )? EXPONENT?   -- has a "." or an exponent
           | DIGIT+ "." DIGIT+
EXPONENT   = ( "e" | "E" ) ( "+" | "-" )? DIGIT+
STRING     = '"' ( escape | any-char-except-quote )* '"'
IDENT      = ( ALPHA | "_" ) ( ALPHA | DIGIT | "_" )*
escape     = "\" ( "n" | "t" | '"' | "\" )
comment    = "#" ... end-of-line          (discarded)
NEWLINE    = "\n"                          (item separator)
```

Keywords (reserved, not usable as identifiers): `true`, `false`, `nil`,
`print`, `let`, `var`, `if`, `else`, `while`, `invariant`, `break`,
`continue`, `and`, `or`, `not`.

A lone `!` is a lexing error that points to `not` (D15); `!=` is fine.

## Syntactic grammar

Everything is an expression (D2). A program, and the inside of a block, is a
list of items separated by newlines; blank lines are ignored. The last item
of a block may be followed directly by its `}`.

```
program     = items EOF ;
items       = ( item ( NEWLINE+ item )* )? ;

item        = "print" expression
            | ( "let" | "var" ) IDENT "=" expression
            | IDENT "=" expression
            | "break" | "continue"              -- only inside a loop
            | expression ;
```

## Expressions

Listed from lowest to highest precedence. Each rule falls through to the next.

```
expression  = or ;
or          = and ( "or" and )* ;
and         = not ( "and" not )* ;
not         = "not" not
            | equality ;
equality    = comparison ( ( "==" | "!=" ) comparison )* ;
comparison  = term ( ( "<" | "<=" | ">" | ">=" ) term )* ;
term        = factor ( ( "+" | "-" ) factor )* ;
factor      = unary ( ( "*" | "/" | "//" ) unary )* ;
unary       = "-" unary
            | primary ;
primary     = INT | FLOAT | STRING | IDENT
            | "true" | "false" | "nil"
            | "(" expression ")"
            | block | if | while ;

block       = "{" NEWLINE* items NEWLINE* "}" ;
if          = "if" expression block ( NEWLINE* "else" ( if | block ) )? ;
while       = "while" expression ( "invariant" expression )? block ;
```

Binary operators are left-associative; unary operators are right-associative.
`not` binds looser than comparisons, as in Python: `not a == b` is
`not (a == b)`.

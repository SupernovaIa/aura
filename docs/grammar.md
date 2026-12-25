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
`print`, `let`, `var`, `if`, `else`, `while`, `for`, `in`, `invariant`,
`forall`, `exists`, `break`, `continue`, `and`, `or`, `not`, `fn`, `struct`, `predicate`, `return`, `requires`, `ensures`,
`assert`.

Type names in signatures are plain identifiers: `Int`, `Float`, `Bool`,
`String`, `Nil`, and the names of the structs. `len` is an ordinary identifier that already names a function.

A lone `!` is a lexing error that points to `not` (D15); `!=` is fine.

## Syntactic grammar

Everything is an expression (D2). A program, and the inside of a block, is a
list of items separated by newlines; blank lines are ignored. The last item
of a block may be followed directly by its `}`.

```
program     = items EOF ;
items       = ( item ( NEWLINE+ item )* )? ;

item        = "print" expression
            | "assert" expression
            | ( "let" | "var" ) IDENT ( ":" TYPE )? "=" expression
            | IDENT ( "[" expression "]" | "." IDENT )* "=" expression
            | "break" | "continue"              -- only inside a loop
            | "return" expression?              -- only inside a function
            | function | struct | predicate     -- only at the top level
            | expression ;

function    = "fn" IDENT "(" NEWLINE* params? ")" ( "->" TYPE )? NEWLINE* contract block ;
contract    = ( "requires" expression NEWLINE* )* ( "ensures" expression NEWLINE* )* ;
params      = param ( NEWLINE* "," NEWLINE* param )* ( NEWLINE* "," )? NEWLINE* ;
param       = IDENT ":" TYPE ;
struct      = "struct" IDENT NEWLINE* "{" NEWLINE* param
              ( ( NEWLINE | "," ) NEWLINE* param )* ","? NEWLINE* "}" ;
predicate   = "predicate" IDENT "(" NEWLINE* params? ")" NEWLINE*
              "{" NEWLINE* expression NEWLINE* "}" ;
TYPE        = ( "Int" | "Float" | "Bool" | "String" | "Nil" | "[" TYPE "]"
            | "[" TYPE ":" TYPE "]" | IDENT ) "?"? ;  -- IDENT: the name of a struct
```

Contract clauses, predicates, invariants and asserts are parsed as any expression; the checker then
limits what they contain (D19).

`T?` is a `T` or `nil` (D35). `Nil?` is an error.

Functions, structs and predicates are registered before the program runs, so they can be used before
the declaration.

## Expressions

Listed from lowest to highest precedence. Each rule falls through to the next.

```
expression  = or ;
or          = and ( "or" and )* ;
and         = not ( "and" not )* ;
not         = "not" not
            | equality ;
equality    = comparison ( ( "==" | "!=" ) comparison )* ;
comparison  = term ( ( "<" | "<=" | ">" | ">=" | "in" ) term )* ;
term        = factor ( ( "+" | "-" ) factor )* ;
factor      = unary ( ( "*" | "/" | "//" | "%" ) unary )* ;
unary       = "-" unary
            | index ;
index       = primary ( "[" expression ( ".." expression )? "]" | "." IDENT )* ;
primary     = INT | FLOAT | STRING | IDENT
            | "true" | "false" | "nil"
            | call | new
            | "(" expression ")"
            | list | map | block | if | while | for
            | quantifier | sum ;                -- only in contracts

call        = IDENT "(" elements ")" ;              -- a function or a predicate
new         = IDENT "(" NEWLINE* field ( NEWLINE* "," NEWLINE* field )*
              ( NEWLINE* "," )? NEWLINE* ")" ;      -- the name of a struct
field       = IDENT ":" NEWLINE* expression ;
list        = "[" elements "]" ;
map         = "[" NEWLINE* ":" NEWLINE* "]"
            | "[" NEWLINE* pair ( NEWLINE* "," NEWLINE* pair )*
              ( NEWLINE* "," )? NEWLINE* "]" ;
pair        = expression NEWLINE* ":" NEWLINE* expression ;
elements    = NEWLINE* ( expression ( NEWLINE* "," NEWLINE* expression )*
              ( NEWLINE* "," )? NEWLINE* )? ;

block       = "{" NEWLINE* items NEWLINE* "}" ;
if          = "if" expression block ( NEWLINE* "else" ( if | block ) )? ;
while       = "while" expression ( NEWLINE* invariants )? block ;
for         = "for" each ( NEWLINE* invariants )? block ;
quantifier  = ( "forall" | "exists" ) each ":" NEWLINE* expression ;
sum         = "sum" "(" NEWLINE* expression NEWLINE* "for" each NEWLINE*
              ( "if" expression NEWLINE* )? ")" ;
each        = IDENT ( "," IDENT )? "in" expression      -- a list
            | IDENT "in" expression ".." expression ;   -- a range
invariants  = ( "invariant" expression NEWLINE* )+ ;
```

A line can break after any binary operator, and before `and` and `or`. Between
parentheses or brackets it can also break before any other binary operator; outside,
a line that starts with `-` is another item. The inside of a block has its own
lines, wherever the block is (D30).

Binary operators are left-associative; unary operators are right-associative.
`not` binds looser than comparisons, as in Python: `not a == b` is
`not (a == b)`. The condition of a `forall` or an `exists` extends as far as it
can. A `[` indexes only what comes before it on the same line.

`sum` isn't a keyword: it is a sum when there is a `for` inside its parentheses, and otherwise a call (D38).

In `sort(list, name)`, the second argument is the name of a field, not an expression (D31).

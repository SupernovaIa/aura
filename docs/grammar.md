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
NEWLINE    = "\n"                          (statement separator)
```

Keywords (reserved, not usable as identifiers): `true`, `false`, `nil`,
`print`.

## Syntactic grammar

Statements are separated by newlines. Blank lines are ignored.

```
program     = ( statement NEWLINE )* EOF ;

statement   = printStmt
            | assignStmt
            | exprStmt ;

printStmt   = "print" expression ;
assignStmt  = IDENT "=" expression ;
exprStmt    = expression ;
```

## Expressions

Listed from lowest to highest precedence. Each rule falls through to the next.

```
expression  = equality ;
equality    = comparison ( ( "==" | "!=" ) comparison )* ;
comparison  = term ( ( "<" | "<=" | ">" | ">=" ) term )* ;
term        = factor ( ( "+" | "-" ) factor )* ;
factor      = unary ( ( "*" | "/" | "//" ) unary )* ;
unary       = ( "-" | "!" ) unary
            | primary ;
primary     = INT | FLOAT | STRING | IDENT
            | "true" | "false" | "nil"
            | "(" expression ")" ;
```

Binary operators are left-associative; unary operators are right-associative.

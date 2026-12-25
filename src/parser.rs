//! Recursive-descent parser: turns tokens into an AST.
//!
//! A program is a sequence of items separated by newlines. Items are
//! expressions (D2); `print`, `assert`, `let`/`var`, assignment, `break`, `continue`,
//! `return`, `fn` and `struct` are only allowed at item level, and the last two
//! only at the top level (D16, D31).
//!
//! Precedence, from lowest to highest:
//!   or         or
//!   and        and
//!   not        not
//!   equality   ==  !=
//!   comparison <  <=  >  >=
//!   term       +  -
//!   factor     *  /  //  %
//!   unary      -
//!   index      list[i], list[a..b], value.field
//!   primary    literals, variables, calls, groupings, lists, blocks, if,
//!              while, for, forall, exists
//!
//! A line break ends an item, except where the item can't be over: after an
//! operator and before `and` or `or`. Inside parentheses, before any operator.
//!
//! Every node gets the span from its first token to its last (D18). The
//! parser stops at the first syntax error.

use std::cell::OnceCell;
use std::rc::Rc;

use crate::ast::{
    BinaryOp, Expr, ExprKind, FieldName, Function, Header, Known, LogicalOp, Param, Predicate, Step, Struct, Type,
    UnaryOp,
};
use crate::builtin;
use crate::diagnostic::{Code, Diagnostic, Pos, Span};
use crate::token::{Spanned, Token};

type Parsed<T> = Result<T, Diagnostic>;

pub struct Parser {
    tokens: Vec<Spanned>,
    pos: usize,
    /// Where the last consumed token ends: the end of the node being built.
    prev_end: Pos,
    /// How many loops enclose the current position, to reject a stray
    /// `break` or `continue` before running anything.
    loop_depth: usize,
    /// How many blocks enclose the current position: `fn` needs zero.
    block_depth: usize,
    /// Whether we are inside a function body, where `return` is allowed.
    in_function: bool,
    /// Whether we are right inside parentheses, where a line can start with
    /// any operator.
    enclosed: bool,
    /// The structs and predicates that exist: those from earlier REPL inputs, and all
    /// the ones in this source, which can be used before their declaration.
    known: Known,
}

impl Parser {
    pub fn new(tokens: Vec<Spanned>) -> Self {
        Self::after(tokens, Known::default())
    }

    /// A parser that knows what earlier REPL inputs declared.
    pub fn after(tokens: Vec<Spanned>, mut known: Known) -> Self {
        for pair in tokens.windows(2) {
            match (&pair[0].token, &pair[1].token) {
                (Token::Struct, Token::Ident(name))
                    if known.structs.iter().all(|other| other.name != *name) =>
                {
                    known.structs.push(Struct::new(name.clone()));
                }
                (Token::Predicate, Token::Ident(name))
                    if known.predicates.iter().all(|other| other.name != *name) =>
                {
                    known.predicates.push(Predicate::new(name.clone()));
                }
                _ => {}
            }
        }
        Parser {
            known,
            tokens,
            pos: 0,
            prev_end: Pos::default(),
            loop_depth: 0,
            block_depth: 0,
            in_function: false,
            enclosed: false,
        }
    }

    pub fn parse(&mut self) -> Parsed<Vec<Expr>> {
        let items = self.items()?;
        if !self.is_at_end() {
            return Err(self.error(
                Code::E104,
                format!("Unexpected {}", self.peek().describe()),
            ));
        }
        Ok(items)
    }

    /// Items up to the end of input or a closing `}` (not consumed).
    fn items(&mut self) -> Parsed<Vec<Expr>> {
        let mut items = Vec::new();
        self.skip_newlines();
        while !self.is_at_end() && !self.check(&Token::RBrace) {
            items.push(self.item()?);
            self.consume_terminator()?;
            self.skip_newlines();
        }
        Ok(items)
    }

    fn item(&mut self) -> Parsed<Expr> {
        let start = self.start();
        match self.peek().clone() {
            Token::Print => {
                self.advance();
                let value = self.expression()?;
                Ok(self.node(ExprKind::Print(Box::new(value)), start))
            }
            Token::Assert => {
                self.advance();
                let clause = self.expression()?;
                Ok(self.node(ExprKind::Assert(Box::new(clause)), start))
            }
            Token::Let | Token::Var => {
                let mutable = self.check(&Token::Var);
                self.advance();
                let keyword = if mutable { "var" } else { "let" };
                let (name, _) = self.ident(&format!("Expected a name after `{}`", keyword))?;
                let annotation = if self.check(&Token::Colon) {
                    self.advance();
                    Some(self.type_name()?)
                } else {
                    None
                };
                self.expect(&Token::Assign, "Expected '=' after the name")?;
                let value = self.expression()?;
                let kind = ExprKind::Declare {
                    name,
                    mutable,
                    annotation,
                    value: Box::new(value),
                    ty: OnceCell::new(),
                };
                Ok(self.node(kind, start))
            }
            Token::Ident(name) if self.peek_at(1) == &Token::Assign => {
                self.advance(); // ident
                self.advance(); // '='
                let value = self.expression()?;
                let kind = ExprKind::Assign {
                    name,
                    value: Box::new(value),
                };
                Ok(self.node(kind, start))
            }
            Token::Break | Token::Continue => {
                let is_break = self.check(&Token::Break);
                if self.loop_depth == 0 {
                    let keyword = if is_break { "break" } else { "continue" };
                    return Err(self.error(Code::E107, format!("`{}` outside a loop", keyword)));
                }
                self.advance();
                let kind = if is_break {
                    ExprKind::Break
                } else {
                    ExprKind::Continue
                };
                Ok(self.node(kind, start))
            }
            Token::Return => {
                if !self.in_function {
                    return Err(self.error(Code::E108, "`return` outside a function"));
                }
                self.advance();
                let value = if self.at_terminator() {
                    None
                } else {
                    Some(Box::new(self.expression()?))
                };
                Ok(self.node(ExprKind::Return(value), start))
            }
            Token::Fn => {
                if self.block_depth > 0 {
                    return Err(self
                        .error(
                            Code::E109,
                            "Functions are declared at the top level, not inside a block or function",
                        )
                        .with_help("move it out, to the top level of the file"));
                }
                self.function(start)
            }
            Token::Struct => {
                if self.block_depth > 0 {
                    return Err(self
                        .error(
                            Code::E109,
                            "Structs are declared at the top level, not inside a block or function",
                        )
                        .with_help("move it out, to the top level of the file"));
                }
                self.declare_struct(start)
            }
            Token::Predicate => {
                if self.block_depth > 0 {
                    return Err(self
                        .error(
                            Code::E109,
                            "Predicates are declared at the top level, not inside a block or function",
                        )
                        .with_help("move it out, to the top level of the file"));
                }
                self.declare_predicate(start)
            }
            _ => {
                let expr = self.expression()?;
                match self.check(&Token::Assign) {
                    true => self.assign_item(expr, start),
                    false => Ok(expr),
                }
            }
        }
    }

    /// `name[i].field = value`, once `name[i].field` has been read as a value.
    fn assign_item(&mut self, place: Expr, start: Pos) -> Parsed<Expr> {
        let mut path = Vec::new();
        let mut rest = place;
        let name = loop {
            match rest.kind {
                ExprKind::Index { list, index } => {
                    path.insert(0, Step::Index(*index));
                    rest = *list;
                }
                ExprKind::Field { value, field } => {
                    path.insert(0, Step::Field(field));
                    rest = *value;
                }
                ExprKind::Variable(name) if !path.is_empty() => break name,
                _ => {
                    return Err(self
                        .error(Code::E106, "Expected end of line, found `=`")
                        .with_help("only a variable, an item of one (`xs[i]`) or a field (`e.name`) can be assigned"));
                }
            }
        };
        self.advance(); // '='
        let value = Box::new(self.expression()?);
        let kind = ExprKind::AssignItem {
            name,
            path,
            value,
        };
        Ok(self.node(kind, start))
    }

    /// `x in list`, `i, x in list` or `i in a..b`.
    fn header(&mut self, keyword: &str) -> Parsed<Header> {
        let (first, _) = self.ident(&format!("Expected a name after `{}`", keyword))?;
        let second = if self.check(&Token::Comma) {
            self.advance();
            Some(self.ident("Expected a name for the item after ','")?.0)
        } else {
            None
        };
        self.expect(&Token::In, "Expected `in` after the name")?;
        let over = Box::new(self.expression()?);
        let end = if self.check(&Token::DotDot) {
            if second.is_some() {
                return Err(self
                    .error(Code::E104, "A range gives one value, not two")
                    .with_help(format!("write `{} {} in ...`", keyword, first)));
            }
            self.advance();
            Some(Box::new(self.expression()?))
        } else {
            None
        };
        Ok(Header {
            first,
            second,
            over,
            end,
        })
    }

    /// `fn name(a: T, b: T) -> T`, its contract and `{ body }`; `-> T` is
    /// optional (then `Nil`). Newlines are allowed inside the parameter list,
    /// before each clause and before the body.
    fn function(&mut self, start: Pos) -> Parsed<Expr> {
        self.advance(); // 'fn'
        let (name, name_span) = self.ident("Expected a function name after `fn`")?;
        let taken = self.struct_called(&name).map(|_| "struct");
        if let Some(what) = taken.or(self.predicate_called(&name).map(|_| "predicate")) {
            let message = format!("There is already a {} called '{}'", what, name);
            return Err(Diagnostic::new(Code::E213, name_span, message));
        }
        self.expect(&Token::LParen, "Expected '(' after the function name")?;
        let params = self.parameters(&format!("function '{}'", name))?;

        let return_type = if self.check(&Token::Arrow) {
            self.advance();
            self.type_name()?
        } else {
            Type::Nil
        };
        let signature = Span {
            start,
            end: self.prev_end,
        };

        self.skip_newlines();
        let requires = self.clauses(&Token::Requires)?;
        let ensures = self.clauses(&Token::Ensures)?;
        if self.check(&Token::Requires) {
            return Err(self
                .error(Code::E104, "Unexpected `requires` after an `ensures`")
                .with_help("write every `requires` before the first `ensures`"));
        }
        let was_in_function = self.in_function;
        self.in_function = true;
        let body = self.block();
        self.in_function = was_in_function;

        let function = Function {
            name,
            name_span,
            params,
            return_type,
            signature,
            requires,
            ensures,
            body: body?,
        };
        Ok(self.node(ExprKind::Function(Rc::new(function)), start))
    }

    /// The parameters of `owner`, after the `(`, and the `)`.
    fn parameters(&mut self, owner: &str) -> Parsed<Vec<Param>> {
        let mut params: Vec<Param> = Vec::new();
        self.skip_newlines();
        while !self.check(&Token::RParen) {
            let (param, span) = self.ident("Expected a parameter name")?;
            if params.iter().any(|p| p.name == param) {
                return Err(Diagnostic::new(
                    Code::E110,
                    span,
                    format!("Parameter '{}' appears twice in {}", param, owner),
                ));
            }
            self.expect(&Token::Colon, "Expected ':' and a type after the parameter name")?;
            let ty = self.type_name()?;
            params.push(Param {
                name: param,
                ty,
                span: Span {
                    start: span.start,
                    end: self.prev_end,
                },
            });
            self.skip_newlines();
            if self.check(&Token::Comma) {
                self.advance();
                self.skip_newlines();
            } else if !self.check(&Token::RParen) {
                return Err(self.expected("Expected ',' or ')' in the parameters"));
            }
        }
        self.advance(); // ')'
        Ok(params)
    }

    /// `predicate name(a: T) { clause }`.
    fn declare_predicate(&mut self, start: Pos) -> Parsed<Expr> {
        self.advance(); // 'predicate'
        let (name, name_span) = self.ident("Expected a name after `predicate`")?;
        let taken = match () {
            _ if builtin::is_built_in(&name) => Some("function that Aura already has"),
            _ if Type::from_name(&name).is_some() => Some("type that Aura already has"),
            _ if self.struct_called(&name).is_some() => Some("struct"),
            _ => None,
        };
        if let Some(what) = taken {
            let message = format!("'{}' is a {}", name, what);
            return Err(Diagnostic::new(Code::E213, name_span, message));
        }
        self.expect(&Token::LParen, "Expected '(' after the name of the predicate")?;
        let params = self.parameters(&format!("predicate '{}'", name))?;
        if self.check(&Token::Arrow) {
            return Err(self
                .error(Code::E104, "A predicate doesn't say what it returns")
                .with_help("it is always true or false: leave out the `->` and the type"));
        }
        self.skip_newlines();
        if matches!(self.peek(), Token::Requires | Token::Ensures) {
            return Err(self
                .error(Code::E104, "A predicate has no contract of its own")
                .with_help("write it all as its condition: `{ 0 <= i and i < len(xs) and xs[i] > 0 }`"));
        }
        if self.check(&Token::Assign) {
            return Err(self
                .expected("Expected '{' before the condition")
                .with_help("write it between braces: `predicate small(x: Int) { x < 10 }`"));
        }
        let body = self.block()?;
        let items = match &body.kind {
            ExprKind::Block(items) => items.as_slice(),
            _ => &[],
        };
        if items.len() != 1 {
            let (message, span) = match items.get(1) {
                Some(second) => ("A predicate has only one condition", second.span),
                None => ("A predicate needs a condition", body.span),
            };
            return Err(Diagnostic::new(Code::E104, span, message)
                .with_help("join several with `and`: `{ 0 <= x and x <= 10 }`"));
        }
        let new = self.predicate_called(&name).expect("`after` has seen them all");
        if new.declared.set((params, body)).is_err() {
            let message = format!("Predicate '{}' is already declared", name);
            return Err(Diagnostic::new(Code::E213, name_span, message));
        }
        Ok(self.node(ExprKind::Predicate(new), start))
    }

    fn struct_called(&self, name: &str) -> Option<&'static Struct> {
        self.known.structs.iter().copied().find(|known| known.name == name)
    }

    fn predicate_called(&self, name: &str) -> Option<&'static Predicate> {
        self.known.predicates.iter().copied().find(|known| known.name == name)
    }

    /// `struct Name { field: Type ... }`, with one field on each line or a comma
    /// after each one.
    fn declare_struct(&mut self, start: Pos) -> Parsed<Expr> {
        self.advance(); // 'struct'
        let (name, name_span) = self.ident("Expected a name after `struct`")?;
        if Type::from_name(&name).is_some() || builtin::is_built_in(&name) {
            let what = if builtin::is_built_in(&name) { "function" } else { "type" };
            let message = format!("'{}' is a {} that Aura already has", name, what);
            return Err(Diagnostic::new(Code::E213, name_span, message));
        }
        if self.predicate_called(&name).is_some() {
            let message = format!("There is already a predicate called '{}'", name);
            return Err(Diagnostic::new(Code::E213, name_span, message));
        }
        self.skip_newlines();
        self.expect(&Token::LBrace, "Expected '{' after the name of the struct")?;
        self.skip_newlines();
        let mut fields: Vec<Param> = Vec::new();
        while !self.check(&Token::RBrace) {
            let (field, span) = self.ident("Expected the name of a field")?;
            if fields.iter().any(|known| known.name == field) {
                let message = format!("Field '{}' appears twice in '{}'", field, name);
                return Err(Diagnostic::new(Code::E110, span, message));
            }
            self.expect(&Token::Colon, "Expected ':' and a type after the name of the field")?;
            let (ty, _) = self.type_inside("A field")?;
            fields.push(Param {
                name: field,
                ty,
                span: Span {
                    start: span.start,
                    end: self.prev_end,
                },
            });
            if self.check(&Token::Comma) {
                self.advance();
            } else if !self.at_terminator() {
                let error = self.expected("Expected a new line after the field");
                return Err(match self.check(&Token::Assign) {
                    true => error.with_help("there are no default values: making one gives them all"),
                    false => error,
                });
            }
            self.skip_newlines();
        }
        if fields.is_empty() {
            return Err(self.error(Code::E104, format!("'{}' has no fields", name)));
        }
        self.advance(); // '}'
        let new = self.struct_called(&name).expect("`after` has seen every struct");
        if new.fields.set(fields).is_err() {
            let message = format!("Struct '{}' is already declared", name);
            return Err(Diagnostic::new(Code::E213, name_span, message));
        }
        Ok(self.node(ExprKind::Struct(new), start))
    }

    /// The `requires`, `ensures` or `invariant` clauses, in a row.
    fn clauses(&mut self, keyword: &Token) -> Parsed<Vec<Expr>> {
        let mut clauses = Vec::new();
        while self.check(keyword) {
            self.advance();
            clauses.push(self.expression()?);
            self.skip_newlines();
        }
        Ok(clauses)
    }

    /// A type, maybe followed by `?` (D35).
    fn type_name(&mut self) -> Parsed<Type> {
        let start = self.start();
        let ty = self.sure_type()?;
        if !self.check(&Token::Question) {
            return Ok(ty);
        }
        self.advance();
        let mut why = "`nil` is the only value of Nil";
        if self.check(&Token::Question) {
            self.advance();
            why = "one `?` is enough: there is only one `nil`";
        } else if ty != Type::Nil {
            return Ok(Type::maybe(ty));
        }
        let span = Span { start, end: self.prev_end };
        Err(Diagnostic::new(Code::E111, span, "This `?` adds nothing").with_help(why))
    }

    fn sure_type(&mut self) -> Parsed<Type> {
        if self.check(&Token::LBracket) {
            self.advance();
            let (item, span) = self.type_inside("A list or a map")?;
            if !self.check(&Token::Colon) {
                self.expect(&Token::RBracket, "Expected ']' after the type of the items")?;
                return Ok(Type::list(item));
            }
            if !item.is_key() {
                let message = format!("{} can't be the key of a map", item.name());
                return Err(Diagnostic::new(Code::E223, span, message)
                    .with_help("a key is an Int, a String or a Bool"));
            }
            self.advance();
            let (value, _) = self.type_inside("A list or a map")?;
            self.expect(&Token::RBracket, "Expected ']' after the type of the values")?;
            return Ok(Type::map(item, value));
        }
        let (name, span) = self.ident("Expected a type")?;
        Type::from_name(&name).or(self.struct_called(&name).map(Type::Struct)).ok_or_else(|| {
            Diagnostic::new(Code::E111, span, format!("Unknown type '{}'", name))
                .with_help("the types are Int, Float, Bool, String and Nil, lists like [Int], maps like [String: Int] and the structs of the program; `Int?` is an Int or `nil`")
        })
    }

    /// The type of what a list, a map or a field holds.
    fn type_inside(&mut self, what: &str) -> Parsed<(Type, Span)> {
        let start = self.start();
        let ty = self.type_name()?;
        let span = Span {
            start,
            end: self.prev_end,
        };
        if ty == Type::Nil {
            return Err(Diagnostic::new(Code::E220, span, format!("{} can't hold `nil`", what)));
        }
        Ok((ty, span))
    }

    /// `[a, b]`, `[k: v, l: w]` or `[:]`.
    fn list_or_map(&mut self) -> Parsed<Expr> {
        self.enclosing(false, Self::list_or_map_inside)
    }

    fn list_or_map_inside(&mut self) -> Parsed<Expr> {
        let start = self.start();
        self.advance(); // '['
        self.skip_newlines();
        let mut items = Vec::new();
        let mut pairs = Vec::new();
        let mut is_map = self.check(&Token::Colon);
        if is_map {
            self.advance();
            self.skip_newlines();
            self.expect(&Token::RBracket, "Expected ']': an empty map is `[:]`")?;
        } else {
            while !self.check(&Token::RBracket) {
                let first = self.expression()?;
                is_map = is_map || items.is_empty() && self.check(&Token::Colon);
                if is_map {
                    self.expect(&Token::Colon, "Expected ':' after the key")?;
                    self.skip_newlines();
                    pairs.push((first, self.expression()?));
                } else {
                    items.push(first);
                }
                self.skip_newlines();
                if self.check(&Token::Comma) {
                    self.advance();
                    self.skip_newlines();
                } else if !self.check(&Token::RBracket) {
                    let what = if is_map { "map" } else { "list" };
                    return Err(self.expected(&format!("Expected ',' or ']' in the {}", what)));
                }
            }
            self.advance(); // ']'
        }
        let kind = match is_map {
            true => ExprKind::Map {
                pairs,
                types: OnceCell::new(),
            },
            false => ExprKind::List {
                items,
                item: OnceCell::new(),
            },
        };
        Ok(self.node(kind, start))
    }

    /// `(a, b)`: the arguments of a call, with newlines allowed inside.
    fn arguments(&mut self, of: &str) -> Parsed<Vec<Expr>> {
        self.enclosing(false, |parser| {
            parser.between_parentheses(|parser| {
                if parser.names_what_follows() {
                    let help = format!("write them in the order that '{}' has them, without names", of);
                    let error = parser.error(Code::E104, "Only the fields of a struct go with their name");
                    return Err(error.with_help(help));
                }
                let arg = parser.expression()?;
                if parser.check(&Token::For) {
                    return Err(parser.goes_through(of));
                }
                Ok(arg)
            })
        })
    }

    /// `len(x for x in xs)` and the like.
    fn goes_through(&self, of: &str) -> Diagnostic {
        let help = match of {
            "len" | "count" => "to count in a contract, add ones: `sum(1 for x in xs if x > 0)`",
            "all" => "in a contract, write `forall x in xs: x > 0`",
            "any" => "in a contract, write `exists x in xs: x > 0`",
            "max" | "min" => "in a contract, say that it is one of them and the highest: `exists x in xs: x == result` and `forall x in xs: x <= result`",
            _ => "go through it with a `for` loop first",
        };
        self.error(Code::E104, "Only `sum` takes a `for` inside its parentheses").with_help(help)
    }

    /// `(a: 1, b: 2)`: the fields of a new struct.
    fn fields(&mut self, ty: &'static Struct) -> Parsed<Vec<(FieldName, Expr)>> {
        self.enclosing(false, |parser| {
            parser.between_parentheses(|parser| {
                if parser.is_at_end() {
                    return Err(parser.expected("Expected the name of a field"));
                }
                if !parser.names_what_follows() {
                    let error = parser.error(Code::E225, "Each field goes with its name");
                    return Err(error.with_help(format!("write `{}`", ty.example())));
                }
                let (name, span) = parser.ident("Expected the name of a field")?;
                parser.advance(); // ':'
                parser.skip_newlines();
                Ok((FieldName { name, span }, parser.expression()?))
            })
        })
    }

    /// Whether a name and a `:` come now.
    fn names_what_follows(&self) -> bool {
        matches!(self.peek(), Token::Ident(_)) && self.peek_at(1) == &Token::Colon
    }

    fn between_parentheses<T>(&mut self, one: impl Fn(&mut Self) -> Parsed<T>) -> Parsed<Vec<T>> {
        self.advance(); // '('
        let mut args = Vec::new();
        self.skip_newlines();
        while !self.check(&Token::RParen) {
            args.push(one(self)?);
            self.skip_newlines();
            if self.check(&Token::Comma) {
                self.advance();
                self.skip_newlines();
            } else if !self.check(&Token::RParen) {
                return Err(self.expected("Expected ',' or ')' in the arguments"));
            }
        }
        self.advance(); // ')'
        Ok(args)
    }

    fn expression(&mut self) -> Parsed<Expr> {
        self.or()
    }

    fn or(&mut self) -> Parsed<Expr> {
        let mut expr = self.and()?;
        while self.operator() == &Token::Or {
            self.advance_past_operator();
            let right = self.and()?;
            expr = Self::logical(expr, LogicalOp::Or, right);
        }
        Ok(expr)
    }

    fn and(&mut self) -> Parsed<Expr> {
        let mut expr = self.not()?;
        while self.operator() == &Token::And {
            self.advance_past_operator();
            let right = self.not()?;
            expr = Self::logical(expr, LogicalOp::And, right);
        }
        Ok(expr)
    }

    /// `not` binds looser than comparisons, as in Python:
    /// `not a == b` means `not (a == b)`.
    fn not(&mut self) -> Parsed<Expr> {
        if self.check(&Token::Not) {
            let start = self.start();
            self.advance();
            let right = self.not()?;
            let kind = ExprKind::Unary {
                op: UnaryOp::Not,
                right: Box::new(right),
            };
            return Ok(self.node(kind, start));
        }
        self.equality()
    }

    fn equality(&mut self) -> Parsed<Expr> {
        let mut expr = self.comparison()?;
        loop {
            let op = match self.operator() {
                Token::EqEq => BinaryOp::Equal,
                Token::BangEq => BinaryOp::NotEqual,
                _ => break,
            };
            self.advance_past_operator();
            let right = self.comparison()?;
            expr = Self::binary(expr, op, right);
        }
        Ok(expr)
    }

    fn comparison(&mut self) -> Parsed<Expr> {
        let mut expr = self.term()?;
        loop {
            let op = match self.operator() {
                Token::Less => BinaryOp::Less,
                Token::LessEq => BinaryOp::LessEqual,
                Token::Greater => BinaryOp::Greater,
                Token::GreaterEq => BinaryOp::GreaterEqual,
                Token::In => BinaryOp::In,
                _ => break,
            };
            self.advance_past_operator();
            let right = self.term()?;
            expr = Self::binary(expr, op, right);
        }
        Ok(expr)
    }

    fn term(&mut self) -> Parsed<Expr> {
        let mut expr = self.factor()?;
        loop {
            let op = match self.operator() {
                Token::Plus => BinaryOp::Add,
                Token::Minus => BinaryOp::Sub,
                _ => break,
            };
            self.advance_past_operator();
            let right = self.factor()?;
            expr = Self::binary(expr, op, right);
        }
        Ok(expr)
    }

    fn factor(&mut self) -> Parsed<Expr> {
        let mut expr = self.unary()?;
        loop {
            let op = match self.operator() {
                Token::Star => BinaryOp::Mul,
                Token::Slash => BinaryOp::Div,
                Token::SlashSlash => BinaryOp::FloorDiv,
                Token::Percent => BinaryOp::Mod,
                _ => break,
            };
            self.advance_past_operator();
            let right = self.unary()?;
            expr = Self::binary(expr, op, right);
        }
        Ok(expr)
    }

    fn unary(&mut self) -> Parsed<Expr> {
        if self.check(&Token::Minus) {
            let start = self.start();
            self.advance();
            let right = self.unary()?;
            let kind = ExprKind::Unary {
                op: UnaryOp::Negate,
                right: Box::new(right),
            };
            return Ok(self.node(kind, start));
        }
        self.index()
    }

    /// `list[i]`, `grid[i][j]`, `list[a..b]`, `value.field`. The `[` goes on the same line: a
    /// line that starts with one is a list of its own.
    fn index(&mut self) -> Parsed<Expr> {
        let start = self.start();
        let mut expr = self.primary()?;
        loop {
            if self.check(&Token::Dot) {
                self.advance();
                let (name, span) = self.ident("Expected the name of a field after '.'")?;
                if self.check(&Token::LParen) {
                    let help = match name.as_str() {
                        "append" | "push" | "add" => "to add to a list: `xs = xs + [item]`".to_string(),
                        _ => format!("a function takes the value inside: `{}(...)`", name),
                    };
                    return Err(Diagnostic::new(Code::E104, span, "There are no methods").with_help(help));
                }
                let field = FieldName { name, span };
                expr = self.node(ExprKind::Field { value: Box::new(expr), field }, start);
                continue;
            }
            if !self.check(&Token::LBracket) {
                break;
            }
            self.advance();
            if self.check(&Token::DotDot) {
                return Err(self.open_slice("starts", "xs[0..n]"));
            }
            let list = Box::new(expr);
            let index = Box::new(self.enclosing(false, Self::expression)?);
            let kind = if self.check(&Token::DotDot) {
                self.advance();
                if self.check(&Token::RBracket) {
                    return Err(self.open_slice("ends", "xs[1..len(xs)]"));
                }
                let end = Box::new(self.enclosing(false, Self::expression)?);
                self.expect(&Token::RBracket, "Expected ']' after the slice")?;
                ExprKind::Slice { list, start: index, end }
            } else {
                self.expect(&Token::RBracket, "Expected ']' after the index")?;
                ExprKind::Index { list, index }
            };
            expr = self.node(kind, start);
        }
        Ok(expr)
    }

    fn open_slice(&self, what: &str, example: &str) -> Diagnostic {
        self.error(Code::E104, format!("A slice has to say where it {}", what))
            .with_help(format!("write both ends: `{}`", example))
    }

    fn primary(&mut self) -> Parsed<Expr> {
        let start = self.start();
        let kind = match self.peek().clone() {
            Token::Int(n) => ExprKind::Int(n),
            Token::Float(x) => ExprKind::Float(x),
            Token::Str(s) => ExprKind::Str(s),
            Token::True => ExprKind::Bool(true),
            Token::False => ExprKind::Bool(false),
            Token::Nil => ExprKind::Nil,
            Token::Ident(name) if self.peek_at(1) == &Token::LParen => {
                self.advance(); // name
                if name == "sum" {
                    let (before, end_before) = (self.pos, self.prev_end);
                    if let Some(sum) = self.enclosing(true, Self::sum)? {
                        return Ok(self.node(sum, start));
                    }
                    // A function with that name.
                    self.pos = before;
                    self.prev_end = end_before;
                }
                if let Some(ty) = self.struct_called(&name) {
                    let fields = self.fields(ty)?;
                    return Ok(self.node(ExprKind::New { ty, fields }, start));
                }
                if let Some(predicate) = self.predicate_called(&name) {
                    let args = self.arguments(&name)?;
                    return Ok(self.node(ExprKind::Holds { predicate, args }, start));
                }
                let mut args = self.arguments(&name)?;
                // The name of a field, and never of a variable: see D31.
                let kind = match (name.as_str(), args.as_slice()) {
                    ("sort", [_, Expr { kind: ExprKind::Variable(field), span, .. }]) => {
                        let field = FieldName { name: field.clone(), span: *span };
                        ExprKind::SortBy { list: Box::new(args.swap_remove(0)), field }
                    }
                    _ => ExprKind::Call { name, args },
                };
                return Ok(self.node(kind, start));
            }
            Token::Ident(name) => ExprKind::Variable(name),
            Token::LParen => {
                self.advance();
                self.skip_newlines();
                let inner = self.enclosing(true, Self::expression)?;
                self.skip_newlines();
                self.expect(&Token::RParen, "Expected ')' after expression")?;
                return Ok(self.node(ExprKind::Grouping(Box::new(inner)), start));
            }
            Token::LBrace => return self.block(),
            Token::If => return self.if_expr(),
            Token::While => return self.while_expr(),
            Token::For => return self.for_expr(),
            Token::LBracket => return self.list_or_map(),
            Token::Forall | Token::Exists => {
                let all = self.check(&Token::Forall);
                self.advance();
                let header = self.header(if all { "forall" } else { "exists" })?;
                self.expect(&Token::Colon, "Expected ':' before the condition")?;
                self.skip_newlines();
                let body = Box::new(self.expression()?);
                return Ok(self.node(ExprKind::Quantifier { all, header, body }, start));
            }
            other => {
                return Err(self.error(
                    Code::E104,
                    format!("Expected an expression, found {}", other.describe()),
                ));
            }
        };
        self.advance();
        Ok(self.node(kind, start))
    }

    /// `(value for x in list if condition)`, or `None` if it isn't one: only the `for` tells it
    /// from a call.
    fn sum(&mut self) -> Parsed<Option<ExprKind>> {
        self.advance(); // '('
        self.skip_newlines();
        if self.check(&Token::RParen) || self.names_what_follows() {
            return Ok(None);
        }
        let value = Box::new(self.expression()?);
        self.skip_newlines();
        if !self.check(&Token::For) {
            return Ok(None);
        }
        self.advance();
        let header = self.header("for")?;
        self.skip_newlines();
        let condition = if self.check(&Token::If) {
            self.advance();
            Some(Box::new(self.expression()?))
        } else {
            None
        };
        self.skip_newlines();
        if self.check(&Token::For) || self.check(&Token::If) {
            let help = "for a list of lists, put one sum inside another: `sum(sum(x for x in xs) for xs in lists)`; two conditions go with `and`";
            return Err(self.error(Code::E104, "A sum has one `for` and one `if`").with_help(help));
        }
        self.expect(&Token::RParen, "Expected ')' after the sum")?;
        Ok(Some(ExprKind::Sum { value, header, condition }))
    }

    /// `{ items }`
    fn block(&mut self) -> Parsed<Expr> {
        let start = self.start();
        self.expect(&Token::LBrace, "Expected '{'")?;
        self.block_depth += 1;
        let items = self.enclosing(false, Self::items);
        self.block_depth -= 1;
        let items = items?;
        self.expect(&Token::RBrace, "Expected '}' to close the block")?;
        Ok(self.node(ExprKind::Block(items), start))
    }

    /// `if cond { ... } (else if ... | else { ... })?`
    /// `else` may start on the line after the closing `}`.
    fn if_expr(&mut self) -> Parsed<Expr> {
        let start = self.start();
        self.advance(); // 'if'
        let condition = self.expression()?;
        let then_branch = self.block()?;

        let (before_newlines, end_before) = (self.pos, self.prev_end);
        self.skip_newlines();
        let else_branch = if self.check(&Token::Else) {
            self.advance();
            let branch = if self.check(&Token::If) {
                self.if_expr()?
            } else {
                self.block()?
            };
            Some(Box::new(branch))
        } else {
            // No `else`: give the newlines back, they end this item.
            self.pos = before_newlines;
            self.prev_end = end_before;
            None
        };

        let kind = ExprKind::If {
            condition: Box::new(condition),
            then_branch: Box::new(then_branch),
            else_branch,
        };
        Ok(self.node(kind, start))
    }

    /// `while cond (invariant expr)* { ... }`, with newlines allowed before
    /// each clause and, after a clause, before the body.
    fn while_expr(&mut self) -> Parsed<Expr> {
        let start = self.start();
        self.advance(); // 'while'
        let condition = self.expression()?;
        let (invariants, body) = self.loop_rest()?;
        let kind = ExprKind::While {
            condition: Box::new(condition),
            invariants,
            body: Box::new(body),
        };
        Ok(self.node(kind, start))
    }

    /// `for x in list (invariant expr)* { ... }`
    fn for_expr(&mut self) -> Parsed<Expr> {
        let start = self.start();
        self.advance(); // 'for'
        let header = self.header("for")?;
        let (invariants, body) = self.loop_rest()?;
        let kind = ExprKind::For {
            header,
            invariants,
            body: Box::new(body),
        };
        Ok(self.node(kind, start))
    }

    /// The invariants and the body of a loop.
    fn loop_rest(&mut self) -> Parsed<(Vec<Expr>, Expr)> {
        let (before_newlines, end_before) = (self.pos, self.prev_end);
        self.skip_newlines();
        // At the end of the input a clause or the body may still come: the
        // REPL has to ask for more lines.
        if !self.check(&Token::Invariant) && !self.is_at_end() {
            self.pos = before_newlines;
            self.prev_end = end_before;
        }
        let invariants = self.clauses(&Token::Invariant)?;

        self.loop_depth += 1;
        let body = self.block();
        self.loop_depth -= 1;
        Ok((invariants, body?))
    }

    // --- Helpers ---

    /// Read something with `enclosed` as said, and then leave it as it was.
    fn enclosing<T>(&mut self, enclosed: bool, read: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        let outer = std::mem::replace(&mut self.enclosed, enclosed);
        let result = read(self);
        self.enclosed = outer;
        result
    }

    /// The next token, to see if it is an operator that carries on with the
    /// expression. It may be on a later line, which nothing else can start.
    fn operator(&mut self) -> &Token {
        let lines = (0..).take_while(|i| self.peek_at(*i) == &Token::Newline).count();
        let carries_on = match self.peek_at(lines) {
            Token::And | Token::Or => true,
            Token::EqEq | Token::BangEq | Token::Less | Token::LessEq | Token::Greater
            | Token::GreaterEq | Token::In | Token::Plus | Token::Minus | Token::Star
            | Token::Slash | Token::SlashSlash | Token::Percent => self.enclosed,
            _ => false,
        };
        if carries_on {
            self.pos += lines;
        }
        self.peek()
    }

    /// What follows an operator can be on the next line.
    fn advance_past_operator(&mut self) {
        self.advance();
        self.skip_newlines();
    }

    fn binary(left: Expr, op: BinaryOp, right: Expr) -> Expr {
        let span = left.span.to(right.span);
        let kind = ExprKind::Binary {
            left: Box::new(left),
            op,
            right: Box::new(right),
        };
        Expr::new(kind, span)
    }

    fn logical(left: Expr, op: LogicalOp, right: Expr) -> Expr {
        let span = left.span.to(right.span);
        let kind = ExprKind::Logical {
            left: Box::new(left),
            op,
            right: Box::new(right),
        };
        Expr::new(kind, span)
    }

    /// A node from `start` to the end of the last consumed token.
    fn node(&self, kind: ExprKind, start: Pos) -> Expr {
        Expr::new(
            kind,
            Span {
                start,
                end: self.prev_end,
            },
        )
    }

    fn start(&self) -> Pos {
        self.tokens[self.pos].span.start
    }

    /// An error at the current token.
    fn error(&self, code: Code, message: impl Into<String>) -> Diagnostic {
        Diagnostic::new(code, self.tokens[self.pos].span, message)
    }

    /// A missing token: "{message}, found {what is there}".
    fn expected(&self, message: &str) -> Diagnostic {
        self.error(
            Code::E105,
            format!("{}, found {}", message, self.peek().describe()),
        )
    }

    /// An item ends at a newline, at the end of input, or right before the
    /// `}` that closes its block (so `{ a }` works on one line).
    fn consume_terminator(&mut self) -> Parsed<()> {
        if self.at_terminator() {
            Ok(())
        } else {
            Err(self
                .error(
                    Code::E106,
                    format!("Expected end of line, found {}", self.peek().describe()),
                )
                .with_help(self.hint()))
        }
    }

    /// What someone probably wanted to write on a line that doesn't end.
    fn hint(&self) -> String {
        let before = match self.pos.checked_sub(1).map(|i| &self.tokens[i].token) {
            Some(Token::Ident(name)) => name.as_str(),
            _ => "",
        };
        match (self.peek(), self.struct_called(before), before) {
            (Token::Colon, ..) => "a map is written with brackets: `[\"a\": 1]`".to_string(),
            (Token::LBrace, Some(ty), _) => format!("a struct is made with parentheses: `{}`", ty.example()),
            (Token::Ident(_), _, "class" | "record" | "type") => {
                "a type with fields is declared with `struct`".to_string()
            }
            (Token::Question, _, "" | "?") => "a `?` goes only after a type, as in `Int?`".to_string(),
            (Token::Question, _, name) => format!(
                "a `?` goes only after a type, as in `Int?`. To use a value only if it is there, write \
                 `if {name} != nil {{ ... }}`"
            ),
            _ => "put each item on its own line".to_string(),
        }
    }

    fn at_terminator(&self) -> bool {
        self.is_at_end() || self.check(&Token::Newline) || self.check(&Token::RBrace)
    }

    fn ident(&mut self, message: &str) -> Parsed<(String, Span)> {
        match self.peek().clone() {
            Token::Ident(name) => {
                let span = self.tokens[self.pos].span;
                self.advance();
                Ok((name, span))
            }
            _ => Err(self.expected(message)),
        }
    }

    fn expect(&mut self, token: &Token, message: &str) -> Parsed<()> {
        if self.check(token) {
            self.advance();
            Ok(())
        } else {
            Err(self.expected(message))
        }
    }

    fn skip_newlines(&mut self) {
        while self.check(&Token::Newline) {
            self.advance();
        }
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos].token
    }

    fn peek_at(&self, offset: usize) -> &Token {
        self.tokens
            .get(self.pos + offset)
            .map_or(&Token::Eof, |t| &t.token)
    }

    fn check(&self, token: &Token) -> bool {
        self.peek() == token
    }

    fn advance(&mut self) {
        if !self.is_at_end() {
            self.prev_end = self.tokens[self.pos].span.end;
            self.pos += 1;
        }
    }

    fn is_at_end(&self) -> bool {
        matches!(self.peek(), Token::Eof)
    }
}

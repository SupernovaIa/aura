//! Recursive-descent parser: turns tokens into an AST.
//!
//! A program is a sequence of items separated by newlines. Items are
//! expressions (D2); `print`, `assert`, `let`/`var`, assignment, `break`, `continue`,
//! `return` and `fn` are only allowed at item level, and `fn` only at the top
//! level (D16).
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
//!   index      list[i], list[a..b]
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

use crate::ast::{BinaryOp, Expr, ExprKind, Function, Header, LogicalOp, Param, Type, UnaryOp};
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
}

impl Parser {
    pub fn new(tokens: Vec<Spanned>) -> Self {
        Parser {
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
            _ => {
                let expr = self.expression()?;
                match self.check(&Token::Assign) {
                    true => self.assign_item(expr, start),
                    false => Ok(expr),
                }
            }
        }
    }

    /// `name[i][j] = value`, once `name[i][j]` has been read as a value.
    fn assign_item(&mut self, place: Expr, start: Pos) -> Parsed<Expr> {
        let mut indexes = Vec::new();
        let mut rest = place;
        let name = loop {
            match rest.kind {
                ExprKind::Index { list, index } => {
                    indexes.insert(0, *index);
                    rest = *list;
                }
                ExprKind::Variable(name) if !indexes.is_empty() => break name,
                _ => {
                    return Err(self
                        .error(Code::E106, "Expected end of line, found `=`")
                        .with_help("only a variable or an item of one (`xs[i]`) can be assigned"));
                }
            }
        };
        self.advance(); // '='
        let value = Box::new(self.expression()?);
        let kind = ExprKind::AssignItem {
            name,
            indexes,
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
        self.expect(&Token::LParen, "Expected '(' after the function name")?;

        let mut params: Vec<Param> = Vec::new();
        self.skip_newlines();
        while !self.check(&Token::RParen) {
            let (param, span) = self.ident("Expected a parameter name")?;
            if params.iter().any(|p| p.name == param) {
                return Err(Diagnostic::new(
                    Code::E110,
                    span,
                    format!("Parameter '{}' appears twice in function '{}'", param, name),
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

    fn type_name(&mut self) -> Parsed<Type> {
        if self.check(&Token::LBracket) {
            self.advance();
            let (item, span) = self.type_inside()?;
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
            let (value, _) = self.type_inside()?;
            self.expect(&Token::RBracket, "Expected ']' after the type of the values")?;
            return Ok(Type::map(item, value));
        }
        let (name, span) = self.ident("Expected a type")?;
        Type::from_name(&name).ok_or_else(|| {
            Diagnostic::new(Code::E111, span, format!("Unknown type '{}'", name))
                .with_help("the types are Int, Float, Bool, String and Nil, lists like [Int] and maps like [String: Int]")
        })
    }

    /// The type of what a list or a map holds.
    fn type_inside(&mut self) -> Parsed<(Type, Span)> {
        let start = self.start();
        let ty = self.type_name()?;
        let span = Span {
            start,
            end: self.prev_end,
        };
        if ty == Type::Nil {
            return Err(Diagnostic::new(Code::E220, span, "A list or a map can't hold `nil`"));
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
    fn arguments(&mut self) -> Parsed<Vec<Expr>> {
        self.enclosing(false, Self::arguments_inside)
    }

    fn arguments_inside(&mut self) -> Parsed<Vec<Expr>> {
        self.advance(); // '('
        let mut args = Vec::new();
        self.skip_newlines();
        while !self.check(&Token::RParen) {
            args.push(self.expression()?);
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

    /// `list[i]`, `grid[i][j]`, `list[a..b]`. The `[` goes on the same line: a line that
    /// starts with one is a list of its own.
    fn index(&mut self) -> Parsed<Expr> {
        let start = self.start();
        let mut expr = self.primary()?;
        while self.check(&Token::LBracket) {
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
                let args = self.arguments()?;
                return Ok(self.node(ExprKind::Call { name, args }, start));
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
                .with_help(match self.peek() {
                    Token::Colon => "a map is written with brackets: `[\"a\": 1]`",
                    _ => "put each item on its own line",
                }))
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

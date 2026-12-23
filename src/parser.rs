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
//!   factor     *  /  //
//!   unary      -
//!   primary    literals, variables, calls, groupings, blocks, if, while
//!
//! Every node gets the span from its first token to its last (D18). The
//! parser stops at the first syntax error.

use std::rc::Rc;

use crate::ast::{BinaryOp, Expr, ExprKind, Function, LogicalOp, Param, Type, UnaryOp};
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
                self.expect(&Token::Assign, "Expected '=' after the name")?;
                let value = self.expression()?;
                let kind = ExprKind::Declare {
                    name,
                    mutable,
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
            _ => self.expression(),
        }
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
        let (name, span) = self.ident("Expected a type")?;
        Type::from_name(&name).ok_or_else(|| {
            Diagnostic::new(Code::E111, span, format!("Unknown type '{}'", name))
                .with_help("the types are Int, Float, Bool, String and Nil")
        })
    }

    /// `( expr, expr, ... )`, with newlines allowed inside.
    fn arguments(&mut self) -> Parsed<Vec<Expr>> {
        self.expect(&Token::LParen, "Expected '('")?;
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
        while self.check(&Token::Or) {
            self.advance();
            let right = self.and()?;
            expr = Self::logical(expr, LogicalOp::Or, right);
        }
        Ok(expr)
    }

    fn and(&mut self) -> Parsed<Expr> {
        let mut expr = self.not()?;
        while self.check(&Token::And) {
            self.advance();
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
            let op = match self.peek() {
                Token::EqEq => BinaryOp::Equal,
                Token::BangEq => BinaryOp::NotEqual,
                _ => break,
            };
            self.advance();
            let right = self.comparison()?;
            expr = Self::binary(expr, op, right);
        }
        Ok(expr)
    }

    fn comparison(&mut self) -> Parsed<Expr> {
        let mut expr = self.term()?;
        loop {
            let op = match self.peek() {
                Token::Less => BinaryOp::Less,
                Token::LessEq => BinaryOp::LessEqual,
                Token::Greater => BinaryOp::Greater,
                Token::GreaterEq => BinaryOp::GreaterEqual,
                _ => break,
            };
            self.advance();
            let right = self.term()?;
            expr = Self::binary(expr, op, right);
        }
        Ok(expr)
    }

    fn term(&mut self) -> Parsed<Expr> {
        let mut expr = self.factor()?;
        loop {
            let op = match self.peek() {
                Token::Plus => BinaryOp::Add,
                Token::Minus => BinaryOp::Sub,
                _ => break,
            };
            self.advance();
            let right = self.factor()?;
            expr = Self::binary(expr, op, right);
        }
        Ok(expr)
    }

    fn factor(&mut self) -> Parsed<Expr> {
        let mut expr = self.unary()?;
        loop {
            let op = match self.peek() {
                Token::Star => BinaryOp::Mul,
                Token::Slash => BinaryOp::Div,
                Token::SlashSlash => BinaryOp::FloorDiv,
                _ => break,
            };
            self.advance();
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
        self.primary()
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
                let inner = self.expression()?;
                self.expect(&Token::RParen, "Expected ')' after expression")?;
                return Ok(self.node(ExprKind::Grouping(Box::new(inner)), start));
            }
            Token::LBrace => return self.block(),
            Token::If => return self.if_expr(),
            Token::While => return self.while_expr(),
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
        let items = self.items();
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

        let kind = ExprKind::While {
            condition: Box::new(condition),
            invariants,
            body: Box::new(body?),
        };
        Ok(self.node(kind, start))
    }

    // --- Helpers ---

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
                .with_help("put each item on its own line"))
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

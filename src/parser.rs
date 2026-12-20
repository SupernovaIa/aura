//! Recursive-descent parser: turns tokens into an AST.
//!
//! A program is a sequence of items separated by newlines. Items are
//! expressions (D2); `print`, `let`/`var`, assignment, `break`, `continue`,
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

use std::rc::Rc;

use crate::ast::{BinaryOp, Expr, Function, LogicalOp, Param, Type, UnaryOp};
use crate::token::Token;

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    /// How many loops enclose the current position, to reject a stray
    /// `break` or `continue` before running anything.
    loop_depth: usize,
    /// How many blocks enclose the current position: `fn` needs zero.
    block_depth: usize,
    /// Whether we are inside a function body, where `return` is allowed.
    in_function: bool,
}

impl Parser {
    pub fn new(tokens: Vec<Token>) -> Self {
        Parser {
            tokens,
            pos: 0,
            loop_depth: 0,
            block_depth: 0,
            in_function: false,
        }
    }

    pub fn parse(&mut self) -> Result<Vec<Expr>, String> {
        let items = self.items()?;
        if !self.is_at_end() {
            return Err(format!("Unexpected token: {:?}", self.peek()));
        }
        Ok(items)
    }

    /// Items up to the end of input or a closing `}` (not consumed).
    fn items(&mut self) -> Result<Vec<Expr>, String> {
        let mut items = Vec::new();
        self.skip_newlines();
        while !self.is_at_end() && !self.check(&Token::RBrace) {
            items.push(self.item()?);
            self.consume_terminator()?;
            self.skip_newlines();
        }
        Ok(items)
    }

    fn item(&mut self) -> Result<Expr, String> {
        match self.peek().clone() {
            Token::Print => {
                self.advance();
                let value = self.expression()?;
                Ok(Expr::Print(Box::new(value)))
            }
            Token::Let | Token::Var => {
                let mutable = self.check(&Token::Var);
                self.advance();
                let name = match self.peek().clone() {
                    Token::Ident(name) => name,
                    other => {
                        return Err(format!(
                            "Expected a name after `{}`, found {:?}",
                            if mutable { "var" } else { "let" },
                            other
                        ));
                    }
                };
                self.advance();
                self.expect(&Token::Assign, "Expected '=' after the name")?;
                let value = self.expression()?;
                Ok(Expr::Declare {
                    name,
                    mutable,
                    value: Box::new(value),
                })
            }
            Token::Ident(name) if self.peek_at(1) == &Token::Assign => {
                self.advance(); // ident
                self.advance(); // '='
                let value = self.expression()?;
                Ok(Expr::Assign {
                    name,
                    value: Box::new(value),
                })
            }
            Token::Break | Token::Continue => {
                let is_break = self.check(&Token::Break);
                if self.loop_depth == 0 {
                    return Err(format!(
                        "`{}` outside a loop",
                        if is_break { "break" } else { "continue" }
                    ));
                }
                self.advance();
                Ok(if is_break { Expr::Break } else { Expr::Continue })
            }
            Token::Return => {
                if !self.in_function {
                    return Err("`return` outside a function".to_string());
                }
                self.advance();
                let value = if self.at_terminator() {
                    None
                } else {
                    Some(Box::new(self.expression()?))
                };
                Ok(Expr::Return(value))
            }
            Token::Fn => {
                if self.block_depth > 0 {
                    return Err(
                        "Functions are declared at the top level, not inside a block or function"
                            .to_string(),
                    );
                }
                self.function()
            }
            _ => self.expression(),
        }
    }

    /// `fn name(a: T, b: T) -> T { body }`; `-> T` is optional (then `Nil`).
    /// Newlines are allowed inside the parameter list and before the body.
    fn function(&mut self) -> Result<Expr, String> {
        self.advance(); // 'fn'
        let name = self.ident("Expected a function name after `fn`")?;
        self.expect(&Token::LParen, "Expected '(' after the function name")?;

        let mut params: Vec<Param> = Vec::new();
        self.skip_newlines();
        while !self.check(&Token::RParen) {
            let param = self.ident("Expected a parameter name")?;
            if params.iter().any(|p| p.name == param) {
                return Err(format!(
                    "Parameter '{}' appears twice in function '{}'",
                    param, name
                ));
            }
            self.expect(&Token::Colon, "Expected ':' and a type after the parameter name")?;
            let ty = self.type_name()?;
            params.push(Param { name: param, ty });
            self.skip_newlines();
            if self.check(&Token::Comma) {
                self.advance();
                self.skip_newlines();
            } else if !self.check(&Token::RParen) {
                return Err(format!(
                    "Expected ',' or ')' in the parameters, found {:?}",
                    self.peek()
                ));
            }
        }
        self.advance(); // ')'

        let return_type = if self.check(&Token::Arrow) {
            self.advance();
            self.type_name()?
        } else {
            Type::Nil
        };

        self.skip_newlines();
        let was_in_function = self.in_function;
        self.in_function = true;
        let body = self.block();
        self.in_function = was_in_function;

        Ok(Expr::Function(Rc::new(Function {
            name,
            params,
            return_type,
            body: body?,
        })))
    }

    fn type_name(&mut self) -> Result<Type, String> {
        let name = self.ident("Expected a type")?;
        Type::from_name(&name).ok_or_else(|| {
            format!(
                "Unknown type '{}' (types are Int, Float, Bool, String and Nil)",
                name
            )
        })
    }

    /// `( expr, expr, ... )`, with newlines allowed inside.
    fn arguments(&mut self) -> Result<Vec<Expr>, String> {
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
                return Err(format!(
                    "Expected ',' or ')' in the arguments, found {:?}",
                    self.peek()
                ));
            }
        }
        self.advance(); // ')'
        Ok(args)
    }

    fn expression(&mut self) -> Result<Expr, String> {
        self.or()
    }

    fn or(&mut self) -> Result<Expr, String> {
        let mut expr = self.and()?;
        while self.check(&Token::Or) {
            self.advance();
            let right = self.and()?;
            expr = Expr::Logical {
                left: Box::new(expr),
                op: LogicalOp::Or,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    fn and(&mut self) -> Result<Expr, String> {
        let mut expr = self.not()?;
        while self.check(&Token::And) {
            self.advance();
            let right = self.not()?;
            expr = Expr::Logical {
                left: Box::new(expr),
                op: LogicalOp::And,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    /// `not` binds looser than comparisons, as in Python:
    /// `not a == b` means `not (a == b)`.
    fn not(&mut self) -> Result<Expr, String> {
        if self.check(&Token::Not) {
            self.advance();
            let right = self.not()?;
            return Ok(Expr::Unary {
                op: UnaryOp::Not,
                right: Box::new(right),
            });
        }
        self.equality()
    }

    fn equality(&mut self) -> Result<Expr, String> {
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

    fn comparison(&mut self) -> Result<Expr, String> {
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

    fn term(&mut self) -> Result<Expr, String> {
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

    fn factor(&mut self) -> Result<Expr, String> {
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

    fn unary(&mut self) -> Result<Expr, String> {
        if self.check(&Token::Minus) {
            self.advance();
            let right = self.unary()?;
            return Ok(Expr::Unary {
                op: UnaryOp::Negate,
                right: Box::new(right),
            });
        }
        self.primary()
    }

    fn primary(&mut self) -> Result<Expr, String> {
        let expr = match self.peek().clone() {
            Token::Int(n) => Expr::Int(n),
            Token::Float(x) => Expr::Float(x),
            Token::Str(s) => Expr::Str(s),
            Token::True => Expr::Bool(true),
            Token::False => Expr::Bool(false),
            Token::Nil => Expr::Nil,
            Token::Ident(name) if self.peek_at(1) == &Token::LParen => {
                self.advance(); // name
                let args = self.arguments()?;
                return Ok(Expr::Call { name, args });
            }
            Token::Ident(name) => Expr::Variable(name),
            Token::LParen => {
                self.advance();
                let inner = self.expression()?;
                self.expect(&Token::RParen, "Expected ')' after expression")?;
                return Ok(Expr::Grouping(Box::new(inner)));
            }
            Token::LBrace => return self.block(),
            Token::If => return self.if_expr(),
            Token::While => return self.while_expr(),
            other => return Err(format!("Unexpected token: {:?}", other)),
        };
        self.advance();
        Ok(expr)
    }

    /// `{ items }`
    fn block(&mut self) -> Result<Expr, String> {
        self.expect(&Token::LBrace, "Expected '{'")?;
        self.block_depth += 1;
        let items = self.items();
        self.block_depth -= 1;
        let items = items?;
        self.expect(&Token::RBrace, "Expected '}' to close the block")?;
        Ok(Expr::Block(items))
    }

    /// `if cond { ... } (else if ... | else { ... })?`
    /// `else` may start on the line after the closing `}`.
    fn if_expr(&mut self) -> Result<Expr, String> {
        self.advance(); // 'if'
        let condition = self.expression()?;
        let then_branch = self.block()?;

        let before_newlines = self.pos;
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
            None
        };

        Ok(Expr::If {
            condition: Box::new(condition),
            then_branch: Box::new(then_branch),
            else_branch,
        })
    }

    /// `while cond (invariant expr)? { ... }`
    fn while_expr(&mut self) -> Result<Expr, String> {
        self.advance(); // 'while'
        let condition = self.expression()?;
        let invariant = if self.check(&Token::Invariant) {
            self.advance();
            Some(Box::new(self.expression()?))
        } else {
            None
        };

        self.loop_depth += 1;
        let body = self.block();
        self.loop_depth -= 1;

        Ok(Expr::While {
            condition: Box::new(condition),
            invariant,
            body: Box::new(body?),
        })
    }

    // --- Helpers ---

    fn binary(left: Expr, op: BinaryOp, right: Expr) -> Expr {
        Expr::Binary {
            left: Box::new(left),
            op,
            right: Box::new(right),
        }
    }

    /// An item ends at a newline, at the end of input, or right before the
    /// `}` that closes its block (so `{ a }` works on one line).
    fn consume_terminator(&mut self) -> Result<(), String> {
        if self.at_terminator() {
            Ok(())
        } else {
            Err(format!("Expected end of line, found {:?}", self.peek()))
        }
    }

    fn at_terminator(&self) -> bool {
        self.is_at_end() || self.check(&Token::Newline) || self.check(&Token::RBrace)
    }

    fn ident(&mut self, message: &str) -> Result<String, String> {
        match self.peek().clone() {
            Token::Ident(name) => {
                self.advance();
                Ok(name)
            }
            other => Err(format!("{}, found {:?}", message, other)),
        }
    }

    fn expect(&mut self, token: &Token, message: &str) -> Result<(), String> {
        if self.check(token) {
            self.advance();
            Ok(())
        } else {
            Err(format!("{}, found {:?}", message, self.peek()))
        }
    }

    fn skip_newlines(&mut self) {
        while self.check(&Token::Newline) {
            self.advance();
        }
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn peek_at(&self, offset: usize) -> &Token {
        self.tokens.get(self.pos + offset).unwrap_or(&Token::Eof)
    }

    fn check(&self, token: &Token) -> bool {
        self.peek() == token
    }

    fn advance(&mut self) {
        if !self.is_at_end() {
            self.pos += 1;
        }
    }

    fn is_at_end(&self) -> bool {
        matches!(self.peek(), Token::Eof)
    }
}

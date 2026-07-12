//! Recursive-descent parser: turns tokens into an AST.
//!
//! Precedence, from lowest to highest:
//!   equality   ==  !=
//!   comparison <  <=  >  >=
//!   term       +  -
//!   factor     *  /
//!   unary      -  !
//!   primary    literals, variables, groupings

use crate::ast::{BinaryOp, Expr, Stmt, UnaryOp};
use crate::token::Token;

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    pub fn new(tokens: Vec<Token>) -> Self {
        Parser { tokens, pos: 0 }
    }

    pub fn parse(&mut self) -> Result<Vec<Stmt>, String> {
        let mut statements = Vec::new();
        self.skip_newlines();
        while !self.is_at_end() {
            statements.push(self.statement()?);
            self.consume_terminator()?;
            self.skip_newlines();
        }
        Ok(statements)
    }

    fn statement(&mut self) -> Result<Stmt, String> {
        if self.check(&Token::Print) {
            self.advance();
            let value = self.expression()?;
            return Ok(Stmt::Print(value));
        }

        // Lookahead for an assignment: Ident '=' ...
        if let Token::Ident(name) = self.peek().clone() {
            if self.peek_at(1) == &Token::Assign {
                self.advance(); // ident
                self.advance(); // '='
                let value = self.expression()?;
                return Ok(Stmt::Assign { name, value });
            }
        }

        Ok(Stmt::Expression(self.expression()?))
    }

    fn expression(&mut self) -> Result<Expr, String> {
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
            expr = Expr::Binary {
                left: Box::new(expr),
                op,
                right: Box::new(right),
            };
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
            expr = Expr::Binary {
                left: Box::new(expr),
                op,
                right: Box::new(right),
            };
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
            expr = Expr::Binary {
                left: Box::new(expr),
                op,
                right: Box::new(right),
            };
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
            expr = Expr::Binary {
                left: Box::new(expr),
                op,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    fn unary(&mut self) -> Result<Expr, String> {
        let op = match self.peek() {
            Token::Minus => Some(UnaryOp::Negate),
            Token::Bang => Some(UnaryOp::Not),
            _ => None,
        };
        if let Some(op) = op {
            self.advance();
            let right = self.unary()?;
            return Ok(Expr::Unary {
                op,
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
            Token::Ident(name) => Expr::Variable(name),
            Token::LParen => {
                self.advance();
                let inner = self.expression()?;
                if !self.check(&Token::RParen) {
                    return Err("Expected ')' after expression".to_string());
                }
                self.advance();
                return Ok(Expr::Grouping(Box::new(inner)));
            }
            other => return Err(format!("Unexpected token: {:?}", other)),
        };
        self.advance();
        Ok(expr)
    }

    // --- Helpers ---

    fn consume_terminator(&mut self) -> Result<(), String> {
        if self.is_at_end() || self.check(&Token::Newline) {
            Ok(())
        } else {
            Err(format!(
                "Expected end of statement, found {:?}",
                self.peek()
            ))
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

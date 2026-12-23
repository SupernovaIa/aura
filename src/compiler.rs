//! The compiler (D22): from a checked and verified program to bytecode.
//!
//! One pass over the AST. Types are worked out on the way, bottom up: the
//! checker has already made sure they fit. Contracts, invariants and asserts
//! leave no code, because the verifier has proven them.
//!
//! Registers are handed out like a stack: a variable takes the next free one
//! until its block ends, and what an expression needs on the way goes above
//! the variables and is released when its value is ready.

use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{BinaryOp, Expr, ExprKind, Function, LogicalOp, Type, UnaryOp};
use crate::bytecode::{Instr, Program, Reg, Routine};
use crate::diagnostic::Span;
use crate::verifier::assignments;

pub fn compile(items: &[Expr]) -> Program {
    let functions: Vec<&Rc<Function>> = items
        .iter()
        .filter_map(|item| match &item.kind {
            ExprKind::Function(function) => Some(function),
            _ => None,
        })
        .collect();
    let mut shared = Shared {
        functions: functions
            .iter()
            .enumerate()
            .map(|(i, function)| (function.name.clone(), (i as u32, function.return_type)))
            .collect(),
        constants: Vec::new(),
        known: HashMap::new(),
    };

    let mut routines = Vec::new();
    for function in functions {
        let mut compiler = Compiler::new(&mut shared);
        for param in &function.params {
            let value = compiler.fresh(param.ty);
            compiler.scopes[0].push((param.name.clone(), value));
        }
        if let Some(value) = compiler.expr(&function.body, None) {
            compiler.leave(value, function.body.span);
        }
        routines.push(compiler.finish(&function.name));
    }

    let mut compiler = Compiler::new(&mut shared);
    if compiler.items(items, None).is_some() {
        let end = items.last().map_or(Span::default(), |item| item.span);
        compiler.emit(Instr::ReturnNil, end);
    }
    routines.push(compiler.finish(""));
    Program {
        routines,
        constants: shared.constants,
    }
}

/// What all the functions of a program have in common.
struct Shared {
    functions: HashMap<String, (u32, Type)>,
    constants: Vec<Rc<str>>,
    known: HashMap<String, u32>,
}

/// Where a value is.
#[derive(Clone, Copy, PartialEq)]
enum At {
    /// A register of the file its type goes in.
    Reg(Reg),
    /// An `Int` known now. It takes a register only if something needs it.
    Const(i64),
    /// `nil`.
    Nowhere,
}

#[derive(Clone, Copy)]
struct Value {
    ty: Type,
    at: At,
}

const NIL: Value = Value {
    ty: Type::Nil,
    at: At::Nowhere,
};

/// How many registers of each file are taken.
#[derive(Clone, Copy)]
struct Taken {
    numbers: Reg,
    texts: Reg,
}

struct Loop {
    /// Jumps to the condition, and out of the loop, still without a target.
    continues: Vec<usize>,
    breaks: Vec<usize>,
}

struct Compiler<'a> {
    shared: &'a mut Shared,
    code: Vec<Instr>,
    spans: Vec<Span>,
    scopes: Vec<Vec<(String, Value)>>,
    loops: Vec<Loop>,
    taken: Taken,
    most: Taken,
}

/// The value of an expression, or `None` if it never finishes: it always
/// ends in `return`, `break` or `continue`.
type Eval = Option<Value>;

impl<'a> Compiler<'a> {
    fn new(shared: &'a mut Shared) -> Self {
        let none = Taken { numbers: 0, texts: 0 };
        Compiler {
            shared,
            code: Vec::new(),
            spans: Vec::new(),
            scopes: vec![Vec::new()],
            loops: Vec::new(),
            taken: none,
            most: none,
        }
    }

    fn finish(self, name: &str) -> Routine {
        Routine {
            name: name.to_string(),
            code: self.code,
            spans: self.spans,
            numbers: self.most.numbers,
            texts: self.most.texts,
        }
    }

    // --- Code ---

    fn emit(&mut self, instr: Instr, span: Span) -> usize {
        self.code.push(instr);
        self.spans.push(span);
        self.code.len() - 1
    }

    fn here(&self) -> u32 {
        self.code.len() as u32
    }

    /// Make these jumps land at `target`.
    fn land(&mut self, jumps: Vec<usize>, target: u32) {
        for jump in jumps {
            match &mut self.code[jump] {
                Instr::Jump(to)
                | Instr::JumpIf(_, to)
                | Instr::JumpIfNot(_, to)
                | Instr::JumpIfEqual(_, _, to)
                | Instr::JumpIfNotEqual(_, _, to)
                | Instr::JumpIfLess(_, _, to)
                | Instr::JumpIfLessEqual(_, _, to)
                | Instr::JumpIfEqualConst(_, _, to)
                | Instr::JumpIfNotEqualConst(_, _, to)
                | Instr::JumpIfLessConst(_, _, to)
                | Instr::JumpIfLessEqualConst(_, _, to)
                | Instr::JumpIfGreaterConst(_, _, to)
                | Instr::JumpIfGreaterEqualConst(_, _, to) => *to = target,
                other => unreachable!("{:?} is not a jump", other),
            }
        }
    }

    // --- Registers ---

    /// The next free register for a value of this type.
    fn fresh(&mut self, ty: Type) -> Value {
        let at = match ty {
            Type::Nil => At::Nowhere,
            Type::String => {
                self.taken.texts += 1;
                self.most.texts = self.most.texts.max(self.taken.texts);
                At::Reg(self.taken.texts - 1)
            }
            _ => {
                self.taken.numbers += 1;
                self.most.numbers = self.most.numbers.max(self.taken.numbers);
                At::Reg(self.taken.numbers - 1)
            }
        };
        Value { ty, at }
    }

    /// Where to put a result: the register asked for, or a fresh one.
    fn target(&mut self, ty: Type, into: Option<Reg>) -> (Reg, Value) {
        let value = match into {
            Some(reg) => Value { ty, at: At::Reg(reg) },
            None => self.fresh(ty),
        };
        match value.at {
            At::Reg(reg) => (reg, value),
            _ => unreachable!("nil is never computed"),
        }
    }

    /// The register of a value, giving it one if it is a constant.
    fn reg(&mut self, value: Value, span: Span) -> Reg {
        match value.at {
            At::Reg(reg) => reg,
            At::Const(n) => {
                let (reg, _) = self.target(Type::Int, None);
                self.emit(Instr::Int(reg, n), span);
                reg
            }
            At::Nowhere => unreachable!("nil has no register"),
        }
    }

    fn copy(&mut self, from: Value, to: Value, span: Span) {
        let At::Reg(d) = to.at else { return };
        match from.at {
            At::Const(n) => {
                self.emit(Instr::Int(d, n), span);
            }
            At::Reg(a) if a != d => {
                let instr = match to.ty {
                    Type::String => Instr::MoveText(d, a),
                    _ => Instr::Move(d, a),
                };
                self.emit(instr, span);
            }
            _ => {}
        }
    }

    /// Release everything taken since `before`, except this value, which
    /// ends up in the first register released. A variable from before stays
    /// where it is unless `own` asks for a copy.
    fn keep(&mut self, value: Value, before: Taken, own: bool, span: Span) -> Value {
        self.taken = before;
        let limit = match value.ty {
            Type::String => before.texts,
            _ => before.numbers,
        };
        match value.at {
            At::Reg(reg) if own || reg >= limit => {}
            At::Const(_) if own => {}
            _ => return value,
        }
        let kept = self.fresh(value.ty);
        self.copy(value, kept, span);
        kept
    }

    fn lookup(&self, name: &str) -> Value {
        self.scopes
            .iter()
            .rev()
            .flat_map(|scope| scope.iter().rev())
            .find(|(other, _)| other == name)
            .map(|(_, value)| *value)
            .expect("the checker rejects undefined names")
    }

    // --- Expressions ---

    fn items(&mut self, items: &[Expr], into: Option<Reg>) -> Eval {
        let mut last = NIL;
        for (i, item) in items.iter().enumerate() {
            let is_last = i + 1 == items.len();
            let before = self.taken;
            last = self.expr(item, if is_last { into } else { None })?;
            if !is_last && !matches!(item.kind, ExprKind::Declare { .. }) {
                self.taken = before;
            }
        }
        Some(last)
    }

    /// Compile an expression. Its value goes in the register `into` if there
    /// is a choice; the caller must look where it ended up. `into` is only
    /// written once everything the expression reads has been read.
    fn expr(&mut self, expr: &Expr, into: Option<Reg>) -> Eval {
        let span = expr.span;
        match &expr.kind {
            ExprKind::Int(n) => Some(Value {
                ty: Type::Int,
                at: At::Const(*n),
            }),
            ExprKind::Float(x) => {
                let (d, value) = self.target(Type::Float, into);
                self.emit(Instr::Float(d, *x), span);
                Some(value)
            }
            ExprKind::Str(text) => {
                let constant = self.constant(text);
                let (d, value) = self.target(Type::String, into);
                self.emit(Instr::Text(d, constant), span);
                Some(value)
            }
            ExprKind::Bool(b) => {
                let (d, value) = self.target(Type::Bool, into);
                self.emit(Instr::Int(d, i64::from(*b)), span);
                Some(value)
            }
            ExprKind::Nil => Some(NIL),
            ExprKind::Variable(name) => Some(self.lookup(name)),
            ExprKind::Grouping(inner) => self.expr(inner, into),
            ExprKind::Unary { op, right } => {
                let before = self.taken;
                let right = self.expr(right, None)?;
                let a = self.reg(right, span);
                self.taken = before;
                let (d, value) = self.target(right.ty, into);
                let instr = match (op, right.ty) {
                    (UnaryOp::Not, _) => Instr::Not(d, a),
                    (UnaryOp::Negate, Type::Float) => Instr::NegateFloat(d, a),
                    (UnaryOp::Negate, _) => Instr::Negate(d, a),
                };
                self.emit(instr, span);
                Some(value)
            }
            ExprKind::Binary { left, op, right } => self.binary(left, *op, right, span, into),
            ExprKind::Logical { .. } => {
                let no = self.jumps(expr, false)?;
                let (d, value) = self.target(Type::Bool, into);
                self.emit(Instr::Int(d, 1), span);
                let end = self.emit(Instr::Jump(0), span);
                let here = self.here();
                self.land(no, here);
                self.emit(Instr::Int(d, 0), span);
                let here = self.here();
                self.land(vec![end], here);
                Some(value)
            }
            ExprKind::Print(inner) => {
                let before = self.taken;
                let value = self.expr(inner, None)?;
                let instr = match value.ty {
                    Type::Nil => Instr::PrintNil,
                    Type::Int => Instr::PrintInt(self.reg(value, span)),
                    Type::Float => Instr::PrintFloat(self.reg(value, span)),
                    Type::Bool => Instr::PrintBool(self.reg(value, span)),
                    Type::String => Instr::PrintText(self.reg(value, span)),
                };
                self.emit(instr, span);
                self.taken = before;
                Some(NIL)
            }
            // Proven by the verifier.
            ExprKind::Assert(_) => Some(NIL),
            ExprKind::Declare { name, value, .. } => {
                let before = self.taken;
                let value = self.expr(value, None)?;
                let value = self.keep(value, before, true, span);
                let scope = self.scopes.last_mut().expect("there is always a scope");
                scope.push((name.clone(), value));
                Some(NIL)
            }
            ExprKind::Assign { name, value } => {
                let before = self.taken;
                let variable = self.lookup(name);
                let into = match variable.at {
                    At::Reg(reg) => Some(reg),
                    _ => None,
                };
                let value = self.expr(value, into)?;
                self.copy(value, variable, span);
                self.taken = before;
                Some(NIL)
            }
            ExprKind::Block(items) => {
                let before = self.taken;
                self.scopes.push(Vec::new());
                let value = self.items(items, into);
                self.scopes.pop();
                let Some(value) = value else {
                    self.taken = before;
                    return None;
                };
                Some(self.settle(value, before, into, span))
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => self.choose(condition, then_branch, else_branch.as_deref(), span, into),
            ExprKind::While {
                condition, body, ..
            } => self.repeat(condition, body),
            ExprKind::Break | ExprKind::Continue => {
                let jump = self.emit(Instr::Jump(0), span);
                let current = self.loops.last_mut().expect("the parser checks it");
                match expr.kind {
                    ExprKind::Break => current.breaks.push(jump),
                    _ => current.continues.push(jump),
                }
                None
            }
            ExprKind::Function(_) => Some(NIL),
            ExprKind::Return(value) => {
                let value = match value {
                    Some(value) => self.expr(value, None)?,
                    None => NIL,
                };
                self.leave(value, span);
                None
            }
            ExprKind::Call { name, args } => {
                let window = self.taken;
                for arg in args {
                    let before = self.taken;
                    let value = self.expr(arg, None)?;
                    self.keep(value, before, true, arg.span);
                }
                self.taken = window;
                let (function, return_type) = self.shared.functions[name];
                self.emit(
                    Instr::Call {
                        function,
                        numbers: window.numbers,
                        texts: window.texts,
                    },
                    span,
                );
                Some(self.fresh(return_type))
            }
        }
    }

    /// `keep`, for a value that may already be where the caller asked.
    fn settle(&mut self, value: Value, before: Taken, into: Option<Reg>, span: Span) -> Value {
        if into.is_some_and(|reg| value.at == At::Reg(reg)) {
            self.taken = before;
            return value;
        }
        self.keep(value, before, false, span)
    }

    fn constant(&mut self, text: &str) -> u32 {
        if let Some(&constant) = self.shared.known.get(text) {
            return constant;
        }
        let constant = self.shared.constants.len() as u32;
        self.shared.constants.push(Rc::from(text));
        self.shared.known.insert(text.to_string(), constant);
        constant
    }

    fn leave(&mut self, value: Value, span: Span) {
        let instr = match value.ty {
            Type::Nil => Instr::ReturnNil,
            Type::String => Instr::ReturnText(self.reg(value, span)),
            _ => Instr::Return(self.reg(value, span)),
        };
        self.emit(instr, span);
    }

    /// Both sides of an operation. The left one is read before the right one
    /// runs, so if that assigns a variable, the left side needs a copy.
    fn sides(&mut self, left: &Expr, right: &Expr) -> Option<(Value, Value)> {
        let before = self.taken;
        let mut a = self.expr(left, None)?;
        if matches!(a.at, At::Reg(_)) {
            let mut assigned = Vec::new();
            assignments(right, &mut assigned);
            if !assigned.is_empty() {
                a = self.keep(a, before, true, left.span);
            }
        }
        let b = self.expr(right, None)?;
        Some((a, b))
    }

    fn binary(
        &mut self,
        left: &Expr,
        op: BinaryOp,
        right: &Expr,
        span: Span,
        into: Option<Reg>,
    ) -> Eval {
        let before = self.taken;
        let (left, right) = self.sides(left, right)?;
        Some(self.operate(left, op, right, before, span, into))
    }

    /// An operation on two values already computed. `before` is what was
    /// taken before them.
    fn operate(
        &mut self,
        left: Value,
        op: BinaryOp,
        right: Value,
        before: Taken,
        span: Span,
        into: Option<Reg>,
    ) -> Value {
        use BinaryOp::*;
        if left.ty == Type::Nil {
            // `nil == nil`: both sides have run, and there is one answer.
            self.taken = before;
            let (d, value) = self.target(Type::Bool, into);
            self.emit(Instr::Int(d, i64::from(matches!(op, Equal))), span);
            return value;
        }

        let floats = left.ty == Type::Float || right.ty == Type::Float || matches!(op, Div);
        if floats {
            let a = self.float(left, span);
            let b = self.float(right, span);
            self.taken = before;
            let compares = matches!(op, Equal | NotEqual | Less | LessEqual | Greater | GreaterEqual);
            let ty = if compares { Type::Bool } else { Type::Float };
            let (d, value) = self.target(ty, into);
            let instr = match op {
                Add => Instr::AddFloat(d, a, b),
                Sub => Instr::SubFloat(d, a, b),
                Mul => Instr::MulFloat(d, a, b),
                Div => Instr::DivFloat(d, a, b),
                FloorDiv => Instr::FloorDivFloat(d, a, b),
                Equal | NotEqual => Instr::EqualFloat(d, a, b),
                Less => Instr::LessFloat(d, a, b),
                LessEqual => Instr::LessEqualFloat(d, a, b),
                Greater => Instr::LessFloat(d, b, a),
                GreaterEqual => Instr::LessEqualFloat(d, b, a),
            };
            self.emit(instr, span);
            if matches!(op, NotEqual) {
                self.emit(Instr::Not(d, d), span);
            }
            return value;
        }

        if left.ty == Type::String {
            let (a, b) = (self.reg(left, span), self.reg(right, span));
            self.taken = before;
            if matches!(op, Add) {
                let (d, value) = self.target(Type::String, into);
                self.emit(Instr::Join(d, a, b), span);
                return value;
            }
            let (d, value) = self.target(Type::Bool, into);
            self.emit(Instr::EqualText(d, a, b), span);
            if matches!(op, NotEqual) {
                self.emit(Instr::Not(d, d), span);
            }
            return value;
        }

        // Int, or two Bools compared.
        let small = |value: Value| match value.at {
            At::Const(n) => i32::try_from(n).ok(),
            _ => None,
        };
        let arithmetic = matches!(op, Add | Sub | Mul | FloorDiv);
        // One side in the instruction itself, when it is a small constant.
        // Subtracting `k` is adding `-k`, with the same overflows.
        let with_const = match (op, small(left), small(right)) {
            (Add, _, Some(k)) => Some((left, k)),
            (Add, Some(k), _) => Some((right, k)),
            (Sub, _, Some(k)) => k.checked_neg().map(|k| (left, k)),
            (Mul, _, Some(k)) => Some((left, k)),
            (Mul, Some(k), _) => Some((right, k)),
            (FloorDiv, _, Some(k)) if k > 0 => Some((left, k)),
            _ => None,
        };
        if let Some((other, k)) = with_const {
            let a = self.reg(other, span);
            self.taken = before;
            let (d, value) = self.target(Type::Int, into);
            let instr = match op {
                Mul => Instr::MulConst(d, a, k),
                FloorDiv => Instr::FloorDivConst(d, a, k),
                _ => Instr::AddConst(d, a, k),
            };
            self.emit(instr, span);
            return value;
        }

        let (a, b) = (self.reg(left, span), self.reg(right, span));
        self.taken = before;
        let ty = if arithmetic { Type::Int } else { Type::Bool };
        let (d, value) = self.target(ty, into);
        let instr = match op {
            Add => Instr::Add(d, a, b),
            Sub => Instr::Sub(d, a, b),
            Mul => Instr::Mul(d, a, b),
            FloorDiv | Div => Instr::FloorDiv(d, a, b),
            Equal => Instr::Equal(d, a, b),
            NotEqual => Instr::NotEqual(d, a, b),
            Less => Instr::Less(d, a, b),
            LessEqual => Instr::LessEqual(d, a, b),
            Greater => Instr::Less(d, b, a),
            GreaterEqual => Instr::LessEqual(d, b, a),
        };
        self.emit(instr, span);
        value
    }

    /// The register of a side of a Float operation, converting an `Int`.
    fn float(&mut self, value: Value, span: Span) -> Reg {
        if value.ty == Type::Float {
            return self.reg(value, span);
        }
        let (d, _) = self.target(Type::Float, None);
        match value.at {
            At::Const(n) => self.emit(Instr::Float(d, n as f64), span),
            _ => {
                let a = self.reg(value, span);
                self.emit(Instr::ToFloat(d, a), span)
            }
        };
        d
    }

    /// Compile a condition: jump away when it is `when`, carry on otherwise.
    /// Returns the jumps, to `land` where they should go.
    fn jumps(&mut self, condition: &Expr, when: bool) -> Option<Vec<usize>> {
        use BinaryOp::*;
        let span = condition.span;
        let before = self.taken;
        match &condition.kind {
            ExprKind::Grouping(inner) => self.jumps(inner, when),
            ExprKind::Bool(b) if *b == when => Some(vec![self.emit(Instr::Jump(0), span)]),
            ExprKind::Bool(_) => Some(Vec::new()),
            ExprKind::Unary {
                op: UnaryOp::Not,
                right,
            } => self.jumps(right, !when),
            ExprKind::Logical { left, op, right } => {
                // The answer the left side can give alone.
                let decides = matches!(op, LogicalOp::Or);
                let mut early = self.jumps(left, decides)?;
                // If the right side never finishes, only the left one jumps.
                let late = self.jumps(right, when).unwrap_or_default();
                if decides == when {
                    early.extend(late);
                    Some(early)
                } else {
                    let here = self.here();
                    self.land(early, here);
                    Some(late)
                }
            }
            ExprKind::Binary {
                left,
                op: op @ (Equal | NotEqual | Less | LessEqual | Greater | GreaterEqual),
                right,
            } => {
                let (a, b) = self.sides(left, right)?;
                let whole = |ty| matches!(ty, Type::Int | Type::Bool);
                if !(whole(a.ty) && whole(b.ty)) {
                    // The sides have run: finish it as a value.
                    let value = self.operate(a, *op, b, before, span, None);
                    let reg = self.reg(value, span);
                    self.taken = before;
                    return Some(vec![self.jump_if(reg, when, span)]);
                }
                let op = if when { *op } else { opposite(*op) };
                let instr = match (a.at, b.at) {
                    (At::Reg(a), At::Const(k)) if i32::try_from(k).is_ok() => {
                        jump_const(a, op, k as i32)
                    }
                    (At::Const(k), At::Reg(b)) if i32::try_from(k).is_ok() => {
                        jump_const(b, flipped(op), k as i32)
                    }
                    _ => {
                        let (a, b) = (self.reg(a, span), self.reg(b, span));
                        match op {
                            Equal => Instr::JumpIfEqual(a, b, 0),
                            NotEqual => Instr::JumpIfNotEqual(a, b, 0),
                            Less => Instr::JumpIfLess(a, b, 0),
                            LessEqual => Instr::JumpIfLessEqual(a, b, 0),
                            Greater => Instr::JumpIfLess(b, a, 0),
                            _ => Instr::JumpIfLessEqual(b, a, 0),
                        }
                    }
                };
                self.taken = before;
                Some(vec![self.emit(instr, span)])
            }
            _ => {
                let value = self.expr(condition, None)?;
                let reg = self.reg(value, span);
                self.taken = before;
                Some(vec![self.jump_if(reg, when, span)])
            }
        }
    }

    fn jump_if(&mut self, reg: Reg, when: bool, span: Span) -> usize {
        let instr = match when {
            true => Instr::JumpIf(reg, 0),
            false => Instr::JumpIfNot(reg, 0),
        };
        self.emit(instr, span)
    }

    /// Run one of two branches. Both leave their value in the same place.
    fn choose(
        &mut self,
        condition: &Expr,
        then_branch: &Expr,
        else_branch: Option<&Expr>,
        span: Span,
        into: Option<Reg>,
    ) -> Eval {
        let before = self.taken;
        let no = self.jumps(condition, false)?;
        let Some(else_branch) = else_branch else {
            self.expr(then_branch, None);
            self.taken = before;
            let here = self.here();
            self.land(no, here);
            return Some(NIL);
        };

        let mut result = None;
        let then_value = self.expr(then_branch, into);
        self.taken = before;
        if let Some(value) = then_value {
            result = Some(self.arrive(value, None, into, span));
        }
        let end = then_value.map(|_| self.emit(Instr::Jump(0), span));

        let here = self.here();
        self.land(no, here);
        self.taken = before;
        let else_value = self.expr(else_branch, into);
        self.taken = before;
        if let Some(value) = else_value {
            result = Some(self.arrive(value, result, into, span));
        } else if let (Some(value), None) = (result, into) {
            // Only the first branch gives a value: its register is taken.
            self.fresh(value.ty);
        }
        let here = self.here();
        self.land(end.into_iter().collect(), here);
        result
    }

    /// Put a branch's value where the `if` leaves its own: `place` if the
    /// other branch has already chosen it.
    fn arrive(&mut self, value: Value, place: Option<Value>, into: Option<Reg>, span: Span) -> Value {
        let to = match (value.ty, into) {
            (Type::Nil, _) => return NIL,
            (ty, Some(reg)) => Value { ty, at: At::Reg(reg) },
            // Always the first free register, so both branches agree.
            (ty, None) => self.fresh(ty),
        };
        debug_assert!(place.is_none_or(|place| place.at == to.at));
        self.copy(value, to, span);
        to
    }

    /// `while`: the condition goes after the body, so each turn takes one
    /// jump instead of two.
    fn repeat(&mut self, condition: &Expr, body: &Expr) -> Eval {
        let before = self.taken;
        let first = self.emit(Instr::Jump(0), condition.span);
        let top = self.here();
        self.loops.push(Loop {
            continues: vec![first],
            breaks: Vec::new(),
        });
        self.expr(body, None);
        self.taken = before;
        let finished = self.loops.pop().expect("pushed above");
        let here = self.here();
        self.land(finished.continues, here);
        let again = self.jumps(condition, true);
        self.taken = before;
        let finishes = again.is_some();
        self.land(again.unwrap_or_default(), top);
        let here = self.here();
        self.land(finished.breaks, here);
        finishes.then_some(NIL)
    }
}

fn opposite(op: BinaryOp) -> BinaryOp {
    use BinaryOp::*;
    match op {
        Equal => NotEqual,
        NotEqual => Equal,
        Less => GreaterEqual,
        LessEqual => Greater,
        Greater => LessEqual,
        GreaterEqual => Less,
        other => other,
    }
}

/// The same comparison with its sides swapped.
fn flipped(op: BinaryOp) -> BinaryOp {
    use BinaryOp::*;
    match op {
        Less => Greater,
        LessEqual => GreaterEqual,
        Greater => Less,
        GreaterEqual => LessEqual,
        other => other,
    }
}

fn jump_const(a: Reg, op: BinaryOp, k: i32) -> Instr {
    use BinaryOp::*;
    match op {
        Equal => Instr::JumpIfEqualConst(a, k, 0),
        NotEqual => Instr::JumpIfNotEqualConst(a, k, 0),
        Less => Instr::JumpIfLessConst(a, k, 0),
        LessEqual => Instr::JumpIfLessEqualConst(a, k, 0),
        Greater => Instr::JumpIfGreaterConst(a, k, 0),
        _ => Instr::JumpIfGreaterEqualConst(a, k, 0),
    }
}

//! The compiler (D22): from a checked and verified program to bytecode.
//!
//! One pass over the AST. Types are worked out on the way, bottom up: the
//! checker has already made sure they fit. Contracts, invariants and asserts
//! leave no code, because the verifier has proven them.
//!
//! Registers are handed out like a stack: a variable takes the next free one
//! until its block ends, and what an expression needs on the way goes above
//! the variables and is released when its value is ready.
//!
//! A list is shared by every register that holds it, and copied when one of
//! them changes it while others exist. So a register that is released with a
//! list in it lets go of it (`Drop`): otherwise, the next change would copy
//! the whole list for nobody.

use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{
    BinaryOp, Change, Expr, ExprKind, FieldName, Function, Header, LogicalOp, Step, Struct, Type, UnaryOp,
};
use crate::builtin;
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
        types: Vec::new(),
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
        let params = function.params.iter().map(|param| param.ty).collect();
        routines.push(compiler.finish(&function.name, params, function.return_type));
    }

    let mut compiler = Compiler::new(&mut shared);
    if compiler.items(items, None).is_some() {
        let end = items.last().map_or(Span::default(), |item| item.span);
        compiler.emit(Instr::ReturnNil, end);
    }
    routines.push(compiler.finish("", Vec::new(), Type::Nil));
    Program {
        routines,
        constants: shared.constants,
        types: shared.types,
    }
}

/// What all the functions of a program have in common.
struct Shared {
    functions: HashMap<String, (u32, Type)>,
    constants: Vec<Rc<str>>,
    known: HashMap<String, u32>,
    types: Vec<Type>,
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

/// Whether values of this type go in an object register.
pub fn is_object(ty: Type) -> bool {
    matches!(ty, Type::String | Type::Maybe(_)) || ty.is_collection()
}

const NIL: Value = Value {
    ty: Type::Nil,
    at: At::Nowhere,
};

/// How many registers of each file are taken.
#[derive(Clone, Copy)]
struct Taken {
    numbers: Reg,
    objects: Reg,
}

/// Something that is out of its list, map or struct while it changes.
struct Moved {
    outer: Value,
    place: Place,
    item: Value,
}

/// Where a value is inside another.
#[derive(Clone, Copy)]
enum Place {
    /// The register with its position in a list, or its place in a map. In a
    /// path that is still to be followed, the index as the program gives it.
    Item(Reg),
    /// The number of a field.
    Field(u32),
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
        let none = Taken { numbers: 0, objects: 0 };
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

    fn finish(self, name: &str, params: Vec<Type>, result: Type) -> Routine {
        Routine {
            name: name.to_string(),
            params,
            result,
            code: self.code,
            spans: self.spans,
            numbers: self.most.numbers,
            objects: self.most.objects,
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
            match self.code[jump].target_mut() {
                Some(to) => *to = target,
                None => unreachable!("{:?} is not a jump", self.code[jump]),
            }
        }
    }

    // --- Registers ---

    /// The next free register for a value of this type.
    fn fresh(&mut self, ty: Type) -> Value {
        let at = match ty {
            Type::Nil => At::Nowhere,
            ty if is_object(ty) => {
                self.taken.objects += 1;
                self.most.objects = self.most.objects.max(self.taken.objects);
                At::Reg(self.taken.objects - 1)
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
                let instr = match is_object(to.ty) {
                    true => Instr::MoveObject(d, a),
                    false => Instr::Move(d, a),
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
        let limit = match is_object(value.ty) {
            true => before.objects,
            false => before.numbers,
        };
        match value.at {
            At::Reg(reg) if own || reg >= limit => {}
            At::Const(_) if own => {}
            _ => return value,
        }
        let kept = self.fresh(value.ty);
        self.copy(value, kept, span);
        self.drop_lists(&[value], before, kept, span);
        kept
    }

    /// Let go of the lists and maps that no longer have a register: the ones taken
    /// since `before`, unless `result` has taken their place.
    fn drop_lists(&mut self, values: &[Value], before: Taken, result: Value, span: Span) {
        for value in values {
            if let At::Reg(reg) = value.at
                && value.ty.is_collection()
                && reg >= before.objects
                && !(is_object(result.ty) && result.at == value.at)
            {
                self.emit(Instr::Drop(reg), span);
            }
        }
    }

    /// Compile an expression whose value is read after `later` has run. If
    /// that assigns a variable, the value needs a copy.
    fn hold(&mut self, expr: &Expr, later: &[&Expr]) -> Eval {
        let before = self.taken;
        let value = self.expr(expr, None)?;
        let mut assigned = Vec::new();
        for expr in later {
            assignments(expr, &mut assigned);
        }
        match value.at {
            At::Reg(_) if !assigned.is_empty() => Some(self.keep(value, before, true, expr.span)),
            _ => Some(value),
        }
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
        let ty = match expr.change.get() {
            Change::Same => return self.own_value(expr, into),
            Change::Maybe(ty) | Change::Sure(ty) => ty,
        };
        let before = self.taken;
        let is_object = is_object(ty.sure());
        let from = self.own_value(expr, if is_object { into } else { None })?;
        if is_object && from.ty != Type::Nil {
            // The same object either way.
            return Some(Value { ty, ..from });
        }
        let a = match from.ty {
            Type::Nil => None,
            _ => Some(self.reg(from, expr.span)),
        };
        self.taken = before;
        let (d, value) = self.target(ty, into);
        let instr = match (a, ty) {
            (None, _) => Instr::Drop(d),
            (Some(a), Type::Maybe(_)) => Instr::Boxed(d, a),
            (Some(a), _) => Instr::Unboxed(d, a),
        };
        self.emit(instr, expr.span);
        Some(value)
    }

    /// The value as the expression gives it, before any change (D35).
    fn own_value(&mut self, expr: &Expr, into: Option<Reg>) -> Eval {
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
                    Type::List(_) | Type::Map(_) | Type::Struct(_) | Type::Maybe(_) => {
                        let ty = self.type_number(value.ty);
                        Instr::PrintList(self.reg(value, span), ty)
                    }
                };
                self.emit(instr, span);
                self.taken = before;
                self.drop_lists(&[value], before, NIL, span);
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
                if self.push(name, value) {
                    return Some(NIL);
                }
                let before = self.taken;
                let variable = self.lookup(name);
                let into = match variable.at {
                    At::Reg(reg) => Some(reg),
                    _ => None,
                };
                let value = self.expr(value, into)?;
                self.copy(value, variable, span);
                self.taken = before;
                self.drop_lists(&[value], before, variable, span);
                Some(NIL)
            }
            ExprKind::AssignItem { name, path, value } => self.assign_item(name, path, value, span),
            ExprKind::Field { value, field } => {
                let before = self.taken;
                let outer = self.expr(value, None)?;
                let a = self.reg(outer, span);
                let (k, ty) = field_of(outer.ty, field);
                self.taken = before;
                let (d, value) = self.target(ty, into);
                let instr = match is_object(ty) {
                    true => Instr::GetFieldObject(d, a, k),
                    false => Instr::GetFieldNumber(d, a, k),
                };
                self.emit(instr, field.span);
                self.drop_lists(&[outer], before, value, span);
                Some(value)
            }
            ExprKind::New { ty, fields } => self.new_struct(ty, fields, span, into),
            ExprKind::SortBy { list, field } => {
                let before = self.taken;
                let list = self.expr(list, None)?;
                let a = self.reg(list, span);
                let Type::List(item) = list.ty else { unreachable!("the checker made sure") };
                let (k, by) = field_of(*item, field);
                self.taken = before;
                let (d, value) = self.target(list.ty, into);
                self.emit(Instr::SortBy(d, a, k, by == Type::Float), field.span);
                self.drop_lists(&[list], before, value, span);
                Some(value)
            }
            ExprKind::List { items, item } => {
                let before = self.taken;
                for item in items {
                    let before = self.taken;
                    let value = self.expr(item, None)?;
                    self.keep(value, before, true, item.span);
                }
                self.taken = before;
                let item = *item.get().expect("the checker knows its type");
                let (d, value) = self.target(Type::list(item), into);
                let count = items.len() as u32;
                let instr = match is_object(item) {
                    true => Instr::NewObjects {
                        d,
                        first: before.objects,
                        count,
                    },
                    false => Instr::NewNumbers {
                        d,
                        first: before.numbers,
                        count,
                    },
                };
                self.emit(instr, span);
                Some(value)
            }
            ExprKind::Map { pairs, types } => {
                let Some(&(key_ty, value_ty)) = types.get() else {
                    // One of its pairs jumps away, so there is never a map.
                    for (key, value) in pairs {
                        self.expr(key, None)?;
                        self.expr(value, None)?;
                    }
                    unreachable!("the checker knows the types of a map that gets built");
                };
                // Never `into`: a pair could still read what is there.
                let map = self.fresh(Type::map(key_ty, value_ty));
                let d = self.reg(map, span);
                let texts = is_object(key_ty);
                let objects = is_object(value_ty);
                self.emit(Instr::NewMap { d, texts, objects }, span);
                for (key, value) in pairs {
                    let before = self.taken;
                    let key_value = self.hold(key, &[value])?;
                    let key_reg = self.reg(key_value, key.span);
                    let value = self.expr(value, None)?;
                    self.put(d, key_ty, key_reg, value, span);
                    self.taken = before;
                    self.drop_lists(&[value], before, NIL, span);
                }
                Some(map)
            }
            ExprKind::Index { list, index } => {
                let before = self.taken;
                let (list, i) = self.sides(list, index)?;
                let (a, b) = (self.reg(list, span), self.reg(i, span));
                let place = match list.ty {
                    Type::Map((key, _)) => self.find(a, *key, b, index.span),
                    _ => b,
                };
                self.taken = before;
                let (item, value) = match list.ty {
                    Type::List(item) | Type::Map((_, item)) => (*item, self.target(*item, into)),
                    _ => unreachable!("the checker made sure"),
                };
                let (d, value) = value;
                let instr = match (list.ty, is_object(item)) {
                    (Type::Map(_), true) => Instr::ValueObject(d, a, place),
                    (Type::Map(_), false) => Instr::ValueNumber(d, a, place),
                    (_, true) => Instr::GetObject(d, a, b),
                    (_, false) => Instr::GetNumber(d, a, b),
                };
                self.emit(instr, index.span);
                self.drop_lists(&[list], before, value, span);
                Some(value)
            }
            ExprKind::Slice { list, start, end } => {
                let before = self.taken;
                let list = self.hold(list, &[start, end])?;
                let a = self.reg(list, span);
                let ends = self.taken.numbers;
                for end in [start, end] {
                    let before = self.taken;
                    let value = self.expr(end, None)?;
                    self.keep(value, before, true, end.span);
                }
                self.taken = before;
                let (d, value) = self.target(list.ty, into);
                self.emit(Instr::Slice(d, a, ends), start.span.to(end.span));
                self.drop_lists(&[list], before, value, span);
                Some(value)
            }
            ExprKind::Quantifier { .. } | ExprKind::Sum { .. } | ExprKind::Holds { .. } => {
                unreachable!("only in contracts, which leave no code")
            },
            ExprKind::Block(items) => {
                let before = self.taken;
                self.scopes.push(Vec::new());
                let value = self.items(items, into);
                let scope = self.scopes.pop().expect("pushed above");
                let Some(value) = value else {
                    self.taken = before;
                    return None;
                };
                let settled = self.settle(value, before, into, span);
                // `settle` has already let go of the variable it moved.
                let own: Vec<Value> = scope
                    .iter()
                    .map(|(_, variable)| *variable)
                    .filter(|variable| variable.at != value.at)
                    .collect();
                self.drop_lists(&own, before, settled, span);
                Some(settled)
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => self.choose(condition, then_branch, else_branch.as_deref(), span, into),
            ExprKind::While {
                condition, body, ..
            } => self.repeat(condition, body),
            ExprKind::For { header, body, .. } => self.for_each(header, body),
            ExprKind::Break | ExprKind::Continue => {
                let jump = self.emit(Instr::Jump(0), span);
                let current = self.loops.last_mut().expect("the parser checks it");
                match expr.kind {
                    ExprKind::Break => current.breaks.push(jump),
                    _ => current.continues.push(jump),
                }
                None
            }
            ExprKind::Function(_) | ExprKind::Struct(_) | ExprKind::Predicate(_) => Some(NIL),
            ExprKind::Return(value) => {
                let value = match value {
                    Some(value) => self.expr(value, None)?,
                    None => NIL,
                };
                self.leave(value, span);
                None
            }
            ExprKind::Call { name, args } if name == "len" => {
                let before = self.taken;
                let list = self.expr(&args[0], None)?;
                let a = self.reg(list, span);
                self.taken = before;
                let (d, value) = self.target(Type::Int, into);
                self.emit(Instr::Len(d, a), span);
                self.drop_lists(&[list], before, value, span);
                Some(value)
            }
            ExprKind::Call { name, args } if name == "keys" => {
                let before = self.taken;
                let map = self.expr(&args[0], None)?;
                let a = self.reg(map, span);
                let Type::Map((key, _)) = map.ty else {
                    unreachable!("the checker made sure")
                };
                self.taken = before;
                let (d, value) = self.target(Type::list(*key), into);
                self.emit(Instr::Keys(d, a), span);
                self.drop_lists(&[map], before, value, span);
                Some(value)
            }
            ExprKind::Call { name, .. } if name == "input" => {
                let (d, value) = self.target(Type::list(Type::String), into);
                self.emit(Instr::Input(d), span);
                Some(value)
            }
            ExprKind::Call { name, args } if builtin::is_built_in(name) => {
                self.about_text(name, args, into)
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
                        objects: window.objects,
                    },
                    span,
                );
                Some(self.fresh(return_type))
            }
        }
    }

    /// `Name(field: value, ...)`. The values are read in the order they are
    /// written, and the struct is made once all of them are there.
    fn new_struct(
        &mut self,
        ty: &'static Struct,
        fields: &[(FieldName, Expr)],
        span: Span,
        into: Option<Reg>,
    ) -> Eval {
        // `into` can't be read by a field: a struct doesn't fit in itself.
        let (d, new) = self.target(Type::Struct(ty), into);
        let before = self.taken;
        let mut values = Vec::new();
        for (i, (field, value)) in fields.iter().enumerate() {
            let later: Vec<&Expr> = fields[i + 1..].iter().map(|(_, value)| value).collect();
            let value = self.hold(value, &later)?;
            values.push((field, Value { at: At::Reg(self.reg(value, span)), ..value }));
        }
        let shape = self.type_number(new.ty);
        self.emit(Instr::NewStruct { d, ty: shape }, span);
        for (field, value) in &values {
            let (k, _) = field_of(new.ty, field);
            self.set_field(d, k, *value, span);
        }
        self.taken = before;
        let values: Vec<Value> = values.into_iter().map(|(_, value)| value).collect();
        self.drop_lists(&values, before, NIL, span);
        Some(new)
    }

    fn set_field(&mut self, of: Reg, k: u32, value: Value, span: Span) {
        let b = self.reg(value, span);
        let instr = match is_object(value.ty) {
            true => Instr::SetFieldObject(of, k, b),
            false => Instr::SetFieldNumber(of, k, b),
        };
        self.emit(instr, span);
    }

    /// A call to one of the functions about text, `sort` or `remove`.
    fn about_text(&mut self, name: &str, args: &[Expr], into: Option<Reg>) -> Eval {
        let before = self.taken;
        let span = args[args.len() - 1].span;
        let (first, second) = match args {
            [first, second] => self.sides(first, second)?,
            _ => (self.expr(&args[0], None)?, NIL),
        };
        if (name, first.ty) == ("str", Type::String) {
            return Some(self.settle(first, before, into, span));
        }
        let a = self.reg(first, span);
        let second = match second.at {
            At::Const(_) => Value { at: At::Reg(self.reg(second, span)), ..second },
            _ => second,
        };
        self.taken = before;
        let result = match name {
            "sort" | "remove" => first.ty,
            "str" | "join" => Type::String,
            "split" => Type::list(Type::String),
            "float" => Type::Float,
            "int" => Type::Int,
            _ => Type::Bool,
        };
        let (d, value) = self.target(result, into);
        let instr = match (name, first.ty, second.at) {
            ("str", Type::Int, _) => Instr::TextOfInt(d, a),
            ("str", Type::Float, _) => Instr::TextOfFloat(d, a),
            ("str", Type::Bool, _) => Instr::TextOfBool(d, a),
            ("str", ty, _) => Instr::TextOfList(d, a, self.type_number(ty)),
            ("int", Type::Float, _) => Instr::IntOfFloat(d, a),
            ("int", ..) => Instr::IntOfText(d, a),
            ("float", Type::Int, _) => Instr::ToFloat(d, a),
            ("float", ..) => Instr::FloatOfText(d, a),
            ("is_int", ..) => Instr::IsInt(d, a),
            ("is_float", ..) => Instr::IsFloat(d, a),
            ("split", _, At::Reg(b)) => Instr::Split(d, a, b),
            ("join", _, At::Reg(b)) => Instr::JoinAll(d, a, b),
            ("sort", ty, _) => Instr::Sort(d, a, ty == Type::list(Type::Float)),
            ("remove", Type::List(_), At::Reg(b)) => Instr::RemoveItem(d, a, b),
            ("remove", Type::Map((Type::String, _)), At::Reg(b)) => Instr::RemoveText(d, a, b),
            ("remove", _, At::Reg(b)) => Instr::RemoveNumber(d, a, b, second.ty == Type::Bool),
            _ => unreachable!("the checker made sure"),
        };
        self.emit(instr, span);
        self.drop_lists(&[first], before, value, span);
        Some(value)
    }

    /// Where a type is in the program, for the instructions that need one.
    fn type_number(&mut self, ty: Type) -> u32 {
        let types = &mut self.shared.types;
        let i = types.iter().position(|other| *other == ty).unwrap_or_else(|| {
            types.push(ty);
            types.len() - 1
        });
        i as u32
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
            ty if is_object(ty) => Instr::ReturnObject(self.reg(value, span)),
            _ => Instr::Return(self.reg(value, span)),
        };
        self.emit(instr, span);
    }

    /// Both sides of an operation. The left one is read before the right one
    /// runs, so if that assigns a variable, the left side needs a copy.
    fn sides(&mut self, left: &Expr, right: &Expr) -> Option<(Value, Value)> {
        let a = self.hold(left, &[right])?;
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
        if let Some(value) = asks_nil(left, op, right) {
            let value = self.expr(value, None)?;
            let a = self.reg(value, span);
            self.taken = before;
            let (d, answer) = self.target(Type::Bool, into);
            self.emit(Instr::IsNil(d, a), span);
            if matches!(op, BinaryOp::NotEqual) {
                self.emit(Instr::Not(d, d), span);
            }
            self.drop_lists(&[value], before, answer, span);
            return Some(answer);
        }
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

        if let (In, Type::Map((key, _))) = (op, right.ty) {
            let (a, b) = (self.reg(left, span), self.reg(right, span));
            self.taken = before;
            let (d, value) = self.target(Type::Bool, into);
            let instr = match key {
                Type::String => Instr::HasText(d, a, b),
                _ => Instr::HasNumber(d, a, b),
            };
            self.emit(instr, span);
            self.drop_lists(&[right], before, value, span);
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
                Mod | In => unreachable!("not with Floats"),
            };
            self.emit(instr, span);
            if matches!(op, NotEqual) {
                self.emit(Instr::Not(d, d), span);
            }
            return value;
        }

        if left.ty.is_collection() || matches!(left.ty, Type::Maybe(_)) {
            let (a, b) = (self.reg(left, span), self.reg(right, span));
            self.taken = before;
            let value = if matches!(op, Add) {
                let (d, value) = self.target(left.ty, into);
                self.emit(Instr::Concat(d, a, b), span);
                value
            } else {
                let (d, value) = self.target(Type::Bool, into);
                let ty = u16::try_from(self.type_number(left.ty)).expect("few types");
                self.emit(Instr::EqualList(d, a, b, ty), span);
                if matches!(op, NotEqual) {
                    self.emit(Instr::Not(d, d), span);
                }
                value
            };
            self.drop_lists(&[left, right], before, value, span);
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
            let instr = match op {
                Less => Instr::LessText(d, a, b),
                LessEqual => Instr::LessEqualText(d, a, b),
                Greater => Instr::LessText(d, b, a),
                GreaterEqual => Instr::LessEqualText(d, b, a),
                _ => Instr::EqualText(d, a, b),
            };
            self.emit(instr, span);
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
        let arithmetic = matches!(op, Add | Sub | Mul | FloorDiv | Mod);
        // One side in the instruction itself, when it is a small constant.
        // Subtracting `k` is adding `-k`, with the same overflows.
        let with_const = match (op, small(left), small(right)) {
            (Add, _, Some(k)) => Some((left, k)),
            (Add, Some(k), _) => Some((right, k)),
            (Sub, _, Some(k)) => k.checked_neg().map(|k| (left, k)),
            (Mul, _, Some(k)) => Some((left, k)),
            (Mul, Some(k), _) => Some((right, k)),
            (FloorDiv | Mod, _, Some(k)) if k > 0 => Some((left, k)),
            _ => None,
        };
        if let Some((other, k)) = with_const {
            let a = self.reg(other, span);
            self.taken = before;
            let (d, value) = self.target(Type::Int, into);
            let instr = match op {
                Mul => Instr::MulConst(d, a, k),
                FloorDiv => Instr::FloorDivConst(d, a, k),
                Mod => Instr::ModConst(d, a, k),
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
            Mod => Instr::Mod(d, a, b),
            Equal => Instr::Equal(d, a, b),
            NotEqual => Instr::NotEqual(d, a, b),
            Less => Instr::Less(d, a, b),
            LessEqual => Instr::LessEqual(d, a, b),
            Greater => Instr::Less(d, b, a),
            GreaterEqual => Instr::LessEqual(d, b, a),
            In => unreachable!("handled above"),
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
            } if asks_nil(left, *op, right).is_none() => {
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
        let before = self.taken;
        let to = match (value.ty, into) {
            (Type::Nil, _) => return NIL,
            (ty, Some(reg)) => Value { ty, at: At::Reg(reg) },
            // Always the first free register, so both branches agree.
            (ty, None) => self.fresh(ty),
        };
        debug_assert!(place.is_none_or(|place| place.at == to.at));
        self.copy(value, to, span);
        self.drop_lists(&[value], before, to, span);
        to
    }

    /// `xs = xs + [a, b]`, the way to add items to a list, without making
    /// the list on the right. Says whether it was that.
    fn push(&mut self, name: &str, value: &Expr) -> bool {
        let ExprKind::Binary {
            left,
            op: BinaryOp::Add,
            right,
        } = &value.kind
        else {
            return false;
        };
        let (ExprKind::Variable(left), ExprKind::List { items, .. }) = (&left.kind, &right.kind)
        else {
            return false;
        };
        let mut assigned = Vec::new();
        assignments(right, &mut assigned);
        let At::Reg(d) = self.lookup(name).at else { return false };
        if left != name || !assigned.is_empty() || !items.iter().all(finishes) {
            return false;
        }
        let before = self.taken;
        // Every item first: they see the list as it was.
        let values: Vec<Value> = items.iter().filter_map(|item| self.expr(item, None)).collect();
        self.add_items(d, &values, value.span);
        self.taken = before;
        self.drop_lists(&values, before, NIL, value.span);
        true
    }

    fn add_items(&mut self, list: Reg, values: &[Value], span: Span) {
        for value in values {
            let a = self.reg(*value, span);
            let instr = match is_object(value.ty) {
                true => Instr::PushObject(list, a),
                false => Instr::PushNumber(list, a),
            };
            self.emit(instr, span);
        }
    }

    /// The same for a list inside something else: `lists[i] = lists[i] + [a]`.
    fn push_inside(&mut self, name: &str, path: &[Step], value: &Expr) -> bool {
        let ExprKind::Binary {
            left,
            op: BinaryOp::Add,
            right,
        } = &value.kind
        else {
            return false;
        };
        let ExprKind::List { items, .. } = &right.kind else { return false };
        // The left side must be the same place, with indexes that are names
        // or numbers, so they are worth the same both times.
        let mut place = left.as_ref();
        for step in path.iter().rev() {
            let (outer, same) = match (step, &place.kind) {
                (Step::Index(index), ExprKind::Index { list, index: other }) => {
                    let same = match (&index.kind, &other.kind) {
                        (ExprKind::Variable(a), ExprKind::Variable(b)) => a == b,
                        (ExprKind::Int(a), ExprKind::Int(b)) => a == b,
                        (ExprKind::Str(a), ExprKind::Str(b)) => a == b,
                        _ => false,
                    };
                    (list, same)
                }
                (Step::Field(field), ExprKind::Field { value, field: other }) => {
                    (value, field.name == other.name)
                }
                _ => return false,
            };
            if !same {
                return false;
            }
            place = outer;
        }
        let mut assigned = Vec::new();
        assignments(right, &mut assigned);
        if !matches!(&place.kind, ExprKind::Variable(other) if other == name)
            || !assigned.is_empty()
            || !items.iter().all(finishes)
        {
            return false;
        }

        let before = self.taken;
        // Read it only to stop here if an index is out of range, before
        // running the items.
        if path.iter().any(|step| matches!(step, Step::Index(_)))
            && let Some(list) = self.expr(left, None)
        {
            self.taken = before;
            self.drop_lists(&[list], before, NIL, left.span);
        }
        let values: Vec<Value> = items.iter().filter_map(|item| self.expr(item, None)).collect();
        let Some(places) = self.places(name, path, &[]) else {
            unreachable!("its indexes are names and numbers")
        };
        let (list, taken) = self.take_out(self.lookup(name), &places);
        let list = self.reg(list, value.span);
        self.add_items(list, &values, value.span);
        self.taken = before;
        self.put_back(taken, before, value.span);
        self.drop_lists(&values, before, NIL, value.span);
        true
    }

    /// Work out the indexes of a path that starts at this variable. They are
    /// read after `later` has run.
    fn places(&mut self, name: &str, path: &[Step], later: &[&Expr]) -> Option<Vec<(Place, Span)>> {
        let mut ty = self.lookup(name).ty;
        let mut places = Vec::new();
        for (i, step) in path.iter().enumerate() {
            // What can be `nil` isn't here: the checker made sure.
            ty = ty.sure();
            match step {
                Step::Field(field) => {
                    let (k, inside) = field_of(ty, field);
                    ty = inside;
                    places.push((Place::Field(k), field.span));
                }
                Step::Index(index) => {
                    let mut after: Vec<&Expr> = Vec::new();
                    after.extend(path[i + 1..].iter().filter_map(|step| match step {
                        Step::Index(index) => Some(index),
                        Step::Field(_) => None,
                    }));
                    after.extend(later);
                    let position = self.hold(index, &after)?;
                    places.push((Place::Item(self.reg(position, index.span)), index.span));
                    ty = match ty {
                        Type::List(item) | Type::Map((_, item)) => *item,
                        _ => unreachable!("the checker made sure"),
                    };
                }
            }
        }
        Some(places)
    }

    /// Take what is at the end of a path out of what it is in, step by step,
    /// so it has one owner and can change where it is. Gives its register and
    /// what `put_back` needs.
    fn take_out(&mut self, value: Value, places: &[(Place, Span)]) -> (Value, Vec<Moved>) {
        let mut outer = value;
        let mut taken = Vec::new();
        for (place, span) in places {
            outer.ty = outer.ty.sure();
            let from = self.reg(outer, *span);
            let (place, item) = match (outer.ty, *place) {
                (Type::Struct(of), Place::Field(k)) => {
                    let (d, value) = self.target(of.fields()[k as usize].ty, None);
                    self.emit(Instr::TakeField(d, from, k), *span);
                    (Place::Field(k), value)
                }
                (Type::List(item), Place::Item(index)) => {
                    let (d, value) = self.target(*item, None);
                    self.emit(Instr::TakeObject(d, from, index), *span);
                    (Place::Item(index), value)
                }
                (Type::Map((key, item)), Place::Item(index)) => {
                    let place = self.find(from, *key, index, *span);
                    let (d, value) = self.target(*item, None);
                    self.emit(Instr::TakeValue(d, from, place), *span);
                    (Place::Item(place), value)
                }
                _ => unreachable!("the checker made sure"),
            };
            taken.push(Moved { outer, place, item });
            outer = item;
        }
        outer.ty = outer.ty.sure();
        (outer, taken)
    }

    fn put_back(&mut self, taken: Vec<Moved>, before: Taken, span: Span) {
        for Moved { outer, place, item } in taken.into_iter().rev() {
            let (outer_reg, reg) = (self.reg(outer, span), self.reg(item, span));
            let instr = match (outer.ty, place) {
                (_, Place::Field(k)) => Instr::SetFieldObject(outer_reg, k, reg),
                (Type::Map(_), Place::Item(place)) => Instr::PutObject(outer_reg, place, reg),
                (_, Place::Item(index)) => Instr::SetObject(outer_reg, index, reg),
            };
            self.emit(instr, span);
            self.drop_lists(&[item], before, NIL, span);
        }
    }

    /// The place of a key in a map, in a fresh register.
    fn find(&mut self, map: Reg, key_ty: Type, key: Reg, span: Span) -> Reg {
        let (place, _) = self.target(Type::Int, None);
        let instr = match key_ty {
            Type::String => Instr::FindText(place, map, key),
            ty => Instr::FindNumber(place, map, key, ty == Type::Bool),
        };
        self.emit(instr, span);
        place
    }

    /// `map[key] = value`, adding the key if it is new.
    fn put(&mut self, map: Reg, key_ty: Type, key: Reg, value: Value, span: Span) {
        let new = self.reg(value, span);
        let (place, _) = self.target(Type::Int, None);
        let instr = match key_ty {
            Type::String => Instr::AddText(place, map, key),
            _ => Instr::AddNumber(place, map, key),
        };
        self.emit(instr, span);
        let instr = match is_object(value.ty) {
            true => Instr::PutObject(map, place, new),
            false => Instr::PutNumber(map, place, new),
        };
        self.emit(instr, span);
    }

    /// `name[i].field = value`. To change something inside an item, take the
    /// item out, change it and put it back: in the list it would have two owners.
    fn assign_item(&mut self, name: &str, path: &[Step], value: &Expr, span: Span) -> Eval {
        if self.push_inside(name, path, value) {
            return Some(NIL);
        }
        let before = self.taken;
        let places = self.places(name, path, &[value])?;
        let value = self.expr(value, None)?;
        let new = self.reg(value, span);
        let ((last, last_span), outer) = places.split_last().expect("a path has steps");
        let (inside, taken) = self.take_out(self.lookup(name), outer);
        let reg = self.reg(inside, span);
        match (inside.ty, *last, is_object(value.ty)) {
            (_, Place::Field(k), _) => self.set_field(reg, k, value, *last_span),
            (Type::Map((key, _)), Place::Item(index), _) => self.put(reg, *key, index, value, span),
            (_, Place::Item(index), true) => {
                self.emit(Instr::SetObject(reg, index, new), *last_span);
            }
            (_, Place::Item(index), false) => {
                self.emit(Instr::SetNumber(reg, index, new), *last_span);
            }
        }
        self.taken = before;
        self.put_back(taken, before, span);
        self.drop_lists(&[value], before, NIL, span);
        Some(NIL)
    }

    /// `for`. The list and the ends of a range are read once, before the
    /// first turn. The counter is also the position the program sees, which
    /// can't be assigned.
    fn for_each(&mut self, header: &Header, body: &Expr) -> Eval {
        let before = self.taken;
        let span = header.over.span;
        let (list, start, end) = match &header.end {
            Some(end) => {
                let start = self.hold(&header.over, &[end, body])?;
                (None, start, self.hold(end, &[body])?)
            }
            None => {
                let list = self.hold(&header.over, &[body])?;
                let reg = self.reg(list, span);
                let (d, end) = self.target(Type::Int, None);
                self.emit(Instr::Len(d, reg), span);
                let start = Value {
                    ty: Type::Int,
                    at: At::Const(0),
                };
                (Some((list, reg)), start, end)
            }
        };
        let (counter, position) = self.target(Type::Int, None);
        self.copy(start, position, span);
        let small = match end.at {
            At::Const(n) => i32::try_from(n).ok(),
            _ => None,
        };
        let end = match small {
            Some(_) => None,
            None => Some(self.reg(end, span)),
        };

        let mut scope = Vec::new();
        let mut item = NIL;
        if let Some((list, _)) = list
            && let Type::List(ty) = list.ty
        {
            item = self.fresh(*ty);
        }
        for (name, value) in [(header.item_name(), item), (header.index_name(), position)] {
            if let Some(name) = name {
                scope.push((name.to_string(), value));
            }
        }

        let inside = self.taken;
        let first = self.emit(Instr::Jump(0), span);
        let top = self.here();
        if let (Some((_, list)), At::Reg(d)) = (list, item.at) {
            let instr = match is_object(item.ty) {
                true => Instr::GetObject(d, list, counter),
                false => Instr::GetNumber(d, list, counter),
            };
            self.emit(instr, span);
        }
        self.scopes.push(scope);
        self.loops.push(Loop {
            continues: Vec::new(),
            breaks: Vec::new(),
        });
        self.expr(body, None);
        self.taken = inside;
        self.scopes.pop();
        let finished = self.loops.pop().expect("pushed above");
        let here = self.here();
        self.land(finished.continues, here);
        self.emit(Instr::AddConst(counter, counter, 1), span);
        let here = self.here();
        self.land(vec![first], here);
        let instr = match (small, end) {
            (Some(k), _) => Instr::JumpIfLessConst(counter, k, top),
            (None, Some(end)) => Instr::JumpIfLess(counter, end, top),
            (None, None) => unreachable!("one of the two is always there"),
        };
        self.emit(instr, span);
        let here = self.here();
        self.land(finished.breaks, here);
        self.taken = before;
        let list = list.map_or(NIL, |(list, _)| list);
        self.drop_lists(&[list, item], before, NIL, span);
        Some(NIL)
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

/// The number of a field in a struct, and its type.
fn field_of(ty: Type, field: &FieldName) -> (u32, Type) {
    match ty {
        Type::Struct(of) => {
            let (at, ty) = of.field(&field.name).expect("the checker made sure");
            (at as u32, ty)
        }
        _ => unreachable!("the checker made sure"),
    }
}

/// What `x == nil` and `x != nil` ask about.
fn asks_nil<'a>(left: &'a Expr, op: BinaryOp, right: &'a Expr) -> Option<&'a Expr> {
    match (left.is_nil(), right.is_nil()) {
        _ if !matches!(op, BinaryOp::Equal | BinaryOp::NotEqual) => None,
        (false, true) if right.bare().change.get() != Change::Same => Some(left),
        (true, false) if left.bare().change.get() != Change::Same => Some(right),
        _ => None,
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

/// Whether an expression surely gives a value: nothing in it can jump away.
fn finishes(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Nil
        | ExprKind::Variable(_) => true,
        ExprKind::Grouping(inner) | ExprKind::Unary { right: inner, .. } => finishes(inner),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Logical { left, right, .. }
        | ExprKind::Index {
            list: left,
            index: right,
        } => finishes(left) && finishes(right),
        ExprKind::Field { value: inner, .. } | ExprKind::SortBy { list: inner, .. } => {
            finishes(inner)
        }
        ExprKind::New { fields, .. } => fields.iter().all(|(_, value)| finishes(value)),
        ExprKind::Slice { list, start, end } => finishes(list) && finishes(start) && finishes(end),
        ExprKind::Call { args: parts, .. } | ExprKind::List { items: parts, .. } => {
            parts.iter().all(finishes)
        }
        ExprKind::Map { pairs, .. } => {
            pairs.iter().all(|(key, value)| finishes(key) && finishes(value))
        }
        _ => false,
    }
}

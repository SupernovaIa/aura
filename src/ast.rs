//! Abstract syntax tree for Aura.
//!
//! Everything is an expression (D2): there is no separate statement type.
//! Constructs with nothing useful to return (`print`, `let`, assignment,
//! loops) evaluate to `nil`.
//!
//! Every node records the span of source it came from (D18).

use std::cell::{Cell, OnceCell, RefCell};
use std::rc::Rc;

use crate::diagnostic::Span;

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    /// What the checker has found out about its value and `nil`.
    pub change: Cell<Change>,
}

/// How the value of an expression is read in the place where it is (D35). The
/// interpreter doesn't need it: its values already know what they are.
#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub enum Change {
    /// As it is.
    #[default]
    Same,
    /// A `T`, or the word `nil`, that goes where this `T?` is expected.
    Maybe(Type),
    /// A `T?` that isn't `nil` here, read as this `T`.
    Sure(Type),
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Expr { kind, span, change: Cell::default() }
    }

    /// The same without the parentheses around it.
    pub fn bare(&self) -> &Expr {
        match &self.kind {
            ExprKind::Grouping(inner) => inner.bare(),
            _ => self,
        }
    }

    /// Whether it is the word `nil`.
    pub fn is_nil(&self) -> bool {
        matches!(self.bare().kind, ExprKind::Nil)
    }

    /// Where the value of this expression comes from: for a block, its last
    /// item, recursively. Errors about a value point here, not at a whole
    /// multi-line block.
    pub fn value_span(&self) -> Span {
        match &self.kind {
            ExprKind::Block(items) => items.last().map_or(self.span, Expr::value_span),
            _ => self.span,
        }
    }
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(i64),
    Float(f64),
    Str(String),
    Bool(bool),
    Nil,
    Variable(String),
    Unary {
        op: UnaryOp,
        right: Box<Expr>,
    },
    Binary {
        left: Box<Expr>,
        op: BinaryOp,
        right: Box<Expr>,
    },
    /// `and` / `or`, which short-circuit.
    Logical {
        left: Box<Expr>,
        op: LogicalOp,
        right: Box<Expr>,
    },
    Grouping(Box<Expr>),
    /// `print <expr>`
    Print(Box<Expr>),
    /// `assert <clause>`: something that must be true here, and that the
    /// verifier may use from here on (D20).
    Assert(Box<Expr>),
    /// `let name = <expr>` (immutable) or `var name = <expr>` (mutable),
    /// maybe with a type: `var name: Type = <expr>` (D23).
    Declare {
        name: String,
        mutable: bool,
        annotation: Option<Type>,
        value: Box<Expr>,
        /// Its type, which the checker writes down.
        ty: OnceCell<Type>,
    },
    /// `name = <expr>`, for a binding declared with `var`.
    Assign {
        name: String,
        value: Box<Expr>,
    },
    /// `name[i] = <expr>`, `name.field = <expr>` or `name[i].field[j] = <expr>`:
    /// change something inside what a `var` holds.
    AssignItem {
        name: String,
        path: Vec<Step>,
        value: Box<Expr>,
    },
    /// `[a, b, c]`. The checker writes down the type of its items, which an
    /// empty list doesn't show.
    List {
        items: Vec<Expr>,
        item: OnceCell<Type>,
    },
    /// `[key: value, ...]`, or `[:]` when it is empty (D24). The checker
    /// writes down both types.
    Map {
        pairs: Vec<(Expr, Expr)>,
        types: OnceCell<(Type, Type)>,
    },
    /// `list[index]` or `map[key]`
    Index {
        list: Box<Expr>,
        index: Box<Expr>,
    },
    /// `list[start..end]`
    Slice {
        list: Box<Expr>,
        start: Box<Expr>,
        end: Box<Expr>,
    },
    /// `value.field`, of a struct (D31).
    Field {
        value: Box<Expr>,
        field: FieldName,
    },
    /// `Name(field: value, ...)`: every field, in the order they are written.
    New {
        ty: &'static Struct,
        fields: Vec<(FieldName, Expr)>,
    },
    /// `sort(list, field)`, of a list of structs.
    SortBy {
        list: Box<Expr>,
        field: FieldName,
    },
    /// `struct Name { field: Type ... }`, top level only. The parser already
    /// knows them all before it starts, so the item itself does nothing.
    Struct(&'static Struct),
    /// `predicate name(params) { clause }`, top level only. Like a struct, it does
    /// nothing by itself (D32).
    Predicate(&'static Predicate),
    /// `name(args)`, of a predicate, only in contracts.
    Holds {
        predicate: &'static Predicate,
        args: Vec<Expr>,
    },
    /// `{ ... }`: a new scope; evaluates to its last expression (D2).
    Block(Vec<Expr>),
    /// `if cond { ... } else { ... }`. Without `else`, evaluates to `nil`.
    If {
        condition: Box<Expr>,
        then_branch: Box<Expr>,
        else_branch: Option<Box<Expr>>,
    },
    /// `while cond`, its `invariant` clauses and `{ ... }`. Evaluates to
    /// `nil`.
    While {
        condition: Box<Expr>,
        invariants: Vec<Expr>,
        body: Box<Expr>,
    },
    /// `for x in list`, its `invariant` clauses and `{ ... }`.
    For {
        header: Header,
        invariants: Vec<Expr>,
        body: Box<Expr>,
    },
    /// `forall x in list: clause` or `exists ...`, only in contracts.
    Quantifier {
        all: bool,
        header: Header,
        body: Box<Expr>,
    },
    /// `sum(value for x in list if condition)`, only in contracts (D38).
    Sum {
        value: Box<Expr>,
        header: Header,
        condition: Option<Box<Expr>>,
    },
    Break,
    Continue,
    /// `fn name(params) -> Type { body }`, top level only (D16). Functions
    /// are registered before a program runs, so the item itself is `nil`.
    Function(Rc<Function>),
    /// `name(args)`. Functions are not values (D16), so the callee is a name.
    Call {
        name: String,
        args: Vec<Expr>,
    },
    /// `return` or `return <expr>`, only inside a function.
    Return(Option<Box<Expr>>),
}

/// One step from a value to something inside it.
#[derive(Debug, Clone)]
pub enum Step {
    /// `[index]`, of a list or a map.
    Index(Expr),
    /// `.field`
    Field(FieldName),
}

#[derive(Debug, Clone)]
pub struct FieldName {
    pub name: String,
    pub span: Span,
}

/// A type with named fields. There is one for each declaration, kept until the
/// program ends, so two are the same type only if they are the same one.
pub struct Struct {
    pub name: String,
    /// In the order of the declaration. Empty until it has been read.
    pub fields: OnceCell<Vec<Param>>,
}

impl Struct {
    pub fn new(name: String) -> &'static Struct {
        Box::leak(Box::new(Struct { name, fields: OnceCell::new() }))
    }

    pub fn fields(&self) -> &[Param] {
        self.fields.get().map_or(&[], Vec::as_slice)
    }

    /// How to make one: `Name(field: ..., other: ...)`.
    pub fn example(&self) -> String {
        let names = self.fields().iter().map(|field| field.name.as_str());
        let mut fields: Vec<String> = names.map(|name| format!("{}: ...", name)).collect();
        if fields.is_empty() {
            // Its declaration comes later.
            fields.push("field: ...".to_string());
        }
        format!("{}({})", self.name, fields.join(", "))
    }

    /// The position and the type of a field.
    pub fn field(&self, name: &str) -> Option<(usize, Type)> {
        let at = self.fields().iter().position(|field| field.name == name)?;
        Some((at, self.fields()[at].ty))
    }
}

impl PartialEq for Struct {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
    }
}

impl std::fmt::Debug for Struct {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.name)
    }
}

/// A condition with a name (D32). As with a struct, there is one for each
/// declaration.
pub struct Predicate {
    pub name: String,
    /// Its parameters and its body, a block with one item. Empty until it has been
    /// read.
    pub declared: OnceCell<(Vec<Param>, Expr)>,
}

impl Predicate {
    pub fn new(name: String) -> &'static Predicate {
        Box::leak(Box::new(Predicate { name, declared: OnceCell::new() }))
    }

    pub fn params(&self) -> &[Param] {
        self.declared.get().map_or(&[], |(params, _)| params.as_slice())
    }

    /// What it says.
    pub fn clause(&self) -> &Expr {
        match self.declared.get().map(|(_, body)| &body.kind) {
            Some(ExprKind::Block(items)) => &items[0],
            _ => unreachable!("the parser has read them all"),
        }
    }
}

impl PartialEq for Predicate {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
    }
}

impl std::fmt::Debug for Predicate {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.name)
    }
}

/// The structs and the predicates that a source can use.
#[derive(Clone, Default)]
pub struct Known {
    pub structs: Vec<&'static Struct>,
    pub predicates: Vec<&'static Predicate>,
}

/// What a `for`, a `forall` or an `exists` goes through (D23):
///
/// - `x in list`: each item;
/// - `i, x in list`: each position and its item;
/// - `i in a..b`: each `Int` from `a` up to, but not including, `b`.
#[derive(Debug, Clone)]
pub struct Header {
    pub first: String,
    pub second: Option<String>,
    /// The list, or where the range starts.
    pub over: Box<Expr>,
    /// Where the range ends. `None` for a list.
    pub end: Option<Box<Expr>>,
}

impl Header {
    /// The name that holds the position (or the number of a range).
    pub fn index_name(&self) -> Option<&str> {
        (self.end.is_some() || self.second.is_some()).then_some(self.first.as_str())
    }

    /// The name that holds the item.
    pub fn item_name(&self) -> Option<&str> {
        match (&self.end, &self.second) {
            (Some(_), _) => None,
            (None, Some(second)) => Some(second),
            (None, None) => Some(&self.first),
        }
    }
}

#[derive(Debug)]
pub struct Function {
    pub name: String,
    pub name_span: Span,
    pub params: Vec<Param>,
    /// `Nil` when the signature has no `-> Type`.
    pub return_type: Type,
    /// From `fn` to the end of the signature, without the contract.
    pub signature: Span,
    /// The contract (D19): what must hold on entry and on every way out.
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub body: Expr,
}

/// A parameter of a function or a predicate, or a field of a struct.
#[derive(Debug)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

/// The types a program can write (D16, D23).
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Type {
    Int,
    Float,
    Bool,
    String,
    Nil,
    /// `[Int]`: a list, with the type of its items. See `Type::list`.
    List(&'static Type),
    /// `[String: Int]`: a map, with the types of its keys and its values.
    Map(&'static (Type, Type)),
    Struct(&'static Struct),
    /// `Int?`: a value of that type, or `nil` (D35). See `Type::maybe`.
    Maybe(&'static Type),
}

/// The one copy of `value` that is kept until the program ends.
fn kept<T: PartialEq>(all: &mut Vec<&'static T>, value: T) -> &'static T {
    if let Some(known) = all.iter().find(|known| ***known == value) {
        return known;
    }
    let new: &'static T = Box::leak(Box::new(value));
    all.push(new);
    new
}

impl Type {
    /// The type of a list of `item`.
    pub fn list(item: Type) -> Type {
        Type::List(item.kept())
    }

    /// `ty?`, or the same type if it is already one.
    pub fn maybe(ty: Type) -> Type {
        match ty {
            Type::Maybe(_) => ty,
            _ => Type::Maybe(ty.kept()),
        }
    }

    /// Each type inside another is made once and kept until the program ends, so
    /// a `Type` can be copied around like a number.
    fn kept(self) -> &'static Type {
        thread_local! {
            static TYPES: RefCell<Vec<&'static Type>> = const { RefCell::new(Vec::new()) };
        }
        TYPES.with_borrow_mut(|types| kept(types, self))
    }

    /// Without the `?`, if it has one.
    pub fn sure(self) -> Type {
        match self {
            Type::Maybe(ty) => *ty,
            ty => ty,
        }
    }

    /// The type of a map, made once too.
    pub fn map(key: Type, value: Type) -> Type {
        thread_local! {
            static PAIRS: RefCell<Vec<&'static (Type, Type)>> = const { RefCell::new(Vec::new()) };
        }
        Type::Map(PAIRS.with_borrow_mut(|pairs| kept(pairs, (key, value))))
    }

    /// Whether values of this type can be the keys of a map. Not a Float: a
    /// NaN isn't equal to itself, so it could never be found.
    pub fn is_key(&self) -> bool {
        matches!(self, Type::Int | Type::String | Type::Bool)
    }

    /// Whether there are, or can be, other values inside.
    pub fn is_collection(&self) -> bool {
        matches!(self.sure(), Type::List(_) | Type::Map(_) | Type::Struct(_))
    }

    /// Whether a list of them can be sorted.
    pub fn has_order(&self) -> bool {
        matches!(self, Type::Int | Type::Float | Type::String)
    }

    pub fn from_name(name: &str) -> Option<Type> {
        match name {
            "Int" => Some(Type::Int),
            "Float" => Some(Type::Float),
            "Bool" => Some(Type::Bool),
            "String" => Some(Type::String),
            "Nil" => Some(Type::Nil),
            _ => None,
        }
    }

    pub fn name(&self) -> String {
        let name = match self {
            Type::List(item) => return format!("[{}]", item.name()),
            Type::Map((key, value)) => return format!("[{}: {}]", key.name(), value.name()),
            Type::Maybe(ty) => return format!("{}?", ty.name()),
            Type::Struct(ty) => &ty.name,
            Type::Int => "Int",
            Type::Float => "Float",
            Type::Bool => "Bool",
            Type::String => "String",
            Type::Nil => "Nil",
        };
        name.to_string()
    }
}

#[derive(Debug, Clone, Copy)]
pub enum UnaryOp {
    Negate, // -x
    Not,    // not x
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum LogicalOp {
    And,
    Or,
}

#[derive(Debug, Clone, Copy)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,      // /  (true division)
    FloorDiv, // // (floor division)
    Mod,      // %  (its remainder)
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    In, // `key in map`
}

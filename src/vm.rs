//! The virtual machine (D22): runs bytecode.
//!
//! It only gets programs that have been checked and verified, so it doesn't
//! look at types or contracts. What it still checks is what nobody has
//! proven: overflow, division by zero, ordering a NaN, indexes out of
//! range, missing keys and too many nested calls. Its errors are the same as the tree-walker's.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::io::{self, Read, Write};
use std::rc::Rc;

use crate::ast::Type;
use crate::builtin;
use crate::bytecode::{Instr, Program};
use crate::diagnostic::{Code, Diagnostic};
use crate::contract::quoted;
use crate::interpreter::{MAX_CALL_DEPTH, Value, missing_key, out_of_range, too_many_calls};

/// Why a program stopped before its end.
pub enum Stop {
    Error(Diagnostic),
    /// The output couldn't be written.
    Output(io::Error),
}

impl From<io::Error> for Stop {
    fn from(error: io::Error) -> Self {
        Stop::Output(error)
    }
}

/// What an object register holds. Cloning one shares it.
#[derive(Clone, Default)]
enum Object {
    #[default]
    Empty,
    Text(Rc<str>),
    /// A list of Int, Float or Bool.
    Numbers(Rc<Vec<u64>>),
    /// A list of anything else.
    Objects(Rc<Vec<Object>>),
    Map(Rc<Table>),
}

impl From<&str> for Object {
    fn from(text: &str) -> Self {
        Object::Text(Rc::from(text))
    }
}

/// A map. Pair number `n` is the `n`th key added and its value; `places` says
/// which one each key is.
#[derive(Clone)]
struct Table {
    places: Places,
    /// Two lists, so `keys(m)` has nothing to copy.
    keys: Object,
    values: Object,
}

#[derive(Clone)]
enum Places {
    Numbers(HashMap<u64, usize, Quick>),
    Texts(HashMap<Rc<str>, usize, Quick>),
}

type Quick = BuildHasherDefault<QuickHasher>;

/// Faster than Rust's own, which resists keys chosen to collide: a program
/// that someone feeds with such keys gets slow.
#[derive(Default)]
struct QuickHasher(u64);

impl Hasher for QuickHasher {
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
        self.write_u64(bytes.len() as u64);
    }

    fn write_u8(&mut self, _: u8) {
        // What a `str` adds at its end. `write` already adds its length.
    }

    fn finish(&self) -> u64 {
        // The best bits are the highest, and the table looks at the lowest.
        self.0.rotate_left(26)
    }
}

impl Table {
    fn new(texts: bool, objects: bool) -> Self {
        let list = |objects| match objects {
            true => Object::Objects(Rc::default()),
            false => Object::Numbers(Rc::default()),
        };
        Table {
            places: match texts {
                true => Places::Texts(HashMap::default()),
                false => Places::Numbers(HashMap::default()),
            },
            keys: list(texts),
            values: list(objects),
        }
    }

    fn number(&self, key: u64) -> Option<usize> {
        match &self.places {
            Places::Numbers(places) => places.get(&key).copied(),
            Places::Texts(_) => unreachable!("the compiler knows the keys are strings"),
        }
    }

    fn text(&self, key: &str) -> Option<usize> {
        match &self.places {
            Places::Texts(places) => places.get(key).copied(),
            Places::Numbers(_) => unreachable!("the compiler knows the keys are numbers"),
        }
    }

    fn add_number(&mut self, key: u64) -> usize {
        self.number(key).unwrap_or_else(|| {
            let place = self.add_value();
            self.keys.numbers_mut().push(key);
            if let Places::Numbers(places) = &mut self.places {
                places.insert(key, place);
            }
            place
        })
    }

    fn add_text(&mut self, key: &Rc<str>) -> usize {
        self.text(key).unwrap_or_else(|| {
            let place = self.add_value();
            self.keys.objects_mut().push(Object::Text(Rc::clone(key)));
            if let Places::Texts(places) = &mut self.places {
                places.insert(Rc::clone(key), place);
            }
            place
        })
    }

    /// Room for the value of a new key, which is written right after.
    fn add_value(&mut self) -> usize {
        match &self.values {
            Object::Numbers(_) => self.values.numbers_mut().push(0),
            _ => self.values.objects_mut().push(Object::Empty),
        }
        self.values.len() - 1
    }

    /// The same pairs, in any order.
    fn equals(&self, other: &Table, floats: bool) -> bool {
        self.keys.len() == other.keys.len()
            && (0..self.keys.len()).all(|i| {
                let place = match &self.keys {
                    Object::Numbers(keys) => other.number(keys[i]),
                    keys => other.text(keys.objects()[i].text()),
                };
                place.is_some_and(|j| match &self.values {
                    Object::Numbers(values) => {
                        same(values[i], other.values.numbers()[j], floats)
                    }
                    values => values.objects()[i].equals(&other.values.objects()[j], floats),
                })
            })
    }
}

fn same(a: u64, b: u64, floats: bool) -> bool {
    match floats {
        true => f64::from_bits(a) == f64::from_bits(b),
        false => a == b,
    }
}

impl Object {
    fn text(&self) -> &Rc<str> {
        match self {
            Object::Text(text) => text,
            _ => unreachable!("the compiler knows this is a string"),
        }
    }

    fn numbers(&self) -> &Vec<u64> {
        match self {
            Object::Numbers(items) => items,
            _ => unreachable!("the compiler knows this is a list of numbers"),
        }
    }

    fn objects(&self) -> &Vec<Object> {
        match self {
            Object::Objects(items) => items,
            _ => unreachable!("the compiler knows this is a list of objects"),
        }
    }

    /// The items, to change them: a copy of its own if they are shared.
    fn numbers_mut(&mut self) -> &mut Vec<u64> {
        match self {
            Object::Numbers(items) => Rc::make_mut(items),
            _ => unreachable!("the compiler knows this is a list of numbers"),
        }
    }

    fn objects_mut(&mut self) -> &mut Vec<Object> {
        match self {
            Object::Objects(items) => Rc::make_mut(items),
            _ => unreachable!("the compiler knows this is a list of objects"),
        }
    }

    fn map(&self) -> &Table {
        match self {
            Object::Map(table) => table,
            _ => unreachable!("the compiler knows this is a map"),
        }
    }

    fn map_mut(&mut self) -> &mut Table {
        match self {
            Object::Map(table) => Rc::make_mut(table),
            _ => unreachable!("the compiler knows this is a map"),
        }
    }

    fn len(&self) -> usize {
        match self {
            Object::Numbers(items) => items.len(),
            Object::Map(table) => table.keys.len(),
            _ => self.objects().len(),
        }
    }

    fn equals(&self, other: &Object, floats: bool) -> bool {
        match self {
            Object::Numbers(items) if floats => {
                let other = other.numbers();
                items.len() == other.len()
                    && items.iter().zip(other).all(|(a, b)| same(*a, *b, true))
            }
            Object::Numbers(items) => **items == *other.numbers(),
            Object::Objects(items) => {
                let other = other.objects();
                items.len() == other.len()
                    && items.iter().zip(other).all(|(a, b)| a.equals(b, floats))
            }
            Object::Map(table) => table.equals(other.map(), floats),
            _ => self.text() == other.text(),
        }
    }

    /// The same value as the tree-walker has it, to print it.
    fn value(&self, ty: Type) -> Value {
        let item = match ty {
            Type::List(item) => item,
            Type::Map((key, value)) => {
                let table = self.map();
                let list = |object: &Object, ty| match object.value(Type::list(ty)) {
                    Value::List(_, items) => items.to_vec(),
                    _ => Vec::new(),
                };
                let pairs = list(&table.keys, *key).into_iter().zip(list(&table.values, *value));
                return Value::Map(*key, *value, Rc::new(pairs.collect()));
            }
            _ => return Value::Str(self.text().to_string()),
        };
        let items = match self {
            Object::Numbers(items) => items
                .iter()
                .map(|&n| match item {
                    Type::Float => Value::Float(f64::from_bits(n)),
                    Type::Bool => Value::Bool(n != 0),
                    _ => Value::Int(n as i64),
                })
                .collect(),
            _ => self.objects().iter().map(|object| object.value(*item)).collect(),
        };
        Value::List(*item, Rc::new(items))
    }
}

/// A call waiting for the one it made.
struct Caller {
    routine: usize,
    pc: usize,
    numbers: usize,
    objects: usize,
}

/// Run a program, writing what it prints to `out`.
pub fn run(program: &Program, input: &mut dyn Read, out: &mut dyn Write) -> Result<(), Stop> {
    let result = execute(program, input, out);
    // What was printed before an error comes out before it.
    out.flush()?;
    result
}

fn execute(program: &Program, input: &mut dyn Read, out: &mut dyn Write) -> Result<(), Stop> {
    // The lines of the input, once the program has asked for them.
    let mut lines: Option<Object> = None;
    // The registers of every call in progress, one after another.
    let mut all_numbers: Vec<u64> = vec![0; 1024];
    let mut all_objects: Vec<Object> = Vec::new();
    let mut callers: Vec<Caller> = Vec::new();

    let mut routine = program.routines.len() - 1;
    let mut pc = 0;
    // Where the registers of the current call start.
    let (mut numbers, mut objects) = (0, 0);

    // One turn of this loop per call and per return.
    loop {
        let current = &program.routines[routine];
        let code = current.code.as_slice();
        let end = numbers + current.numbers as usize;
        if all_numbers.len() < end {
            all_numbers.resize(end * 2, 0);
        }
        let end_objects = objects + current.objects as usize;
        if all_objects.len() < end_objects {
            all_objects.resize(end_objects * 2, Object::Empty);
        }
        let n = &mut all_numbers[numbers..end];
        let t = &mut all_objects[objects..end_objects];

        macro_rules! fail {
            ($code:expr, $message:expr) => {
                return Err(Stop::Error(Diagnostic::new(
                    $code,
                    current.spans[pc - 1],
                    $message,
                )))
            };
        }
        macro_rules! int {
            ($reg:expr) => {
                n[$reg as usize] as i64
            };
        }
        macro_rules! float {
            ($reg:expr) => {
                f64::from_bits(n[$reg as usize])
            };
        }
        /// The position an index asks for, if the list has it.
        macro_rules! position {
            ($list:expr, $index:expr) => {{
                let (i, len) = (int!($index), t[$list as usize].len());
                if (i as u64) < len as u64 {
                    i as usize
                } else {
                    let span = current.spans[pc - 1];
                    return Err(Stop::Error(out_of_range(i, len, span)));
                }
            }};
        }
        macro_rules! set_int {
            ($reg:expr, $result:expr) => {
                match $result {
                    Some(value) => n[$reg as usize] = value as u64,
                    None => fail!(Code::E301, "Integer overflow"),
                }
            };
        }
        macro_rules! jump_if {
            ($condition:expr, $to:expr) => {
                if $condition {
                    pc = $to as usize;
                }
            };
        }
        macro_rules! order {
            ($d:expr, $a:expr, $b:expr, $op:tt) => {{
                let (a, b) = (float!($a), float!($b));
                if a.is_nan() || b.is_nan() {
                    fail!(Code::E305, "Cannot compare NaN");
                }
                n[$d as usize] = u64::from(a $op b);
            }};
        }

        let back = loop {
            let instr = code[pc];
            pc += 1;
            match instr {
                Instr::Int(d, k) => n[d as usize] = k as u64,
                Instr::Float(d, k) => n[d as usize] = k.to_bits(),
                Instr::Text(d, k) => {
                    t[d as usize] = Object::Text(Rc::clone(&program.constants[k as usize]));
                }
                Instr::Move(d, a) => n[d as usize] = n[a as usize],
                Instr::MoveObject(d, a) => t[d as usize] = t[a as usize].clone(),
                Instr::ToFloat(d, a) => n[d as usize] = (int!(a) as f64).to_bits(),

                Instr::Add(d, a, b) => set_int!(d, int!(a).checked_add(int!(b))),
                Instr::Sub(d, a, b) => set_int!(d, int!(a).checked_sub(int!(b))),
                Instr::Mul(d, a, b) => set_int!(d, int!(a).checked_mul(int!(b))),
                Instr::FloorDiv(d, a, b) => {
                    let (a, b) = (int!(a), int!(b));
                    if b == 0 {
                        fail!(Code::E302, "Division by zero");
                    }
                    // Rust rounds towards zero; `//` rounds down (D9).
                    set_int!(d, a.checked_div(b).map(|q| {
                        let r = a % b;
                        if r != 0 && (r < 0) != (b < 0) { q - 1 } else { q }
                    }))
                }
                Instr::Negate(d, a) => set_int!(d, int!(a).checked_neg()),
                Instr::AddConst(d, a, k) => set_int!(d, int!(a).checked_add(i64::from(k))),
                Instr::MulConst(d, a, k) => set_int!(d, int!(a).checked_mul(i64::from(k))),
                Instr::FloorDivConst(d, a, k) => {
                    n[d as usize] = int!(a).div_euclid(i64::from(k)) as u64;
                }

                Instr::AddFloat(d, a, b) => n[d as usize] = (float!(a) + float!(b)).to_bits(),
                Instr::SubFloat(d, a, b) => n[d as usize] = (float!(a) - float!(b)).to_bits(),
                Instr::MulFloat(d, a, b) => n[d as usize] = (float!(a) * float!(b)).to_bits(),
                Instr::DivFloat(d, a, b) => {
                    if float!(b) == 0.0 {
                        fail!(Code::E302, "Division by zero");
                    }
                    n[d as usize] = (float!(a) / float!(b)).to_bits();
                }
                Instr::FloorDivFloat(d, a, b) => {
                    if float!(b) == 0.0 {
                        fail!(Code::E302, "Division by zero");
                    }
                    n[d as usize] = (float!(a) / float!(b)).floor().to_bits();
                }
                Instr::NegateFloat(d, a) => n[d as usize] = (-float!(a)).to_bits(),

                Instr::Join(d, a, b) => {
                    let joined = [&**t[a as usize].text(), &**t[b as usize].text()].concat();
                    t[d as usize] = Object::Text(Rc::from(joined));
                }

                Instr::NewNumbers { d, first, count } => {
                    let first = first as usize;
                    let items = n[first..first + count as usize].to_vec();
                    t[d as usize] = Object::Numbers(Rc::new(items));
                }
                Instr::NewObjects { d, first, count } => {
                    let first = first as usize;
                    let items = t[first..first + count as usize].iter_mut().map(std::mem::take);
                    t[d as usize] = Object::Objects(Rc::new(items.collect()));
                }
                Instr::Len(d, a) => n[d as usize] = t[a as usize].len() as u64,
                Instr::GetNumber(d, a, b) => {
                    n[d as usize] = t[a as usize].numbers()[position!(a, b)];
                }
                Instr::GetObject(d, a, b) => {
                    let item = t[a as usize].objects()[position!(a, b)].clone();
                    t[d as usize] = item;
                }
                Instr::TakeObject(d, a, b) => {
                    let i = position!(a, b);
                    let item = std::mem::take(&mut t[a as usize].objects_mut()[i]);
                    t[d as usize] = item;
                }
                Instr::SetNumber(d, a, b) => {
                    let i = position!(d, a);
                    t[d as usize].numbers_mut()[i] = n[b as usize];
                }
                Instr::SetObject(d, a, b) => {
                    let i = position!(d, a);
                    let item = t[b as usize].clone();
                    t[d as usize].objects_mut()[i] = item;
                }
                Instr::PushNumber(d, a) => t[d as usize].numbers_mut().push(n[a as usize]),
                Instr::PushObject(d, a) => {
                    let item = t[a as usize].clone();
                    t[d as usize].objects_mut().push(item);
                }
                Instr::Concat(d, a, b) => {
                    // The left list grows where it is, if this is its only
                    // owner: `xs = xs + ys`.
                    let other = t[b as usize].clone();
                    let mut list = match d == a {
                        true => std::mem::take(&mut t[a as usize]),
                        false => t[a as usize].clone(),
                    };
                    match other {
                        Object::Numbers(items) => list.numbers_mut().extend_from_slice(&items),
                        _ => list.objects_mut().extend_from_slice(other.objects()),
                    }
                    t[d as usize] = list;
                }
                Instr::EqualList(d, a, b, floats) => {
                    n[d as usize] = u64::from(t[a as usize].equals(&t[b as usize], floats));
                }
                Instr::NewMap { d, texts, objects } => {
                    t[d as usize] = Object::Map(Rc::new(Table::new(texts, objects)));
                }
                Instr::FindNumber(d, a, b, is_bool) => {
                    let key = n[b as usize];
                    let Some(place) = t[a as usize].map().number(key) else {
                        let key = match is_bool {
                            true => (key != 0).to_string(),
                            false => (key as i64).to_string(),
                        };
                        return Err(Stop::Error(missing_key(&key, current.spans[pc - 1])));
                    };
                    n[d as usize] = place as u64;
                }
                Instr::FindText(d, a, b) => {
                    let key = t[b as usize].text();
                    let Some(place) = t[a as usize].map().text(key) else {
                        return Err(Stop::Error(missing_key(&quoted(key), current.spans[pc - 1])));
                    };
                    n[d as usize] = place as u64;
                }
                Instr::AddNumber(d, a, b) => {
                    let key = n[b as usize];
                    n[d as usize] = t[a as usize].map_mut().add_number(key) as u64;
                }
                Instr::AddText(d, a, b) => {
                    let key = Rc::clone(t[b as usize].text());
                    n[d as usize] = t[a as usize].map_mut().add_text(&key) as u64;
                }
                Instr::HasNumber(d, a, b) => {
                    let found = t[b as usize].map().number(n[a as usize]);
                    n[d as usize] = u64::from(found.is_some());
                }
                Instr::HasText(d, a, b) => {
                    let found = t[b as usize].map().text(t[a as usize].text());
                    n[d as usize] = u64::from(found.is_some());
                }
                Instr::ValueNumber(d, a, b) => {
                    let place = n[b as usize] as usize;
                    n[d as usize] = t[a as usize].map().values.numbers()[place];
                }
                Instr::ValueObject(d, a, b) => {
                    let place = n[b as usize] as usize;
                    let value = t[a as usize].map().values.objects()[place].clone();
                    t[d as usize] = value;
                }
                Instr::TakeValue(d, a, b) => {
                    let place = n[b as usize] as usize;
                    let values = t[a as usize].map_mut().values.objects_mut();
                    let value = std::mem::take(&mut values[place]);
                    t[d as usize] = value;
                }
                Instr::PutNumber(d, a, b) => {
                    let (place, value) = (n[a as usize] as usize, n[b as usize]);
                    t[d as usize].map_mut().values.numbers_mut()[place] = value;
                }
                Instr::PutObject(d, a, b) => {
                    let place = n[a as usize] as usize;
                    let value = t[b as usize].clone();
                    t[d as usize].map_mut().values.objects_mut()[place] = value;
                }
                Instr::Keys(d, a) => {
                    let keys = t[a as usize].map().keys.clone();
                    t[d as usize] = keys;
                }

                Instr::TextOfInt(d, a) => t[d as usize] = Object::Text(Rc::from(int!(a).to_string())),
                Instr::TextOfFloat(d, a) => {
                    t[d as usize] = Object::Text(Rc::from(Value::Float(float!(a)).to_string()));
                }
                Instr::TextOfBool(d, a) => {
                    let text = if n[a as usize] != 0 { "true" } else { "false" };
                    t[d as usize] = Object::Text(Rc::from(text));
                }
                Instr::TextOfList(d, a, ty) => {
                    let text = t[a as usize].value(program.types[ty as usize]).to_string();
                    t[d as usize] = Object::Text(Rc::from(text));
                }
                Instr::IntOfText(d, a) => match builtin::int_in(t[a as usize].text()) {
                    Some(number) => n[d as usize] = number as u64,
                    None => {
                        let (shown, span) = (quoted(t[a as usize].text()), current.spans[pc - 1]);
                        return Err(Stop::Error(builtin::not_a_number(&shown, "Int", span)));
                    }
                },
                Instr::IntOfFloat(d, a) => match builtin::truncated(float!(a)) {
                    Some(number) => n[d as usize] = number as u64,
                    None => {
                        let error = builtin::too_big(float!(a), current.spans[pc - 1]);
                        return Err(Stop::Error(error));
                    }
                },
                Instr::FloatOfText(d, a) => match builtin::float_in(t[a as usize].text()) {
                    Some(number) => n[d as usize] = number.to_bits(),
                    None => {
                        let (shown, span) = (quoted(t[a as usize].text()), current.spans[pc - 1]);
                        return Err(Stop::Error(builtin::not_a_number(&shown, "Float", span)));
                    }
                },
                Instr::IsInt(d, a) => {
                    n[d as usize] = u64::from(builtin::int_in(t[a as usize].text()).is_some());
                }
                Instr::IsFloat(d, a) => {
                    n[d as usize] = u64::from(builtin::float_in(t[a as usize].text()).is_some());
                }
                Instr::Split(d, a, b) => {
                    let parts = builtin::split(t[a as usize].text(), t[b as usize].text());
                    t[d as usize] = Object::Objects(Rc::new(parts));
                }
                Instr::JoinAll(d, a, b) => {
                    let parts: Vec<&str> = t[a as usize].objects().iter().map(|part| &**part.text()).collect();
                    let text = parts.join(t[b as usize].text());
                    t[d as usize] = Object::Text(Rc::from(text));
                }
                Instr::Input(d) => {
                    if lines.is_none() {
                        let mut text = String::new();
                        if let Err(e) = input.read_to_string(&mut text) {
                            let reason = e.to_string();
                            let error = builtin::no_input(&reason, current.spans[pc - 1]);
                            return Err(Stop::Error(error));
                        }
                        lines = Some(Object::Objects(Rc::new(builtin::lines(&text))));
                    }
                    t[d as usize] = lines.clone().unwrap_or_default();
                }

                Instr::Drop(a) => t[a as usize] = Object::Empty,

                Instr::Equal(d, a, b) => {
                    n[d as usize] = u64::from(n[a as usize] == n[b as usize]);
                }
                Instr::NotEqual(d, a, b) => {
                    n[d as usize] = u64::from(n[a as usize] != n[b as usize]);
                }
                Instr::Less(d, a, b) => n[d as usize] = u64::from(int!(a) < int!(b)),
                Instr::LessEqual(d, a, b) => n[d as usize] = u64::from(int!(a) <= int!(b)),
                Instr::EqualFloat(d, a, b) => n[d as usize] = u64::from(float!(a) == float!(b)),
                Instr::LessFloat(d, a, b) => order!(d, a, b, <),
                Instr::LessEqualFloat(d, a, b) => order!(d, a, b, <=),
                Instr::EqualText(d, a, b) => {
                    n[d as usize] = u64::from(t[a as usize].text() == t[b as usize].text());
                }
                Instr::Not(d, a) => n[d as usize] = n[a as usize] ^ 1,

                Instr::Jump(to) => pc = to as usize,
                Instr::JumpIf(a, to) => jump_if!(n[a as usize] != 0, to),
                Instr::JumpIfNot(a, to) => jump_if!(n[a as usize] == 0, to),
                Instr::JumpIfEqual(a, b, to) => jump_if!(n[a as usize] == n[b as usize], to),
                Instr::JumpIfNotEqual(a, b, to) => jump_if!(n[a as usize] != n[b as usize], to),
                Instr::JumpIfLess(a, b, to) => jump_if!(int!(a) < int!(b), to),
                Instr::JumpIfLessEqual(a, b, to) => jump_if!(int!(a) <= int!(b), to),
                Instr::JumpIfEqualConst(a, k, to) => jump_if!(int!(a) == i64::from(k), to),
                Instr::JumpIfNotEqualConst(a, k, to) => jump_if!(int!(a) != i64::from(k), to),
                Instr::JumpIfLessConst(a, k, to) => jump_if!(int!(a) < i64::from(k), to),
                Instr::JumpIfLessEqualConst(a, k, to) => jump_if!(int!(a) <= i64::from(k), to),
                Instr::JumpIfGreaterConst(a, k, to) => jump_if!(int!(a) > i64::from(k), to),
                Instr::JumpIfGreaterEqualConst(a, k, to) => jump_if!(int!(a) >= i64::from(k), to),

                Instr::Call {
                    function,
                    numbers: first,
                    objects: first_object,
                } => {
                    if callers.len() >= MAX_CALL_DEPTH {
                        let name = &program.routines[function as usize].name;
                        let span = current.spans[pc - 1];
                        return Err(Stop::Error(too_many_calls(name, span)));
                    }
                    callers.push(Caller {
                        routine,
                        pc,
                        numbers,
                        objects,
                    });
                    routine = function as usize;
                    pc = 0;
                    numbers += first as usize;
                    objects += first_object as usize;
                    break false;
                }
                Instr::Return(a) => {
                    n[0] = n[a as usize];
                    t.fill(Object::Empty);
                    break true;
                }
                Instr::ReturnObject(a) => {
                    t.swap(0, a as usize);
                    t[1..].fill(Object::Empty);
                    break true;
                }
                Instr::ReturnNil => {
                    t.fill(Object::Empty);
                    break true;
                }

                Instr::PrintInt(a) => writeln!(out, "{}", int!(a))?,
                Instr::PrintFloat(a) => writeln!(out, "{}", Value::Float(float!(a)))?,
                Instr::PrintBool(a) => writeln!(out, "{}", n[a as usize] != 0)?,
                Instr::PrintText(a) => writeln!(out, "{}", t[a as usize].text())?,
                Instr::PrintList(a, ty) => {
                    writeln!(out, "{}", t[a as usize].value(program.types[ty as usize]))?;
                }
                Instr::PrintNil => writeln!(out, "nil")?,
            }
        };
        if back {
            let Some(caller) = callers.pop() else { return Ok(()) };
            routine = caller.routine;
            pc = caller.pc;
            numbers = caller.numbers;
            objects = caller.objects;
        }
    }
}

// An instruction has to stay small: the VM reads one per step.
const _: () = assert!(size_of::<Instr>() == 16);

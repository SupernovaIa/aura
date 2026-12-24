//! What the object registers hold: strings, lists, maps and structs (D22, D23,
//! D24, D31).
//!
//! The VM and the native code share them. A value is shared by every register
//! and collection that holds it, and copied when one of them changes it while
//! others exist.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;

use crate::ast::Type;
use crate::interpreter::Value;

/// What an object register holds. Cloning one shares it. The native code
/// reads it, so its layout is fixed: which one it is, and then the pointer.
#[derive(Clone, Default)]
#[repr(C, u64)]
pub enum Object {
    #[default]
    /// Also `nil`, where it can be.
    Empty,
    /// An Int, Float or Bool among objects: a field of a struct, or a `T?` that isn't
    /// `nil` (D35). The native code knows that these first two have no pointer.
    Number(u64),
    Text(Rc<str>),
    /// A list of Int, Float or Bool.
    Numbers(Rc<Vec<u64>>),
    /// A list of anything else, or the fields of a struct.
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
pub struct Table {
    places: Places,
    /// Two lists, so `keys(m)` has nothing to copy.
    pub keys: Object,
    pub values: Object,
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
    pub fn new(texts: bool, objects: bool) -> Self {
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

    pub fn number(&self, key: u64) -> Option<usize> {
        match &self.places {
            Places::Numbers(places) => places.get(&key).copied(),
            Places::Texts(_) => unreachable!("the compiler knows the keys are strings"),
        }
    }

    pub fn text(&self, key: &str) -> Option<usize> {
        match &self.places {
            Places::Texts(places) => places.get(key).copied(),
            Places::Numbers(_) => unreachable!("the compiler knows the keys are numbers"),
        }
    }

    pub fn add_number(&mut self, key: u64) -> usize {
        self.number(key).unwrap_or_else(|| {
            let place = self.add_value();
            self.keys.numbers_mut().push(key);
            if let Places::Numbers(places) = &mut self.places {
                places.insert(key, place);
            }
            place
        })
    }

    pub fn add_text(&mut self, key: &Rc<str>) -> usize {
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

    /// Take out the pair at this place. The ones after it move one back.
    pub fn remove(&mut self, place: usize) {
        fn shift<K: Eq + std::hash::Hash>(places: &mut HashMap<K, usize, Quick>, gone: usize) {
            places.retain(|_, place| *place != gone);
            places.values_mut().filter(|place| **place > gone).for_each(|place| *place -= 1);
        }
        match &mut self.places {
            Places::Numbers(places) => shift(places, place),
            Places::Texts(places) => shift(places, place),
        }
        for list in [&mut self.keys, &mut self.values] {
            match list {
                Object::Numbers(_) => drop(list.numbers_mut().remove(place)),
                _ => drop(list.objects_mut().remove(place)),
            }
        }
    }

    /// The same pairs, in any order. `ty` is the type of the values.
    fn equals(&self, other: &Table, ty: Type) -> bool {
        self.keys.len() == other.keys.len()
            && (0..self.keys.len()).all(|i| {
                let place = match &self.keys {
                    Object::Numbers(keys) => other.number(keys[i]),
                    keys => other.text(keys.objects()[i].text()),
                };
                place.is_some_and(|j| match &self.values {
                    Object::Numbers(values) => {
                        same(values[i], other.values.numbers()[j], ty == Type::Float)
                    }
                    values => values.objects()[i].equals(&other.values.objects()[j], ty),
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
    /// How a map and a number say what they are, in memory.
    #[cfg_attr(not(native), allow(dead_code))]
    pub const MAP: u32 = 5;
    #[cfg_attr(not(native), allow(dead_code))]
    pub const NUMBER: u32 = 1;

    pub fn text(&self) -> &Rc<str> {
        match self {
            Object::Text(text) => text,
            _ => unreachable!("the compiler knows this is a string"),
        }
    }

    pub fn numbers(&self) -> &Vec<u64> {
        match self {
            Object::Numbers(items) => items,
            _ => unreachable!("the compiler knows this is a list of numbers"),
        }
    }

    pub fn objects(&self) -> &Vec<Object> {
        match self {
            Object::Objects(items) => items,
            _ => unreachable!("the compiler knows this is a list of objects"),
        }
    }

    /// The items, to change them: a copy of its own if they are shared.
    pub fn numbers_mut(&mut self) -> &mut Vec<u64> {
        match self {
            Object::Numbers(items) => Rc::make_mut(items),
            _ => unreachable!("the compiler knows this is a list of numbers"),
        }
    }

    pub fn objects_mut(&mut self) -> &mut Vec<Object> {
        match self {
            Object::Objects(items) => Rc::make_mut(items),
            _ => unreachable!("the compiler knows this is a list of objects"),
        }
    }

    pub fn map(&self) -> &Table {
        match self {
            Object::Map(table) => table,
            _ => unreachable!("the compiler knows this is a map"),
        }
    }

    pub fn map_mut(&mut self) -> &mut Table {
        match self {
            Object::Map(table) => Rc::make_mut(table),
            _ => unreachable!("the compiler knows this is a map"),
        }
    }

    /// The number that it is.
    pub fn number(&self) -> u64 {
        match self {
            Object::Number(number) => *number,
            _ => unreachable!("the compiler knows this is a number"),
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Object::Numbers(items) => items.len(),
            Object::Map(table) => table.keys.len(),
            _ => self.objects().len(),
        }
    }

    /// Whether two values of this type are equal.
    pub fn equals(&self, other: &Object, ty: Type) -> bool {
        if let Type::Maybe(ty) = ty {
            return match (self, other) {
                (Object::Empty, _) | (_, Object::Empty) => {
                    matches!((self, other), (Object::Empty, Object::Empty))
                }
                _ => self.equals(other, *ty),
            };
        }
        match (self, ty) {
            (Object::Numbers(items), Type::List(Type::Float)) => {
                let other = other.numbers();
                items.len() == other.len()
                    && items.iter().zip(other).all(|(a, b)| same(*a, *b, true))
            }
            (Object::Numbers(items), _) => **items == *other.numbers(),
            (Object::Objects(items), Type::List(item)) => {
                let other = other.objects();
                items.len() == other.len()
                    && items.iter().zip(other).all(|(a, b)| a.equals(b, *item))
            }
            (Object::Objects(values), Type::Struct(of)) => {
                let pairs = values.iter().zip(other.objects());
                pairs.zip(of.fields()).all(|((a, b), field)| a.equals(b, field.ty))
            }
            (Object::Number(a), ty) => same(*a, other.number(), ty == Type::Float),
            (Object::Map(table), Type::Map((_, value))) => table.equals(other.map(), *value),
            _ => self.text() == other.text(),
        }
    }

    /// The same value as the tree-walker has it, to print it.
    pub fn value(&self, ty: Type) -> Value {
        let number = |n: u64, ty| match ty {
            Type::Float => Value::Float(f64::from_bits(n)),
            Type::Bool => Value::Bool(n != 0),
            _ => Value::Int(n as i64),
        };
        let item = match ty {
            Type::Maybe(_) if matches!(self, Object::Empty) => return Value::Nil,
            Type::Maybe(ty) => return self.value(*ty),
            Type::List(item) => item,
            Type::Struct(of) => {
                let fields = self.objects().iter().zip(of.fields());
                let values = fields.map(|(value, field)| value.value(field.ty)).collect();
                return Value::Struct(of, Rc::new(values));
            }
            Type::Int | Type::Float | Type::Bool => return number(self.number(), ty),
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
            Object::Numbers(items) => items.iter().map(|&n| number(n, *item)).collect(),
            _ => self.objects().iter().map(|object| object.value(*item)).collect(),
        };
        Value::List(*item, Rc::new(items))
    }
}

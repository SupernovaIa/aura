//! What each instruction does, except jumps, calls and returns (D22, D27).
//!
//! The VM runs every instruction from here. The native code has its own
//! version of the ones that matter for speed, and calls this for the rest and
//! whenever something goes wrong, so there is one place for each operation and
//! for each error.

use std::io::{self, Read, Write};
use std::rc::Rc;

use crate::ast::{Param, Type};
use crate::builtin;
use crate::bytecode::{Instr, Program};
use crate::compiler::is_object;
use crate::contract::quoted;
use crate::diagnostic::{Code, Diagnostic, Span};
use crate::interpreter::{Value, missing_key, out_of_range};
use crate::object::{Object, Table};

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

/// What can go wrong with numbers.
#[derive(Debug, Clone, Copy)]
pub enum Failure {
    Overflow,
    DivisionByZero,
    Nan,
}

impl Failure {
    pub fn at(self, span: Span) -> Stop {
        let (code, message) = match self {
            Failure::Overflow => (Code::E301, "Integer overflow"),
            Failure::DivisionByZero => (Code::E302, "Division by zero"),
            Failure::Nan => (Code::E305, "Cannot compare NaN"),
        };
        Stop::Error(Diagnostic::new(code, span, message))
    }
}

pub struct Runtime<'a> {
    pub program: &'a Program,
    input: &'a mut dyn Read,
    out: &'a mut dyn Write,
    /// The lines of the input, once the program has asked for them.
    lines: Option<Object>,
}

impl<'a> Runtime<'a> {
    pub fn new(program: &'a Program, input: &'a mut dyn Read, out: &'a mut dyn Write) -> Self {
        Runtime {
            program,
            input,
            out,
            lines: None,
        }
    }

    /// Run the instruction at `pc` with the registers of its call: `n` has
    /// the numbers and `t` the objects.
    #[inline(always)]
    pub fn apply(
        &mut self,
        instr: Instr,
        n: &mut [u64],
        t: &mut [Object],
        spans: &[Span],
        pc: usize,
    ) -> Result<(), Stop> {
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
                    let span = spans[pc];
                    return Err(Stop::Error(out_of_range(i, len, span)));
                }
            }};
        }
        /// A list or a map that is about to change: the one in `from`, which only
        /// loses it when it is also where the result goes.
        macro_rules! moved {
            ($to:expr, $from:expr) => {
                match $to == $from {
                    true => std::mem::take(&mut t[$from as usize]),
                    false => t[$from as usize].clone(),
                }
            };
        }
        macro_rules! set_int {
            ($reg:expr, $result:expr) => {
                match $result {
                    Some(value) => n[$reg as usize] = value as u64,
                    None => return Err(Failure::Overflow.at(spans[pc])),
                }
            };
        }
        macro_rules! order {
            ($d:expr, $a:expr, $b:expr, $op:tt) => {{
                let (a, b) = (float!($a), float!($b));
                if a.is_nan() || b.is_nan() {
                    return Err(Failure::Nan.at(spans[pc]));
                }
                n[$d as usize] = u64::from(a $op b);
            }};
        }

        /// Where a map has a key, if it does.
        macro_rules! place_of_number {
            ($map:expr, $key:expr, $is_bool:expr) => {{
                let key = n[$key as usize];
                let Some(place) = t[$map as usize].map().number(key) else {
                    let key = match $is_bool {
                        true => (key != 0).to_string(),
                        false => (key as i64).to_string(),
                    };
                    return Err(Stop::Error(missing_key(&key, spans[pc])));
                };
                place
            }};
        }
        macro_rules! place_of_text {
            ($map:expr, $key:expr) => {{
                let key = t[$key as usize].text();
                let Some(place) = t[$map as usize].map().text(key) else {
                    return Err(Stop::Error(missing_key(&quoted(key), spans[pc])));
                };
                place
            }};
        }

        match instr {
            Instr::Int(d, k) => n[d as usize] = k as u64,
            Instr::Float(d, k) => n[d as usize] = k.to_bits(),
            Instr::Text(d, k) => {
                t[d as usize] = Object::Text(Rc::clone(&self.program.constants[k as usize]));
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
                    return Err(Failure::DivisionByZero.at(spans[pc]));
                }
                // Rust rounds towards zero; `//` rounds down (D9).
                set_int!(d, a.checked_div(b).map(|q| {
                    let r = a % b;
                    if r != 0 && (r < 0) != (b < 0) { q - 1 } else { q }
                }))
            }
            Instr::Mod(d, a, b) => match builtin::remainder(int!(a), int!(b)) {
                Some(rest) => n[d as usize] = rest as u64,
                None => return Err(Failure::DivisionByZero.at(spans[pc])),
            },
            Instr::Negate(d, a) => set_int!(d, int!(a).checked_neg()),
            Instr::AddConst(d, a, k) => set_int!(d, int!(a).checked_add(i64::from(k))),
            Instr::MulConst(d, a, k) => set_int!(d, int!(a).checked_mul(i64::from(k))),
            Instr::FloorDivConst(d, a, k) => {
                n[d as usize] = int!(a).div_euclid(i64::from(k)) as u64;
            }
            Instr::ModConst(d, a, k) => n[d as usize] = int!(a).rem_euclid(i64::from(k)) as u64,

            Instr::AddFloat(d, a, b) => n[d as usize] = (float!(a) + float!(b)).to_bits(),
            Instr::SubFloat(d, a, b) => n[d as usize] = (float!(a) - float!(b)).to_bits(),
            Instr::MulFloat(d, a, b) => n[d as usize] = (float!(a) * float!(b)).to_bits(),
            Instr::DivFloat(d, a, b) => {
                if float!(b) == 0.0 {
                    return Err(Failure::DivisionByZero.at(spans[pc]));
                }
                n[d as usize] = (float!(a) / float!(b)).to_bits();
            }
            Instr::FloorDivFloat(d, a, b) => {
                if float!(b) == 0.0 {
                    return Err(Failure::DivisionByZero.at(spans[pc]));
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
                let mut list = moved!(d, a);
                match other {
                    Object::Numbers(items) => list.numbers_mut().extend_from_slice(&items),
                    _ => list.objects_mut().extend_from_slice(other.objects()),
                }
                t[d as usize] = list;
            }
            Instr::Slice(d, a, b) => {
                let (start, end, len) = (int!(b), int!(b + 1), t[a as usize].len());
                let Some(range) = builtin::slice(start, end, len) else {
                    let error = builtin::bad_slice(start, end, len, spans[pc]);
                    return Err(Stop::Error(error));
                };
                let items = match &t[a as usize] {
                    Object::Numbers(items) => Object::Numbers(Rc::new(items[range].to_vec())),
                    list => Object::Objects(Rc::new(list.objects()[range].to_vec())),
                };
                t[d as usize] = items;
            }
            Instr::Sort(d, a, floats) => {
                let mut list = moved!(d, a);
                match &list {
                    Object::Numbers(_) if floats => {
                        if !builtin::sort_floats(list.numbers_mut(), |n| f64::from_bits(*n)) {
                            return Err(Failure::Nan.at(spans[pc]));
                        }
                    }
                    Object::Numbers(_) => list.numbers_mut().sort_unstable_by_key(|n| *n as i64),
                    _ => list.objects_mut().sort_by(|a, b| a.text().cmp(b.text())),
                }
                t[d as usize] = list;
            }
            Instr::RemoveItem(d, a, b) => {
                let i = position!(a, b);
                let mut list = moved!(d, a);
                match &list {
                    Object::Numbers(_) => drop(list.numbers_mut().remove(i)),
                    _ => drop(list.objects_mut().remove(i)),
                }
                t[d as usize] = list;
            }
            Instr::SortBy(d, a, k, floats) => {
                let (mut list, k) = (moved!(d, a), k as usize);
                let items = list.objects_mut();
                match items.first().map(|item| &item.objects()[k]) {
                    Some(Object::Number(_)) if floats => {
                        let float = |item: &Object| f64::from_bits(item.objects()[k].number());
                        if !builtin::sort_floats(items, float) {
                            return Err(Failure::Nan.at(spans[pc]));
                        }
                    }
                    Some(Object::Number(_)) => {
                        items.sort_by_key(|item| item.objects()[k].number() as i64);
                    }
                    _ => items.sort_by(|a, b| a.objects()[k].text().cmp(b.objects()[k].text())),
                }
                t[d as usize] = list;
            }
            Instr::EqualList(d, a, b, ty) => {
                let ty = self.program.types[ty as usize];
                n[d as usize] = u64::from(t[a as usize].equals(&t[b as usize], ty));
            }
            Instr::NewStruct { d, ty } => {
                let Type::Struct(of) = self.program.types[ty as usize] else {
                    unreachable!("the compiler knows this is a struct")
                };
                // The native code doesn't change whether a field is a number.
                let empty = |field: &Param| match is_object(field.ty) {
                    true => Object::Empty,
                    false => Object::Number(0),
                };
                t[d as usize] = Object::Objects(Rc::new(of.fields().iter().map(empty).collect()));
            }
            Instr::GetFieldNumber(d, a, k) => {
                n[d as usize] = t[a as usize].objects()[k as usize].number();
            }
            Instr::GetFieldObject(d, a, k) => {
                let value = t[a as usize].objects()[k as usize].clone();
                t[d as usize] = value;
            }
            Instr::TakeField(d, a, k) => {
                let value = std::mem::take(&mut t[a as usize].objects_mut()[k as usize]);
                t[d as usize] = value;
            }
            Instr::SetFieldNumber(d, k, b) => {
                t[d as usize].objects_mut()[k as usize] = Object::Number(n[b as usize]);
            }
            Instr::SetFieldObject(d, k, b) => {
                let value = t[b as usize].clone();
                t[d as usize].objects_mut()[k as usize] = value;
            }
            Instr::NewMap { d, texts, objects } => {
                t[d as usize] = Object::Map(Rc::new(Table::new(texts, objects)));
            }
            Instr::FindNumber(d, a, b, is_bool) => {
                n[d as usize] = place_of_number!(a, b, is_bool) as u64;
            }
            Instr::FindText(d, a, b) => {
                n[d as usize] = place_of_text!(a, b) as u64;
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
            Instr::RemoveNumber(d, a, b, is_bool) => {
                let place = place_of_number!(a, b, is_bool);
                let mut map = moved!(d, a);
                map.map_mut().remove(place);
                t[d as usize] = map;
            }
            Instr::RemoveText(d, a, b) => {
                let place = place_of_text!(a, b);
                let mut map = moved!(d, a);
                map.map_mut().remove(place);
                t[d as usize] = map;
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
                let text = t[a as usize].value(self.program.types[ty as usize]).to_string();
                t[d as usize] = Object::Text(Rc::from(text));
            }
            Instr::IntOfText(d, a) => match builtin::int_in(t[a as usize].text()) {
                Some(number) => n[d as usize] = number as u64,
                None => {
                    let (shown, span) = (quoted(t[a as usize].text()), spans[pc]);
                    return Err(Stop::Error(builtin::not_a_number(&shown, "Int", span)));
                }
            },
            Instr::IntOfFloat(d, a) => match builtin::truncated(float!(a)) {
                Some(number) => n[d as usize] = number as u64,
                None => {
                    let error = builtin::too_big(float!(a), spans[pc]);
                    return Err(Stop::Error(error));
                }
            },
            Instr::FloatOfText(d, a) => match builtin::float_in(t[a as usize].text()) {
                Some(number) => n[d as usize] = number.to_bits(),
                None => {
                    let (shown, span) = (quoted(t[a as usize].text()), spans[pc]);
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
                if self.lines.is_none() {
                    let mut text = String::new();
                    if let Err(e) = self.input.read_to_string(&mut text) {
                        let reason = e.to_string();
                        let error = builtin::no_input(&reason, spans[pc]);
                        return Err(Stop::Error(error));
                    }
                    self.lines = Some(Object::Objects(Rc::new(builtin::lines(&text))));
                }
                t[d as usize] = self.lines.clone().unwrap_or_default();
            }

            Instr::Drop(a) => t[a as usize] = Object::Empty,
            Instr::Boxed(d, a) => t[d as usize] = Object::Number(n[a as usize]),
            Instr::Unboxed(d, a) => n[d as usize] = t[a as usize].number(),
            Instr::IsNil(d, a) => {
                n[d as usize] = u64::from(matches!(t[a as usize], Object::Empty));
            }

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
            Instr::LessText(d, a, b) => {
                n[d as usize] = u64::from(t[a as usize].text() < t[b as usize].text());
            }
            Instr::LessEqualText(d, a, b) => {
                n[d as usize] = u64::from(t[a as usize].text() <= t[b as usize].text());
            }
            Instr::Not(d, a) => n[d as usize] = n[a as usize] ^ 1,

            Instr::PrintInt(a) => writeln!(self.out, "{}", int!(a))?,
            Instr::PrintFloat(a) => writeln!(self.out, "{}", Value::Float(float!(a)))?,
            Instr::PrintBool(a) => writeln!(self.out, "{}", n[a as usize] != 0)?,
            Instr::PrintText(a) => writeln!(self.out, "{}", t[a as usize].text())?,
            Instr::PrintList(a, ty) => {
                writeln!(self.out, "{}", t[a as usize].value(self.program.types[ty as usize]))?;
            }
            Instr::PrintNil => writeln!(self.out, "nil")?,

            Instr::Jump(..)
            | Instr::JumpIf(..)
            | Instr::JumpIfNot(..)
            | Instr::JumpIfEqual(..)
            | Instr::JumpIfNotEqual(..)
            | Instr::JumpIfLess(..)
            | Instr::JumpIfLessEqual(..)
            | Instr::JumpIfEqualConst(..)
            | Instr::JumpIfNotEqualConst(..)
            | Instr::JumpIfLessConst(..)
            | Instr::JumpIfLessEqualConst(..)
            | Instr::JumpIfGreaterConst(..)
            | Instr::JumpIfGreaterEqualConst(..)
            | Instr::Call { .. }
            | Instr::Return(..)
            | Instr::ReturnObject(..)
            | Instr::ReturnNil => unreachable!("whoever runs the code follows it"),
        }
        Ok(())
    }
}

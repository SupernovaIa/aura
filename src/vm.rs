//! The virtual machine (D22): runs bytecode.
//!
//! It only gets programs that have been checked and verified, so it doesn't
//! look at types or contracts. What it still checks is what nobody has
//! proven: overflow, division by zero, ordering a NaN, indexes out of range
//! and too many nested calls. Its errors are the same as the tree-walker's.

use std::io::{self, Write};
use std::rc::Rc;

use crate::ast::Type;
use crate::bytecode::{Instr, Program};
use crate::diagnostic::{Code, Diagnostic};
use crate::interpreter::{MAX_CALL_DEPTH, Value, out_of_range, too_many_calls};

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

    fn len(&self) -> usize {
        match self {
            Object::Numbers(items) => items.len(),
            _ => self.objects().len(),
        }
    }

    fn equals(&self, other: &Object, floats: bool) -> bool {
        match self {
            Object::Numbers(items) if floats => {
                let other = other.numbers();
                items.len() == other.len()
                    && items
                        .iter()
                        .zip(other)
                        .all(|(a, b)| f64::from_bits(*a) == f64::from_bits(*b))
            }
            Object::Numbers(items) => **items == *other.numbers(),
            Object::Objects(items) => {
                let other = other.objects();
                items.len() == other.len()
                    && items.iter().zip(other).all(|(a, b)| a.equals(b, floats))
            }
            _ => self.text() == other.text(),
        }
    }

    /// The same value as the tree-walker has it, to print it.
    fn value(&self, ty: Type) -> Value {
        let Type::List(item) = ty else {
            return Value::Str(self.text().to_string());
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
pub fn run(program: &Program, out: &mut dyn Write) -> Result<(), Stop> {
    let result = execute(program, out);
    // What was printed before an error comes out before it.
    out.flush()?;
    result
}

fn execute(program: &Program, out: &mut dyn Write) -> Result<(), Stop> {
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

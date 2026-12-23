//! Native code (D25, D27): programs as machine code, written straight into
//! memory and run from there, on Apple Silicon and on x86-64.
//!
//! This is the only part of Aura with `unsafe` code: the machine does what the
//! code says, and nothing checks a mistake here. That is why it leaves
//! everything that isn't a number, a jump or a call to `Runtime::apply`, and
//! why the tests compare it with the VM on random programs.

#[cfg(any(test, target_arch = "aarch64"))]
#[cfg_attr(not(target_arch = "aarch64"), allow(dead_code))]
mod arm;
mod asm;
mod plan;
mod translate;
#[cfg(any(test, target_arch = "x86_64"))]
#[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
mod x86;

#[cfg(target_arch = "aarch64")]
use arm as machine;
#[cfg(target_arch = "x86_64")]
use x86 as machine;

use std::ffi::c_void;
use std::io::{Read, Write};
use std::ptr;
use std::rc::Rc;

use crate::bytecode::{Instr, Program};
use crate::interpreter::too_many_calls;
use crate::object::{Object, Table};
use crate::runtime::{Failure, Runtime, Stop};

/// What the machine code needs from Rust. It finds each field by its
/// position. The register `CONTEXT` holds its address while the program runs.
#[repr(C)]
struct Context<'a> {
    /// The stack of Rust, to go back to it.
    rust_stack: usize,
    /// Where the object registers start and end.
    objects: *mut Object,
    objects_end: *mut Object,
    apply: extern "C" fn(&mut Context, *mut Object, *mut u64, usize, usize) -> usize,
    fail: extern "C" fn(&mut Context, Failed, usize, usize),
    grow: extern "C" fn(&mut Context, *mut Object, usize) -> *mut Object,
    clear: extern "C" fn(&mut Context, *mut Object, usize),

    // From here on, only for Rust.
    all_objects: Vec<Object>,
    runtime: Runtime<'a>,
    stop: Option<Stop>,
}

/// What the machine code itself finds wrong.
#[derive(Debug, Clone, Copy)]
#[repr(usize)]
enum Failed {
    Overflow,
    DivisionByZero,
    Nan,
    TooManyCalls,
}

/// Do an instruction that the machine code leaves to Rust. Returns 1 if the
/// program stops there.
extern "C" fn apply(
    context: &mut Context,
    objects: *mut Object,
    numbers: *mut u64,
    routine: usize,
    pc: usize,
) -> usize {
    let routine = &context.runtime.program.routines[routine];
    // SAFETY: the machine code gives the registers of the call in progress.
    // Its slots are in its part of the stack, and `grow` has made sure that the
    // objects are there. Nothing else uses them until this returns.
    let (n, t) = unsafe {
        (
            std::slice::from_raw_parts_mut(numbers, routine.numbers as usize),
            std::slice::from_raw_parts_mut(objects, routine.objects as usize),
        )
    };
    match context.runtime.apply(routine.code[pc], n, t, &routine.spans, pc) {
        Ok(()) => 0,
        Err(stop) => {
            context.stop = Some(stop);
            1
        }
    }
}

extern "C" fn fail(context: &mut Context, failed: Failed, routine: usize, pc: usize) {
    let program = context.runtime.program;
    let routine = &program.routines[routine];
    let span = routine.spans[pc];
    context.stop = Some(match (failed, routine.code[pc]) {
        (Failed::Overflow, _) => Failure::Overflow.at(span),
        (Failed::DivisionByZero, _) => Failure::DivisionByZero.at(span),
        (Failed::Nan, _) => Failure::Nan.at(span),
        (Failed::TooManyCalls, Instr::Call { function, .. }) => {
            let name = &program.routines[function as usize].name;
            Stop::Error(too_many_calls(name, span))
        }
        (Failed::TooManyCalls, other) => unreachable!("{:?} is not a call", other),
    });
}

/// Make room for `count` objects from `base`. They may all move, so it
/// returns where `base` is now. Nobody else has an address of an object.
extern "C" fn grow(context: &mut Context, base: *mut Object, count: usize) -> *mut Object {
    let start = (base as usize - context.objects as usize) / size_of::<Object>();
    context.all_objects.resize((start + count) * 2, Object::Empty);
    context.find_objects();
    context.objects.wrapping_add(start)
}

/// Let go of `count` objects from `first`.
extern "C" fn clear(_: &mut Context, first: *mut Object, count: usize) {
    // SAFETY: as in `apply`.
    unsafe { std::slice::from_raw_parts_mut(first, count) }.fill(Object::Empty);
}

impl Context<'_> {
    fn find_objects(&mut self) {
        let range = self.all_objects.as_mut_ptr_range();
        (self.objects, self.objects_end) = (range.start, range.end);
    }
}

/// Where things are inside a list. Rust doesn't promise it, so Aura looks at
/// one before relying on it.
#[derive(PartialEq)]
struct Layout {
    /// From the address in an object to how many owners the list has.
    owners: u32,
    /// And to where its items are, how many, and how many fit there.
    items: u32,
    len: u32,
    capacity: u32,
    /// What the first word of an object says when it is a map.
    map: u32,
}

impl Layout {
    /// `None` if something isn't as the machine code needs it.
    fn find() -> Option<Layout> {
        let numbers = Layout::of(&[10, 20, 30], Object::Numbers)?;
        // A list of objects, a string and a map must be like it.
        let objects = Layout::of(&[Object::Empty, Object::Empty, Object::Empty], Object::Objects)?;
        let owners = [
            Object::from("text"),
            Object::Map(Rc::new(Table::new(true, true))),
        ];
        let same = numbers == objects && owners.iter().all(|object| owners_of(object) == 1);
        same.then_some(numbers)
    }

    fn of<T: Clone>(three: &[T; 3], object: fn(Rc<Vec<T>>) -> Object) -> Option<Layout> {
        let mut items: Vec<T> = Vec::with_capacity(7);
        items.extend_from_slice(three);
        let (address, capacity) = (items.as_ptr() as usize, items.capacity());
        let list = Rc::new(items);
        let inside = Rc::as_ptr(&list).cast::<usize>();
        let object = object(Rc::clone(&list));
        if owners_of(&object) != 2 {
            return None;
        }

        const WORDS: usize = size_of::<Vec<u64>>() / 8;
        // SAFETY: a `Vec` is the same size whatever its items are, and has no
        // padding, so all its words can be read.
        let words = unsafe { inside.cast::<[usize; WORDS]>().read() };
        let base = (inside as usize).checked_sub(pointer(&object) as usize)?;
        let position = |value: usize| {
            let mut places = (0..WORDS).filter(|&i| words[i] == value);
            match (places.next(), places.next()) {
                (Some(i), None) => Some((base + 8 * i) as u32),
                _ => None,
            }
        };
        Some(Layout {
            owners: 0,
            items: position(address)?,
            len: position(three.len())?,
            capacity: position(capacity)?,
            map: Object::MAP,
        })
    }
}

/// The pointer in an object that isn't empty.
fn pointer(object: &Object) -> *const usize {
    // SAFETY: an `Object` is `repr(C)`: a word that says which one it is and
    // then its `Rc`, which is one pointer, or two words for a string.
    unsafe { ptr::from_ref(object).cast::<*const usize>().add(1).read() }
}

/// How many owners it has: what the machine code expects at that address.
fn owners_of(object: &Object) -> usize {
    // SAFETY: an `Rc` points to its counters, followed by the value. If a
    // string had its length first, this would be a small number, not an address.
    match pointer(object) {
        address if (address as usize) < 4096 => 0,
        address => unsafe { address.read() },
    }
}

mod system {
    use std::ffi::c_void;

    pub const READ: i32 = 1;
    pub const WRITE: i32 = 2;
    pub const EXECUTE: i32 = 4;
    /// Private memory, with nothing in it.
    #[cfg(target_os = "macos")]
    pub const NEW: i32 = 0x1002;
    /// On Linux, also without asking whether there is enough for all of it.
    #[cfg(target_os = "linux")]
    pub const NEW: i32 = 0x4022;

    unsafe extern "C" {
        pub fn mmap(at: *mut c_void, size: usize, can: i32, kind: i32, file: i32, from: i64)
        -> *mut c_void;
        pub fn mprotect(at: *mut c_void, size: usize, can: i32) -> i32;
        pub fn munmap(at: *mut c_void, size: usize) -> i32;
        /// Make the machine forget old code from these addresses. x86-64 does it
        /// by itself.
        #[cfg(target_arch = "aarch64")]
        pub fn sys_icache_invalidate(at: *mut c_void, size: usize);
    }
}

/// Memory from the system. It takes no real memory until it is used.
struct Memory {
    start: *mut c_void,
    size: usize,
}

impl Memory {
    fn new(size: usize) -> Option<Memory> {
        // SAFETY: it asks for new memory, away from any other.
        let start = unsafe {
            system::mmap(ptr::null_mut(), size, system::READ | system::WRITE, system::NEW, -1, 0)
        };
        // The system says "no" with -1.
        (start as isize != -1).then_some(Memory { start, size })
    }

    fn protect(&self, start: usize, size: usize, can: i32) -> Option<()> {
        // SAFETY: the callers only change memory that they don't use as before.
        let result = unsafe { system::mprotect(self.start.wrapping_byte_add(start), size, can) };
        (result == 0).then_some(())
    }
}

impl Drop for Memory {
    fn drop(&mut self) {
        // SAFETY: nobody keeps an address in this memory.
        unsafe { system::munmap(self.start, self.size) };
    }
}

/// A program as machine code, ready to run.
pub struct Code {
    memory: Memory,
    stack: Memory,
}

/// The largest page of the systems Aura runs on.
const PAGE: usize = 16 * 1024;

impl Code {
    /// `None` if this program needs something the machine code can't do, such
    /// as a jump that is too long. Then the VM runs it.
    pub fn new(program: &Program) -> Option<Code> {
        Code::with(program, false)
    }

    /// With almost no machine registers.
    #[cfg(test)]
    pub fn small(program: &Program) -> Option<Code> {
        Code::with(program, true)
    }

    fn with(program: &Program, small: bool) -> Option<Code> {
        if !machine::Asm::can_run() {
            return None;
        }
        let translate::Code { bytes, stack } = translate::translate(program, &Layout::find()?, small)?;
        let memory = Memory::new(bytes.len())?;
        // SAFETY: the memory is new and has this size. It stops being writable
        // before it can run.
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), memory.start.cast(), bytes.len());
            memory.protect(0, bytes.len(), system::READ | system::EXECUTE)?;
            #[cfg(target_arch = "aarch64")]
            system::sys_icache_invalidate(memory.start, bytes.len());
        }
        // What the deepest calls need, some more for the Rust they call, and a
        // page at the end that stops whoever goes past it.
        const FOR_RUST: usize = 1024 * 1024;
        let stack = Memory::new(PAGE + stack.next_multiple_of(PAGE) + FOR_RUST)?;
        stack.protect(0, PAGE, 0)?;
        Some(Code { memory, stack })
    }

    /// Run the program it was made from, writing what it prints to `out`.
    pub fn run(
        &self,
        program: &Program,
        input: &mut dyn Read,
        out: &mut dyn Write,
    ) -> Result<(), Stop> {
        let mut context = Context {
            rust_stack: 0,
            objects: ptr::null_mut(),
            objects_end: ptr::null_mut(),
            apply,
            fail,
            grow,
            clear,
            all_objects: vec![Object::Empty; 256],
            runtime: Runtime::new(program, input, out),
            stop: None,
        };
        context.find_objects();
        let stack = self.stack.start.wrapping_byte_add(self.stack.size);
        // SAFETY: the memory holds first the code of `Asm::enter`, which has
        // these arguments and leaves everything as Rust expects.
        unsafe {
            let enter: extern "C" fn(&mut Context, *mut c_void) =
                std::mem::transmute(self.memory.start);
            enter(&mut context, stack);
        }
        let stop = context.stop.take();
        drop(context);
        // What was printed before an error comes out before it.
        out.flush()?;
        stop.map_or(Ok(()), Err)
    }
}

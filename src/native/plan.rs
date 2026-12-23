//! Where the native code keeps each number register (D27).
//!
//! Every register has one home for the whole routine: a machine register, or
//! its slot in memory when there are more than fit. The ones used most, counting
//! each loop as many turns, choose first.
//!
//! The machine has two sorts of registers. A call may destroy the *free* ones,
//! so they only hold what no call finds alive. The *kept* ones survive, but a
//! routine that uses one has to save it first and restore it at the end.

use std::collections::HashMap;

use crate::ast::Type;
use crate::bytecode::{Instr, Kind, Program, Reg, Routine};
use crate::compiler::is_object;

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Home {
    Int(u8),
    Float(u8),
    /// Only its slot.
    Slot,
}

/// The registers of a machine that can be a home.
pub struct Machine {
    pub kept_ints: &'static [u8],
    pub free_ints: &'static [u8],
    pub kept_floats: &'static [u8],
    pub free_floats: &'static [u8],
}

/// Whether an instruction destroys the free registers.
#[derive(Clone, Copy, PartialEq)]
pub enum Calls {
    Never,
    /// Only in a case that is rare enough to save them right there.
    Rarely,
    Always,
}

pub struct Plan {
    pub homes: Vec<Home>,
    /// The kept registers it uses.
    pub kept_ints: Vec<u8>,
    pub kept_floats: Vec<u8>,
    /// What must survive each instruction that calls rarely.
    pub alive: HashMap<usize, Vec<Reg>>,
    /// The parameters it reads.
    pub alive_at_start: Vec<Reg>,
}

/// A register, and what it holds.
type Number = (Reg, Kind);

/// The number registers an instruction writes and reads, calls included.
pub fn numbers(program: &Program, instr: Instr) -> (Option<Number>, Vec<Number>) {
    if let Instr::Call { function, numbers: first, .. } = instr {
        let callee = &program.routines[function as usize];
        let reads = params(callee).map(|(reg, kind)| (first + reg, kind)).collect();
        return (result(callee).map(|kind| (first, kind)), reads);
    }
    let numbers = instr.numbers();
    let mut reads: Vec<Number> = numbers.reads.into_iter().flatten().collect();
    let (first, count) = numbers.run;
    reads.extend((first..first + count).map(|reg| (reg, Kind::Any)));
    (numbers.write, reads)
}

fn kind(ty: Type) -> Option<Kind> {
    match ty {
        Type::Nil => None,
        Type::Float => Some(Kind::Float),
        ty if is_object(ty) => None,
        _ => Some(Kind::Int),
    }
}

/// The parameters that arrive in number registers.
pub fn params(routine: &Routine) -> impl Iterator<Item = Number> {
    (0..).zip(routine.params.iter().filter_map(|ty| kind(*ty)))
}

/// What it returns, if it is a number.
pub fn result(routine: &Routine) -> Option<Kind> {
    kind(routine.result)
}

/// A set of registers.
#[derive(Clone, PartialEq)]
struct Set(Vec<u64>);

impl Set {
    fn new(size: usize) -> Self {
        Set(vec![0; size.div_ceil(64)])
    }

    fn add(&mut self, reg: Reg) {
        self.0[reg as usize / 64] |= 1 << (reg % 64);
    }

    fn remove(&mut self, reg: Reg) {
        self.0[reg as usize / 64] &= !(1 << (reg % 64));
    }

    fn add_all(&mut self, other: &Set) {
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            *a |= b;
        }
    }

    fn list(&self) -> Vec<Reg> {
        let mut regs = Vec::new();
        for (i, word) in self.0.iter().enumerate() {
            let mut left = *word;
            while left != 0 {
                regs.push(i as Reg * 64 + left.trailing_zeros());
                left &= left - 1;
            }
        }
        regs
    }
}

/// How much a register is used, as an integer or as a float.
#[derive(Clone, Copy, Default)]
struct Uses {
    ints: f64,
    floats: f64,
    others: f64,
}

pub fn plan(
    program: &Program,
    routine: &Routine,
    machine: &Machine,
    calls: impl Fn(Instr) -> Calls,
) -> Plan {
    let code = &routine.code;
    let count = routine.numbers as usize;

    // How many times each instruction runs, more or less: ten for each loop
    // it is in. A loop goes from where a jump lands to the last such jump.
    let mut loops: HashMap<u32, usize> = HashMap::new();
    for (pc, instr) in code.iter().enumerate() {
        if let Some(to) = instr.target()
            && to as usize <= pc
        {
            loops.insert(to, pc);
        }
    }
    let mut change = vec![0i32; code.len() + 1];
    for (start, end) in loops {
        change[start as usize] += 1;
        change[end + 1] -= 1;
    }

    let mut uses = vec![Uses::default(); count];
    let mut depth = 0;
    let mut note = |(reg, kind): Number, times: f64| {
        let uses = &mut uses[reg as usize];
        match kind {
            Kind::Int => uses.ints += times,
            Kind::Float => uses.floats += times,
            Kind::Any => uses.others += times,
        }
    };
    params(routine).for_each(|param| note(param, 1.0));
    for (pc, instr) in code.iter().enumerate() {
        depth += change[pc];
        let times = 10f64.powi(depth.min(12));
        let (write, reads) = numbers(program, *instr);
        write.into_iter().chain(reads).for_each(|number| note(number, times));
    }

    // Which registers are alive, that is, still to be read, at the start of
    // each block of code. A block has no jumps, neither into it nor out of it.
    let mut starts = vec![false; code.len() + 1];
    starts[0] = true;
    for (pc, instr) in code.iter().enumerate() {
        if let Some(to) = instr.target() {
            starts[to as usize] = true;
        }
        if instr.target().is_some() || instr.is_last() {
            starts[pc + 1] = true;
        }
    }
    let blocks: Vec<usize> = (0..code.len()).filter(|&pc| starts[pc]).collect();
    let block_at: HashMap<usize, usize> = blocks.iter().enumerate().map(|(b, pc)| (*pc, b)).collect();
    let end_of = |b: usize| blocks.get(b + 1).copied().unwrap_or(code.len());
    let mut alive: Vec<Set> = vec![Set::new(count); blocks.len()];
    let after = |b: usize, alive: &[Set]| {
        let last = code[end_of(b) - 1];
        let mut set = Set::new(count);
        if let Some(to) = last.target() {
            set.add_all(&alive[block_at[&(to as usize)]]);
        }
        if !last.is_last() && b + 1 < blocks.len() {
            set.add_all(&alive[b + 1]);
        }
        set
    };
    let step = |pc: usize, set: &mut Set| {
        let (write, reads) = numbers(program, code[pc]);
        if let Some((reg, _)) = write {
            set.remove(reg);
        }
        reads.iter().for_each(|(reg, _)| set.add(*reg));
    };
    loop {
        let mut changed = false;
        for b in (0..blocks.len()).rev() {
            let mut set = after(b, &alive);
            (blocks[b]..end_of(b)).rev().for_each(|pc| step(pc, &mut set));
            if set != alive[b] {
                alive[b] = set;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut crosses = Set::new(count);
    let mut rarely = HashMap::new();
    for (b, start) in blocks.iter().enumerate() {
        let mut set = after(b, &alive);
        for pc in (*start..end_of(b)).rev() {
            let calls = calls(code[pc]);
            if calls != Calls::Never {
                let mut survives = set.clone();
                if let (Some((reg, _)), _) = numbers(program, code[pc]) {
                    survives.remove(reg);
                }
                match calls {
                    Calls::Always => crosses.add_all(&survives),
                    _ => drop(rarely.insert(pc, survives.list())),
                }
            }
            step(pc, &mut set);
        }
    }
    let crosses: Vec<Reg> = crosses.list();

    let total = |reg: usize| uses[reg].ints + uses[reg].floats + uses[reg].others;
    let mut order: Vec<usize> = (0..count).filter(|&reg| total(reg) > 0.0).collect();
    order.sort_by(|&a, &b| total(b).total_cmp(&total(a)).then(a.cmp(&b)));

    let mut plan = Plan {
        homes: vec![Home::Slot; count],
        kept_ints: Vec::new(),
        kept_floats: Vec::new(),
        alive: rarely,
        alive_at_start: alive.first().map_or(Vec::new(), Set::list),
    };
    let mut free_ints = machine.free_ints.iter();
    let mut free_floats = machine.free_floats.iter();
    for reg in order {
        let float = uses[reg].floats > uses[reg].ints;
        let (kept, free, all_kept) = match float {
            true => (&mut plan.kept_floats, &mut free_floats, machine.kept_floats),
            false => (&mut plan.kept_ints, &mut free_ints, machine.kept_ints),
        };
        let mut found = None;
        if crosses.binary_search(&(reg as Reg)).is_err() {
            found = free.next().copied();
        }
        // Saving and restoring one costs as much as two uses.
        if found.is_none() && total(reg) > 2.0 && kept.len() < all_kept.len() {
            found = Some(all_kept[kept.len()]);
            kept.extend(found);
        }
        if let Some(machine_reg) = found {
            plan.homes[reg] = match float {
                true => Home::Float(machine_reg),
                false => Home::Int(machine_reg),
            };
        }
    }
    plan
}

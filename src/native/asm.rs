//! What the assemblers of every machine have in common (D29): registers,
//! conditions, and places in the code that aren't known yet.
//!
//! `arm.rs` and `x86.rs` have the same operations with the same names, so
//! `translate.rs` works with either one. They also say what each register is for.

/// A machine register, integer or float, by its number.
pub type R = u8;

/// What a comparison left, to jump or to give a Bool.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum If {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    /// Unsigned, as the next two.
    Below,
    AtLeast,
    Above,
    /// The last sum, subtraction or product didn't fit.
    Overflow,
    /// One of two floats is a NaN. The next two are only for when none is.
    Nan,
    LessFloat,
    LessEqualFloat,
}

/// A place in the code, maybe not known yet.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Label(usize);

/// Where the labels are, and the jumps to them. `Jump` is what a machine needs
/// to know to write one.
pub struct Labels<Jump> {
    places: Vec<Option<usize>>,
    /// Where each jump is written, and where it goes.
    pub jumps: Vec<(usize, Label, Jump)>,
}

impl<Jump> Default for Labels<Jump> {
    fn default() -> Self {
        Labels { places: Vec::new(), jumps: Vec::new() }
    }
}

impl<Jump> Labels<Jump> {
    pub fn new_label(&mut self) -> Label {
        self.places.push(None);
        Label(self.places.len() - 1)
    }

    pub fn land(&mut self, label: Label, at: usize) {
        self.places[label.0] = Some(at);
    }

    pub fn place(&self, label: Label) -> usize {
        self.places[label.0].expect("every label has a place")
    }
}

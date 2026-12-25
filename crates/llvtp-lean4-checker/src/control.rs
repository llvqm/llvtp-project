//! When to stop: errors and resource limits.

use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Instant;

/// Why a check ended without success.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Stop {
    /// The declaration breaks a rule.
    Rejected(String),
    /// A resource ran out, so nothing is known about the declaration.
    Limit(String),
    /// The answer is not needed any more.
    Cancelled,
}

pub(crate) type Result<T> = std::result::Result<T, Box<Stop>>;

pub(crate) fn reject<T>(reason: impl Into<String>) -> Result<T> {
    Err(Box::new(Stop::Rejected(reason.into())))
}

pub(crate) fn limit<T>(what: impl Into<String>) -> Result<T> {
    Err(Box::new(Stop::Limit(what.into())))
}

/// What all threads of one check share.
#[derive(Debug)]
pub(crate) struct Control {
    pub deadline: Option<Instant>,
    /// Declarations from this one on need not be checked.
    pub end: AtomicU32,
}

/// Address of the caller's stack frame, more or less.
#[inline(always)]
fn stack_position() -> usize {
    let marker = 0_u8;
    std::hint::black_box(std::ptr::from_ref(&marker)) as usize
}

/// Watches the resources of one thread. A recursive function asks it at every
/// step, because a stack overflow could not be turned into an answer: it would
/// end the whole process.
#[derive(Debug)]
pub(crate) struct Meter<'a> {
    control: &'a Control,
    stack_start: usize,
    stack_size: usize,
    steps: u32,
    /// The declaration being checked.
    pub current: u32,
}

/// Left for the functions that do not ask.
const STACK_RESERVE: usize = 1 << 18;

impl<'a> Meter<'a> {
    /// Must be called near the start of a thread with a stack of the given size.
    pub fn new(control: &'a Control, stack_size: usize) -> Self {
        let stack_size = stack_size.saturating_sub(STACK_RESERVE);
        Self { control, stack_start: stack_position(), stack_size, steps: 0, current: 0 }
    }

    #[inline(always)]
    pub fn step(&mut self, terms: usize, term_limit: usize) -> Result<()> {
        if self.stack_start.abs_diff(stack_position()) > self.stack_size {
            return limit("terms are nested too deeply");
        }
        self.steps = self.steps.wrapping_add(1);
        if self.steps & 0xfff == 0 { self.look(terms, term_limit) } else { Ok(()) }
    }

    #[cold]
    fn look(&self, terms: usize, term_limit: usize) -> Result<()> {
        if terms > term_limit {
            return limit("too many terms");
        }
        if self.current >= self.control.end.load(Ordering::Relaxed) {
            return Err(Box::new(Stop::Cancelled));
        }
        self.look_at_clock()
    }

    /// To be called for every declaration and question, because many small ones
    /// can be checked before [`Meter::step`] looks.
    pub fn look_at_clock(&self) -> Result<()> {
        if self.control.deadline.is_some_and(|deadline| Instant::now() > deadline) {
            return limit("out of time");
        }
        Ok(())
    }
}

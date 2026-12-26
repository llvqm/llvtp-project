//! Checking all declarations, in parallel.

use std::sync::Arc;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use crate::control::{Control, Meter, Result, Stop, reject};
use crate::env::{Constant, Declaration, Environment, Kind};
use crate::infer::{Checker, Rules};
use crate::load::Loader;
use crate::store::{Name, Store};

/// How to check, and how much to spend on it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Options {
    /// Revision of the Lean 4 theory whose rules apply.
    pub revision: u32,
    pub threads: usize,
    pub timeout: Option<Duration>,
    /// Stack of each thread, in bytes. It is reserved, but memory is used only
    /// for what a check needs.
    pub stack: usize,
    /// Terms that a thread may make for one declaration. Whatever else it makes for one
    /// counts as well, including names, levels, lists, texts and entries in the
    /// occurrence check's table. A computed number with more than 64 bits counts
    /// as one term for every 64 bytes.
    pub terms: usize,
}

impl Options {
    pub fn new(revision: u32) -> Self {
        let threads = std::thread::available_parallelism().map_or(1, usize::from);
        Self { revision, threads: threads.min(8), timeout: None, stack: 1 << 29, terms: 1 << 26 }
    }
}

/// The answer to a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// Every declaration is correct.
    Correct,
    /// The first declaration, in the order of the modules, that is not.
    Wrong { declaration: String, reason: String },
    /// Nothing is known, because something ran out.
    Unfinished { declaration: Option<String>, reason: String },
}

/// Modules that can be checked.
#[derive(Debug)]
pub struct Program {
    pub(crate) env: Environment,
}

impl From<Loader> for Program {
    fn from(loader: Loader) -> Self {
        Self { env: loader.finish() }
    }
}

impl Program {
    /// Number of constants that the modules have.
    pub fn constants(&self) -> usize {
        self.env.constants.len()
    }

    /// Checks every declaration.
    ///
    /// This does not look at what the axioms say, nor whether constants that
    /// have a meaning for the rules, such as `Nat.add`, are defined as usual.
    pub fn check(&self, options: &Options) -> Outcome {
        let Some(rules) = Rules::of_revision(options.revision) else {
            let reason = format!("the rules of revision {} are not known", options.revision);
            return Outcome::Unfinished { declaration: None, reason };
        };
        let count = self.env.declarations.len();
        let control = Control {
            deadline: options.timeout.and_then(|timeout| Instant::now().checked_add(timeout)),
            end: AtomicU32::new(count as u32),
        };
        let next = AtomicUsize::new(0);
        let work = || {
            let meter = Meter::new(&control, options.stack);
            let store = Store::new(&self.env.base, meter, options.terms);
            let mut checker = Checker::new(&self.env, rules, store);
            let mut problems = Vec::new();
            loop {
                let at = next.fetch_add(1, Ordering::Relaxed);
                if at >= control.end.load(Ordering::Relaxed) as usize {
                    return problems;
                }
                let result = control.look_at_clock();
                let result = result.and_then(|()| checker.check_declaration(at));
                if let Err(stop) = control.look_at_clock().and(result) {
                    // What comes later need not be looked at, but something
                    // earlier could still be wrong.
                    if *stop != Stop::Cancelled {
                        control.end.fetch_min(at as u32, Ordering::Relaxed);
                        problems.push((at, *stop));
                    }
                }
            }
        };
        let mut problems = Vec::new();
        let mut failed = None;
        std::thread::scope(|scope| {
            let threads: Vec<_> = (0..options.threads.max(1))
                .filter_map(|_| {
                    let builder = std::thread::Builder::new().stack_size(options.stack);
                    builder.spawn_scoped(scope, work).map_err(|error| failed = Some(error)).ok()
                })
                .collect();
            if threads.is_empty() {
                return;
            }
            failed = None;
            for thread in threads {
                match thread.join() {
                    Ok(found) => problems.extend(found),
                    Err(_) => failed = Some(std::io::Error::other("the checker has an error")),
                }
            }
        });
        if let Some(error) = failed {
            return Outcome::Unfinished { declaration: None, reason: error.to_string() };
        }
        let Some((at, stop)) = problems.into_iter().min_by_key(|&(at, _)| at) else {
            return Outcome::Correct;
        };
        let declaration = self.display(at);
        match stop {
            Stop::Rejected(reason) => Outcome::Wrong { declaration, reason },
            Stop::Limit(reason) => Outcome::Unfinished { declaration: Some(declaration), reason },
            Stop::Cancelled => unreachable!("not recorded"),
        }
    }

    fn display(&self, declaration: usize) -> String {
        let name = match &self.env.declarations[declaration] {
            Declaration::Broken { name, .. } => *name,
            Declaration::Single(at) => self.env.constants[*at as usize].name,
            Declaration::Inductive { types, .. } => match types.first() {
                Some(&at) => self.env.constants[at as usize].name,
                None => Name::ANONYMOUS,
            },
        };
        self.env.base.display(name)
    }
}

impl Checker<'_> {
    fn check_declaration(&mut self, at: usize) -> Result<()> {
        self.start(at as u32);
        let env = self.env;
        let constants = |ids: &[u32]| -> Vec<&Constant> {
            ids.iter().map(|&at| &env.constants[at as usize]).collect()
        };
        match &env.declarations[at] {
            Declaration::Broken { reason, .. } => reject(reason.clone()),
            Declaration::Single(at) => self.check_constant(&env.constants[*at as usize]),
            Declaration::Inductive { types, ctors, recursors } => {
                self.check_inductive(&constants(types), &constants(ctors), &constants(recursors))
            }
        }
    }

    fn check_constant(&mut self, constant: &Constant) -> Result<()> {
        let mut names = constant.params.to_vec();
        names.sort_unstable();
        names.dedup();
        if names.len() != constant.params.len() {
            return reject("has the same universe parameter twice");
        }
        let params: Arc<[Name]> = constant.params.clone().into();
        let sort = self.check(constant.ty, &params)?;
        let level = self.expect_sort(sort)?;
        let value = match constant.kind {
            Kind::Axiom => return Ok(()),
            Kind::Quot(part) => return self.check_quotient(constant, part),
            Kind::Definition { value, .. } | Kind::Opaque { value } => value,
            Kind::Theorem { value } => {
                if !self.store.is_always_zero(level)? {
                    return reject("is a theorem, but its type is not a proposition");
                }
                value
            }
            Kind::Inductive(_) | Kind::Ctor(_) | Kind::Recursor(_) => {
                return reject("is not part of an inductive type");
            }
        };
        let found = self.check(value, &params)?;
        if self.equal(found, constant.ty)? { Ok(()) } else { reject("does not have its type") }
    }
}

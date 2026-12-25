//! What is stored about inductive types besides their constructors.
//!
//! Lean's kernel computes some of these values itself when it adds a type, and
//! takes others, such as the universe parameters, from one type of a block for all
//! of them. Its checker does not compare all of them with an export, so a wrong
//! value would go unnoticed there, although others may rely on it.

use std::collections::HashMap;

use llvtp_ir::{
    Decl, Digest, Expr, ExprId, InductiveBlock, Module, ModuleDigests, Name, NameId, Recursor,
};

/// What the audit needs to know about the terms of a module. It is found out for
/// all of them at once, because types of constructors can share long parts.
#[derive(Debug)]
pub(crate) struct Terms(Vec<Facts>);

/// Numbers of declarations are counted from 1, and 0 means that there is none.
#[derive(Debug, Clone, Copy, Default)]
struct Facts {
    /// Number of function types at the start.
    binders: u32,
    /// The last declaration of an inductive type of this module that is mentioned.
    mentioned: u32,
    /// The same for the arguments of the function types at the start.
    in_arguments: u32,
    /// The same for those arguments that are written as functions.
    under_pi: u32,
}

impl Terms {
    pub fn new(module: &Module) -> Self {
        let mut types = vec![0; module.names().len()];
        for (number, decl) in (1..).zip(module.decls()) {
            if let Decl::Inductive(block) = decl {
                block.types.iter().for_each(|ty| types[ty.head.name.index()] = number);
            }
        }
        let mut all: Vec<Facts> = Vec::with_capacity(module.exprs().len());
        for &expr in module.exprs() {
            // This follows the definitions in Lean's `inductive.cpp`, which look at
            // the terms as they are, without reducing anything.
            let mentioned =
                |parts: &[ExprId]| parts.iter().map(|part| all[part.index()].mentioned).max();
            let mentioned = match expr {
                Expr::App(left, right) => mentioned(&[left, right]),
                Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => mentioned(&[ty, body]),
                Expr::Let { ty, value, body, .. } => mentioned(&[ty, value, body]),
                Expr::Proj { value, .. } => mentioned(&[value]),
                Expr::Const(name, _) => Some(types[name.index()]),
                // The audit refuses extension nodes in this theory anyway.
                Expr::BVar(_)
                | Expr::Sort(_)
                | Expr::NatLit(_)
                | Expr::StrLit(_)
                | Expr::Ext(_) => None,
            };
            let mut facts = Facts { mentioned: mentioned.unwrap_or(0), ..Facts::default() };
            if let Expr::Pi { ty, body, .. } = expr {
                let (ty, rest) = (all[ty.index()], all[body.index()]);
                facts.binders = rest.binders + 1;
                facts.in_arguments = rest.in_arguments.max(ty.mentioned);
                let inner = if ty.binders > 0 { ty.mentioned } else { 0 };
                facts.under_pi = rest.under_pi.max(inner);
            }
            all.push(facts);
        }
        Self(all)
    }
}

/// How an argument of a constructor is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Form {
    Function,
    /// A variable, by the number of binders between it and its own.
    Variable(u32),
    Other,
}

#[derive(Debug, Clone, Copy)]
struct Argument {
    form: Form,
    /// The place of the next one in the list of all.
    next: Option<usize>,
}

#[derive(Debug, Clone, Copy)]
struct Constructor {
    /// Parameters of its type, which come first.
    params: u32,
    first: Option<usize>,
}

/// The constructors of all types with parameters in all modules so far, as far as it
/// matters for the types that are nested in them. Constructors can share the end of
/// their types, and then they share it here.
#[derive(Debug)]
pub(crate) struct Constructors {
    /// By the digest of the name.
    all: HashMap<Digest, Constructor>,
    arguments: Vec<Argument>,
    /// How many terms may be visited in recursors beyond one visit for each term, in all
    /// modules together.
    extra_visits: usize,
}

/// Takes less than a second.
const EXTRA_VISITS: usize = 1 << 24;

impl Default for Constructors {
    fn default() -> Self {
        Self { all: HashMap::new(), arguments: Vec::new(), extra_visits: EXTRA_VISITS }
    }
}

impl Constructors {
    /// Approximate memory in bytes.
    pub fn memory(&self) -> u64 {
        let entry = size_of::<(Digest, Constructor)>() + 1;
        (self.all.capacity() * entry + self.arguments.capacity() * size_of::<Argument>()) as u64
    }

    fn add(&mut self, inspected: &mut Inspected<'_>, block: &InductiveBlock) {
        let module = inspected.module;
        for ctor in block.ctors.iter().filter(|ctor| ctor.num_params > 0) {
            let (mut rest, mut new) = (ctor.head.ty, Vec::new());
            let mut first = loop {
                if let Some(&known) = inspected.places.get(&rest) {
                    break Some(known);
                }
                let Expr::Pi { ty, body, .. } = module.expr(rest) else { break None };
                let form = match module.expr(ty) {
                    Expr::Pi { .. } => Form::Function,
                    Expr::BVar(index) => Form::Variable(index),
                    _ => Form::Other,
                };
                new.push((rest, form));
                rest = body;
            };
            for (term, form) in new.into_iter().rev() {
                inspected.places.insert(term, self.arguments.len());
                self.arguments.push(Argument { form, next: first });
                first = Some(self.arguments.len() - 1);
            }
            let name = *inspected.digests.name(ctor.head.name);
            self.all.insert(name, Constructor { params: ctor.num_params, first });
        }
    }
}

/// A module whose inductive types are looked at, one after another.
#[derive(Debug)]
pub(crate) struct Inspected<'a> {
    module: &'a Module,
    digests: &'a ModuleDigests,
    terms: Terms,
    /// Where the arguments of a constructor are that begin with this term.
    places: HashMap<ExprId, usize>,
    /// How many terms may still be visited in recursors, without the extra ones.
    visits: usize,
}

impl<'a> Inspected<'a> {
    pub fn new(module: &'a Module, digests: &'a ModuleDigests) -> Self {
        let (terms, visits) = (Terms::new(module), module.exprs().len());
        Self { module, digests, terms, places: HashMap::new(), visits }
    }

    /// Whether what is stored fits the rest of the block, which is declaration `number`
    /// of the module, counted from 1. `earlier` has the constructors declared before it,
    /// and then also those of the block.
    pub fn fits(
        &mut self,
        number: u32,
        block: &InductiveBlock,
        earlier: &mut Constructors,
    ) -> bool {
        self.visits += earlier.extra_visits;
        let fits = shares_parameters(&self.terms, block)
            && properties_fit(self, number, block, earlier).is_some_and(|fits| fits);
        // The module's own visits are used up first.
        earlier.extra_visits = earlier.extra_visits.min(self.visits);
        self.visits -= earlier.extra_visits;
        earlier.add(self, block);
        fits
    }

    /// The parts of a function type, or nothing if it is none. In recursors that Lean
    /// makes, hardly any term is visited twice: only the parameters of a type in which the
    /// block is nested several times. Others could share parts to cause much more work.
    fn next(&mut self, term: ExprId) -> Option<(ExprId, ExprId)> {
        self.visits = self.visits.checked_sub(1)?;
        match self.module.expr(term) {
            Expr::Pi { ty, body, .. } => Some((ty, body)),
            _ => None,
        }
    }
}

/// Whether all parts of a block have the same members and parameters. Only a
/// recursor may have one more universe parameter, which comes first.
fn shares_parameters(terms: &Terms, block: &InductiveBlock) -> bool {
    let Some(first) = block.types.first() else { return false };
    let (levels, count) = (&first.head.level_params, first.num_params);
    let is_all = |all: &[NameId]| all.iter().eq(block.types.iter().map(|ty| &ty.head.name));
    let types = block
        .types
        .iter()
        .all(|ty| ty.head.level_params == *levels && ty.num_params == count && is_all(&ty.all));
    // The constructors of each type are numbered from 0.
    let mut next: HashMap<NameId, u32> = block.types.iter().map(|ty| (ty.head.name, 0)).collect();
    let numbered = block.ctors.iter().all(|ctor| {
        next.get_mut(&ctor.inductive)
            .is_none_or(|next| std::mem::replace(next, *next + 1) == ctor.index)
    });
    types
        && numbered
        && block.ctors.iter().all(|ctor| {
            ctor.head.level_params == *levels
                && ctor.num_params == count
                && count.checked_add(ctor.num_fields) == Some(terms.0[ctor.head.ty.index()].binders)
        })
        && block.recursors.iter().all(|recursor| {
            let own = &recursor.head.level_params;
            (own == levels || own.split_first().is_some_and(|(_, rest)| *rest == **levels))
                && recursor.num_params == count
                && is_all(&recursor.all)
        })
}

/// Whether the values fit that Lean computes from the constructors. There is no answer
/// if the first recursor is not one that Lean would make.
fn properties_fit(
    inspected: &mut Inspected<'_>,
    number: u32,
    block: &InductiveBlock,
    earlier: &Constructors,
) -> Option<bool> {
    let module = inspected.module;
    // Checkers do compare recursors, so those can be relied on. There is one
    // for each type and one for each type that the block is nested in.
    let nested = block.recursors.len().checked_sub(block.types.len())?;
    // Terms can only mention this declaration and earlier ones, so if they mention
    // this one, then it is the last.
    let terms = &inspected.terms.0;
    let mut facts = block.ctors.iter().map(|ctor| terms[ctor.head.ty.index()]);
    // A constructor has an argument whose type mentions a type of the block.
    let is_rec = facts.clone().any(|facts| facts.in_arguments == number);
    // Such an argument is itself written as a function. This also counts for the types
    // that the block is nested in.
    let is_reflexive = facts.any(|facts| facts.under_pi == number)
        || (nested > 0 && is_reflexive_by_nesting(inspected, number, block, earlier)?);
    let recursors: HashMap<NameId, &Recursor> = (block.recursors.iter())
        .filter_map(|recursor| match module.names()[recursor.head.name.index()] {
            Name::Str(prefix, last) if module.string(last) == "rec" => Some((prefix, recursor)),
            _ => None,
        })
        .collect();
    Some(block.types.iter().all(|ty| {
        let recursor = recursors.get(&ty.head.name);
        recursor.is_some_and(|recursor| recursor.num_indices == ty.num_indices)
            && ty.num_nested as usize == nested
            && ty.is_rec == is_rec
            && ty.is_reflexive == is_reflexive
    }))
}

/// Whether a constructor of a type that the block is nested in, as it is for this block,
/// has an argument that is written as a function and mentions the block.
///
/// The recursor has such a constructor `C` as an argument with the type
/// `(a₁ : A₁) → … → motive … (C p₁ … a₁ …)`, but without notes such as `outParam` around
/// `Aᵢ`. So the declaration of `C`, which may be in another module, decides whether there
/// was one, or its parameter `pᵢ` if that is all of the argument's type.
fn is_reflexive_by_nesting(
    inspected: &mut Inspected<'_>,
    number: u32,
    block: &InductiveBlock,
    earlier: &Constructors,
) -> Option<bool> {
    let module = inspected.module;
    let recursor = block.recursors.first()?;
    // The block's own constructors come first.
    let others = recursor.num_minors.checked_sub(u32::try_from(block.ctors.len()).ok()?)?;
    let before = u64::from(recursor.num_params)
        + u64::from(recursor.num_motives)
        + u64::from(recursor.num_minors - others);
    let mut rest = recursor.head.ty;
    for _ in 0..before {
        rest = inspected.next(rest)?.1;
    }
    for _ in 0..others {
        let mut ty;
        (ty, rest) = inspected.next(rest)?;
        if inspected.terms.0[ty.index()].under_pi != number {
            continue;
        }
        // Assumptions of the induction come after the arguments. They do not mention the
        // block in the type of an argument that is a function.
        let (mut functions, mut count) = (Vec::new(), 0);
        while let Expr::Pi { .. } = module.expr(ty) {
            let (argument, body) = inspected.next(ty)?;
            let facts = inspected.terms.0[argument.index()];
            if facts.binders > 0 && facts.mentioned == number {
                functions.push(count);
            }
            (ty, count) = (body, count + 1);
        }
        let Expr::App(_, mut value) = module.expr(ty) else { return None };
        let mut arguments = Vec::new();
        while let Expr::App(function, argument) = module.expr(value) {
            inspected.visits = inspected.visits.checked_sub(1)?;
            arguments.push(argument);
            value = function;
        }
        arguments.reverse();
        let Expr::Const(name, _) = module.expr(value) else { return None };
        let constructor = earlier.all.get(inspected.digests.name(name))?;
        let params = arguments.get(..constructor.params as usize)?;
        let written = std::iter::successors(constructor.first, |&at| earlier.arguments[at].next)
            .map(|at| earlier.arguments[at].form);
        let mut functions = functions.into_iter().peekable();
        for (at, form) in (0u32..).zip(written.skip(params.len())) {
            if functions.next_if_eq(&at).is_none() {
                continue;
            }
            let is_function = match form {
                Form::Function => true,
                // The first variable that is not a parameter is the argument before.
                Form::Variable(index) => (params.len() + at as usize)
                    .checked_sub(1 + index as usize)
                    .and_then(|binder| params.get(binder))
                    .is_some_and(|&param| matches!(module.expr(param), Expr::Pi { .. })),
                Form::Other => false,
            };
            if is_function {
                return Some(true);
            }
            if functions.peek().is_none() {
                break;
            }
        }
    }
    Some(false)
}

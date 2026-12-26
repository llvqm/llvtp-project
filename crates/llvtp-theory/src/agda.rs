//! The extension nodes of the profile for Agda.
//!
//! This is the one place that knows how they are laid out. What does not have
//! exactly this form is refused, by the audit as well as by all that read them.

use std::cmp::Ordering;

use llvtp_ir::{BinderInfo, Decl, Expr, ExprId, ExtChild, ExtDecl, ExtNode, Head, Module, NameId};

use crate::data::{self, Findings, MAX_STEPS, is_known_form};

/// Stable theory name. The manifest assigns revisions and pins to releases.
pub const THEORY: &str = "agda";

const DECL_FUNCTION: u32 = 1;
const PATTERN_CONSTRUCTOR: u32 = 7;

/// What Agda has and the IR does not.
///
/// Levels are terms in Agda, and quantified over like others. So they are nodes here
/// and not the levels of the IR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Node {
    /// The type of all levels.
    Level,
    Zero,
    Succ(ExprId),
    Max(ExprId, ExprId),
    /// The type of types at a level.
    Set(ExprId),
    /// A function. Agda's terms do not say what the type of the variable is.
    Lambda {
        is_hidden: bool,
        body: ExprId,
    },
    /// A pattern: a constructor without its parameters, and patterns for its arguments.
    Constructor {
        constructor: ExprId,
        patterns: Vec<ExprId>,
    },
    /// A pattern that says what the value has to be, because of the others.
    Dot(ExprId),
    /// The patterns of a clause and its result, under the variables of the clause.
    Clause {
        patterns: Vec<ExprId>,
        body: ExprId,
    },
}

impl Node {
    pub fn read(node: &ExtNode) -> Option<Self> {
        let binders = u32::from(node.tag == 6);
        if node.children.iter().any(|child| child.binders != binders) {
            return None;
        }
        let children: Vec<ExprId> = node.children.iter().map(|child| child.expr).collect();
        Some(match (node.tag, &children[..], &*node.payload) {
            (1, [], []) => Self::Level,
            (2, [], []) => Self::Zero,
            (3, &[level], []) => Self::Succ(level),
            (4, &[left, right], []) => Self::Max(left, right),
            (5, &[level], []) => Self::Set(level),
            (6, &[body], &[is_hidden @ (0 | 1)]) => {
                Self::Lambda { is_hidden: is_hidden == 1, body }
            }
            (PATTERN_CONSTRUCTOR, [constructor, patterns @ ..], []) => {
                Self::Constructor { constructor: *constructor, patterns: patterns.to_vec() }
            }
            (8, &[value], []) => Self::Dot(value),
            (9, [patterns @ .., body], []) => {
                Self::Clause { patterns: patterns.to_vec(), body: *body }
            }
            _ => return None,
        })
    }

    pub fn node(self) -> ExtNode {
        let (tag, children, payload) = match self {
            Self::Level => (1, vec![], vec![]),
            Self::Zero => (2, vec![], vec![]),
            Self::Succ(level) => (3, vec![level], vec![]),
            Self::Max(left, right) => (4, vec![left, right], vec![]),
            Self::Set(level) => (5, vec![level], vec![]),
            Self::Lambda { is_hidden, body } => (6, vec![body], vec![u8::from(is_hidden)]),
            Self::Constructor { constructor, patterns } => {
                (PATTERN_CONSTRUCTOR, [vec![constructor], patterns].concat(), vec![])
            }
            Self::Dot(value) => (8, vec![value], vec![]),
            Self::Clause { patterns, body } => (9, [patterns, vec![body]].concat(), vec![]),
        };
        let binders = u32::from(tag == 6);
        let children = children.into_iter().map(|expr| ExtChild { binders, expr }).collect();
        ExtNode { tag, children, payload: payload.into() }
    }

    fn of(module: &Module, id: ExprId) -> Option<Self> {
        match module.expr(id) {
            Expr::Ext(ext) => Self::read(module.ext(ext)),
            _ => None,
        }
    }
}

/// A function or a proof, which is defined by its clauses. It may call itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub head: Head,
    /// Each is a [`Node::Clause`] under a `Lam` for each of its variables.
    pub clauses: Vec<ExprId>,
}

impl Function {
    pub fn read(decl: &ExtDecl) -> Option<Self> {
        let fits = decl.tag == DECL_FUNCTION
            && decl.head.level_params.is_empty()
            && !decl.exprs.is_empty()
            && decl.payload.is_empty();
        fits.then(|| Self { head: decl.head.clone(), clauses: decl.exprs.to_vec() })
    }

    pub fn decl(self) -> Decl {
        Decl::Ext(Box::new(ExtDecl {
            tag: DECL_FUNCTION,
            head: self.head,
            exprs: self.clauses.into(),
            payload: Box::default(),
        }))
    }
}

/// What a node of the IR can stand for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Nothing,
    /// A variable is both a term and a pattern.
    Variable,
    Term,
    Pattern,
    Clause,
}

fn kind(module: &Module, kinds: &[Kind], expr: Expr) -> Kind {
    use Kind::{Clause, Nothing, Pattern, Term, Variable};
    let terms = |ids: &[ExprId]| {
        ids.iter().all(|id| matches!(kinds[id.index()], Kind::Term | Kind::Variable))
    };
    let patterns = |ids: &[ExprId]| {
        ids.iter().all(|id| matches!(kinds[id.index()], Kind::Pattern | Kind::Variable))
    };
    let known = |info| matches!(info, BinderInfo::Default | BinderInfo::Implicit);
    let (fits, kind) = match expr {
        Expr::BVar(_) => (true, Variable),
        Expr::Const(_, levels) => (module.level_list(levels).is_empty(), Term),
        Expr::App(left, right) => (terms(&[left, right]), Term),
        Expr::Pi { info, ty, body, .. } => (known(info) && terms(&[ty, body]), Term),
        Expr::Lam { info, ty, body, .. } => {
            (known(info) && terms(&[ty]) && kinds[body.index()] == Clause, Clause)
        }
        Expr::Ext(ext) => match Node::read(module.ext(ext)) {
            None => (false, Nothing),
            Some(Node::Level | Node::Zero) => (true, Term),
            Some(Node::Succ(part) | Node::Set(part) | Node::Lambda { body: part, .. }) => {
                (terms(&[part]), Term)
            }
            Some(Node::Max(left, right)) => (terms(&[left, right]), Term),
            Some(Node::Dot(value)) => (terms(&[value]), Pattern),
            Some(Node::Constructor { constructor, patterns: parts }) => {
                let is_name = matches!(module.expr(constructor), Expr::Const(..));
                (is_name && terms(&[constructor]) && patterns(&parts), Pattern)
            }
            Some(Node::Clause { patterns: parts, body }) => {
                (patterns(&parts) && terms(&[body]), Clause)
            }
        },
        // Universes are terms, and the others Agda does not have.
        _ => (false, Nothing),
    };
    if fits { kind } else { Nothing }
}

/// Whether the patterns of a clause bind each of its variables once.
fn binds_all(module: &Module, clause: ExprId, steps: &mut usize) -> bool {
    let (mut rest, mut count) = (clause, 0u32);
    let mut step = || {
        *steps += 1;
        *steps <= MAX_STEPS
    };
    while let Expr::Lam { body, .. } = module.expr(rest) {
        if !step() {
            return false;
        }
        (rest, count) = (body, count + 1);
    }
    // `kind` has already validated the tags, binders and payloads. Borrow one
    // slice per nesting level. Copying a whole shared list at every visit could
    // do much more work than the step limit, even before the first child.
    let Expr::Ext(id) = module.expr(rest) else { return false };
    let clause = module.ext(id);
    let Some((_, patterns)) = clause.children.split_last() else { return false };
    let mut open = vec![patterns];
    let mut bound = vec![false; count as usize];
    while let Some(children) = open.last_mut() {
        let Some((child, tail)) = children.split_first() else {
            open.pop();
            continue;
        };
        *children = tail;
        if !step() {
            return false;
        }
        match module.expr(child.expr) {
            Expr::BVar(index) => match bound.get_mut(index as usize) {
                Some(bound) if !*bound => *bound = true,
                _ => return false,
            },
            Expr::Ext(id) => {
                let pattern = module.ext(id);
                // A constructor is followed by subpatterns. The child of a
                // dot pattern is a term and binds no variable.
                if pattern.tag == PATTERN_CONSTRUCTOR {
                    open.push(&pattern.children[1..]);
                }
            }
            _ => return false,
        }
    }
    bound.into_iter().all(|bound| bound)
}

pub(crate) fn inspect(module: &Module) -> Findings {
    let mut kinds = Vec::with_capacity(module.exprs().len());
    // The last declaration that a term mentions, counted from 1.
    let mut lasts: Vec<usize> = Vec::with_capacity(module.exprs().len());
    for &expr in module.exprs() {
        kinds.push(kind(module, &kinds, expr));
        let last = |id: ExprId| lasts[id.index()];
        lasts.push(match expr {
            Expr::Const(name, _) => module.declaring(name).map_or(0, |id| id.index() + 1),
            Expr::App(left, right) => last(left).max(last(right)),
            Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => last(ty).max(last(body)),
            Expr::Ext(id) => {
                let children = module.ext(id).children.iter();
                children.map(|child| last(child.expr)).max().unwrap_or(0)
            }
            _ => 0,
        });
    }
    let is_set = |id| match Node::of(module, id) {
        Some(Node::Set(level)) => Node::of(module, level) == Some(Node::Zero),
        _ => false,
    };
    let is_term = |id: ExprId| matches!(kinds[id.index()], Kind::Term | Kind::Variable);
    let data = data::plain(module, is_set, BinderInfo::Implicit);
    let mut steps = 0;
    let mut fits = |number: usize, decl: &Decl| match decl {
        Decl::Ext(ext) => Function::read(ext).is_some_and(|function| {
            let ty = function.head.ty;
            is_term(ty)
                && lasts[ty.index()] < number
                && function.clauses.iter().all(|&clause| {
                    kinds[clause.index()] == Kind::Clause
                        && lasts[clause.index()].cmp(&number) != Ordering::Greater
                        && binds_all(module, clause, &mut steps)
                })
        }),
        Decl::Inductive(block) => {
            data[number - 1] || is_known_form(block) && decl.roots().iter().all(|&id| is_term(id))
        }
        // The manifest does not have the others.
        _ => true,
    };
    let malformed: Vec<NameId> = (1..)
        .zip(module.decls())
        .filter(|&(number, decl)| !fits(number, decl))
        .map(|(_, decl)| decl.name())
        .collect();
    Findings { malformed, data }
}

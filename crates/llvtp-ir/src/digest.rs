use std::fmt;
use std::str::FromStr;
use std::sync::Arc;

use sha2::{Digest as _, Sha256};

use crate::error::IrError;
use crate::layout::{self, Sink};
use crate::limits::{Limits, within};
use crate::module::Module;
use crate::term::{DeclId, Expr, ExprId, LevelId, NameId, StrId};

/// A SHA-256 digest. Its text form is `sha256:` followed by 64 hex digits.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Digest(pub [u8; 32]);

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("sha256:")?;
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl FromStr for Digest {
    type Err = IrError;

    fn from_str(text: &str) -> Result<Self, IrError> {
        let parse = || {
            let hex = text.strip_prefix("sha256:")?;
            let lower = |byte: u8| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte);
            if hex.len() != 64 || !hex.bytes().all(lower) {
                return None;
            }
            let mut out = [0; 32];
            for (byte, at) in out.iter_mut().zip((0..64).step_by(2)) {
                *byte = u8::from_str_radix(&hex[at..at + 2], 16).ok()?;
            }
            Some(Self(out))
        };
        let detail = || text.chars().take(80).collect();
        parse().ok_or_else(|| IrError::Invalid { what: "digest", detail: detail() })
    }
}

pub fn sha256(bytes: &[u8]) -> Digest {
    Digest(Sha256::digest(bytes).into())
}

/// What a digest is about. Part of every preimage, so that digests of
/// different kinds of things never coincide.
#[derive(Clone, Copy)]
#[repr(u8)]
enum Domain {
    Name = 1,
    Level = 2,
    ExprExact = 3,
    ExprSemantic = 4,
    DeclExact = 5,
    DeclSemantic = 6,
    Closure = 7,
    SemanticClosure = 8,
    Module = 9,
}

/// Preimages start with `LV`, the digest scheme version and the domain.
const PREFIX: [u8; 3] = [b'L', b'V', 1];

struct Tabled<'a> {
    module: &'a Module,
    names: &'a [Digest],
    levels: &'a [Digest],
    exprs: &'a [Digest],
}

struct Hasher<'a, const SEMANTIC: bool> {
    tables: Tabled<'a>,
    buffer: &'a mut Vec<u8>,
}

impl<const SEMANTIC: bool> Sink for Hasher<'_, SEMANTIC> {
    const SEMANTIC: bool = SEMANTIC;

    fn u8(&mut self, value: u8) {
        self.buffer.push(value);
    }
    fn u32(&mut self, value: u32) {
        self.buffer.extend_from_slice(&value.to_le_bytes());
    }
    fn u64(&mut self, value: u64) {
        self.buffer.extend_from_slice(&value.to_le_bytes());
    }
    fn bytes(&mut self, value: &[u8]) {
        self.buffer.extend_from_slice(value);
    }
    fn string(&mut self, id: StrId) {
        let string = self.tables.module.string(id);
        self.u64(string.len() as u64);
        self.bytes(string.as_bytes());
    }
    fn name(&mut self, id: NameId) {
        self.buffer.extend_from_slice(&self.tables.names[id.index()].0);
    }
    fn level(&mut self, id: LevelId) {
        self.buffer.extend_from_slice(&self.tables.levels[id.index()].0);
    }
    fn expr(&mut self, id: ExprId) {
        self.buffer.extend_from_slice(&self.tables.exprs[id.index()].0);
    }
}

fn begin(buffer: &mut Vec<u8>, domain: Domain) {
    buffer.clear();
    buffer.extend_from_slice(&PREFIX);
    buffer.push(domain as u8);
}

/// The digests of one declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeclDigests {
    /// The declaration itself, with constants referred to by name.
    pub exact: Digest,
    /// Like `exact`, without binder names, binder info, hints and grouping.
    pub semantic: Digest,
    /// `exact`, together with everything the declaration depends on.
    pub closure: Digest,
    /// `semantic`, together with everything the declaration depends on. Two
    /// constants with equal semantic closures mean the same thing.
    pub semantic_closure: Digest,
}

/// Content digests and dependencies of a module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleDigests {
    decls: Vec<DeclDigests>,
    deps: Vec<Box<[DeclId]>>,
    axioms: Vec<Arc<[DeclId]>>,
    module: Digest,
}

impl ModuleDigests {
    pub fn compute(module: &Module, limits: &Limits) -> Result<Self, IrError> {
        let (names, levels) = symbol_digests(module);
        let (exact, semantic, deps) = std::thread::scope(|scope| {
            let exact = scope.spawn(|| decl_digests::<false>(module, &names, &levels));
            let semantic = scope.spawn(|| decl_digests::<true>(module, &names, &levels));
            let deps = dependencies(module, limits);
            let join = "digest computation does not panic";
            (exact.join().expect(join), semantic.join().expect(join), deps)
        });
        let deps = deps?;
        let closure = closures(Domain::Closure, module, &names, &exact, &deps);
        let semantic_closure = closures(Domain::SemanticClosure, module, &names, &semantic, &deps);
        let axioms = axiom_sets(module, &deps, limits)?;

        let mut buffer = Vec::new();
        begin(&mut buffer, Domain::Module);
        let theory = &module.meta.theory;
        buffer.extend_from_slice(&(theory.len() as u64).to_le_bytes());
        buffer.extend_from_slice(theory.as_bytes());
        buffer.extend_from_slice(&module.meta.theory_revision.to_le_bytes());
        buffer.extend_from_slice(&layout::len32(closure.len()).to_le_bytes());
        closure.iter().for_each(|digest| buffer.extend_from_slice(&digest.0));

        let decls = (0..closure.len())
            .map(|at| DeclDigests {
                exact: exact[at],
                semantic: semantic[at],
                closure: closure[at],
                semantic_closure: semantic_closure[at],
            })
            .collect();
        Ok(Self { decls, deps, axioms, module: sha256(&buffer) })
    }

    pub fn decl(&self, id: DeclId) -> &DeclDigests {
        &self.decls[id.index()]
    }

    /// The declarations that `id` mentions directly, in module order. A
    /// recursive declaration is not listed as depending on itself.
    pub fn deps(&self, id: DeclId) -> &[DeclId] {
        &self.deps[id.index()]
    }

    /// The axioms that `id` depends on, directly or not. An axiom depends on
    /// itself.
    pub fn axioms(&self, id: DeclId) -> &[DeclId] {
        &self.axioms[id.index()]
    }

    /// Digest of the theory, its revision and all declarations in order. It
    /// does not cover the producer fields.
    pub fn module(&self) -> Digest {
        self.module
    }
}

fn symbol_digests(module: &Module) -> (Vec<Digest>, Vec<Digest>) {
    let mut buffer = Vec::new();
    let mut names = Vec::with_capacity(module.names().len());
    for (at, &name) in module.names().iter().enumerate() {
        begin(&mut buffer, Domain::Name);
        if at > 0 {
            let tables = Tabled { module, names: &names, levels: &[], exprs: &[] };
            layout::name(&mut Hasher::<false> { tables, buffer: &mut buffer }, name);
        }
        names.push(sha256(&buffer));
    }
    let mut levels = Vec::with_capacity(module.levels().len());
    for (at, &level) in module.levels().iter().enumerate() {
        begin(&mut buffer, Domain::Level);
        if at > 0 {
            let tables = Tabled { module, names: &names, levels: &levels, exprs: &[] };
            layout::level(&mut Hasher::<false> { tables, buffer: &mut buffer }, level);
        }
        levels.push(sha256(&buffer));
    }
    (names, levels)
}

fn decl_digests<const SEMANTIC: bool>(
    module: &Module,
    names: &[Digest],
    levels: &[Digest],
) -> Vec<Digest> {
    let (expr_domain, decl_domain) = if SEMANTIC {
        (Domain::ExprSemantic, Domain::DeclSemantic)
    } else {
        (Domain::ExprExact, Domain::DeclExact)
    };
    let mut buffer = Vec::new();
    let mut exprs = Vec::with_capacity(module.exprs().len());
    for &expr in module.exprs() {
        begin(&mut buffer, expr_domain);
        let tables = Tabled { module, names, levels, exprs: &exprs };
        layout::expr(&mut Hasher::<SEMANTIC> { tables, buffer: &mut buffer }, &module.tables, expr);
        exprs.push(sha256(&buffer));
    }
    (module.decls().iter())
        .map(|decl| {
            begin(&mut buffer, decl_domain);
            let tables = Tabled { module, names, levels, exprs: &exprs };
            layout::decl(&mut Hasher::<SEMANTIC> { tables, buffer: &mut buffer }, decl);
            sha256(&buffer)
        })
        .collect()
}

fn dependencies(module: &Module, limits: &Limits) -> Result<Vec<Box<[DeclId]>>, IrError> {
    let mut work = 0u64;
    let mut seen = vec![u32::MAX; module.exprs().len()];
    let mut stack = Vec::new();
    let mut all = Vec::with_capacity(module.decls().len());
    for id in module.decl_ids() {
        let mut deps = Vec::new();
        stack.extend(module.decl(id).roots());
        while let Some(expr) = stack.pop() {
            if std::mem::replace(&mut seen[expr.index()], id.0) == id.0 {
                continue;
            }
            work += 1;
            let expr = module.expr(expr);
            if let Expr::Const(name, _) | Expr::Proj { type_name: name, .. } = expr {
                let dep = module.constants[&name];
                if dep != id {
                    deps.push(dep);
                }
            }
            module.tables.for_each_child(expr, |child| {
                if seen[child.index()] != id.0 {
                    stack.push(child);
                }
            });
        }
        within("closure work", work, limits.closure_work)?;
        deps.sort_unstable();
        deps.dedup();
        all.push(deps.into_boxed_slice());
    }
    Ok(all)
}

/// A closure digest covers the declaration and, for each direct dependency,
/// its name and closure digest, sorted by name digest.
fn closures(
    domain: Domain,
    module: &Module,
    names: &[Digest],
    own: &[Digest],
    deps: &[Box<[DeclId]>],
) -> Vec<Digest> {
    let mut out: Vec<Digest> = Vec::with_capacity(own.len());
    let mut buffer = Vec::new();
    for (own, deps) in own.iter().zip(deps) {
        let mut entries: Vec<(Digest, Digest)> = (deps.iter())
            .map(|dep| (names[module.decl(*dep).name().index()], out[dep.index()]))
            .collect();
        entries.sort_unstable();
        begin(&mut buffer, domain);
        buffer.extend_from_slice(&own.0);
        buffer.extend_from_slice(&layout::len32(entries.len()).to_le_bytes());
        for (name, closure) in entries {
            buffer.extend_from_slice(&name.0);
            buffer.extend_from_slice(&closure.0);
        }
        out.push(sha256(&buffer));
    }
    out
}

fn axiom_sets(
    module: &Module,
    deps: &[Box<[DeclId]>],
    limits: &Limits,
) -> Result<Vec<Arc<[DeclId]>>, IrError> {
    let empty: Arc<[DeclId]> = Arc::new([]);
    let mut work = 0u64;
    let mut out: Vec<Arc<[DeclId]>> = Vec::with_capacity(deps.len());
    for (id, deps) in module.decl_ids().zip(deps) {
        let mut set = Arc::clone(&empty);
        for dep in deps {
            let other = &out[dep.index()];
            if Arc::ptr_eq(&set, other) || other.is_empty() {
                continue;
            }
            work += (set.len() + other.len()) as u64;
            if other.iter().all(|axiom| set.binary_search(axiom).is_ok()) {
                continue;
            }
            let mut union = [&set[..], &other[..]].concat();
            union.sort_unstable();
            union.dedup();
            // Reuse the dependency's set when it already is the union.
            set = if union.len() == other.len() { Arc::clone(other) } else { union.into() };
        }
        within("closure work", work, limits.closure_work)?;
        if matches!(module.decl(id), crate::Decl::Axiom { .. }) {
            // Dependencies come first, so `id` is the largest element.
            set = [&set[..], &[id]].concat().into();
        }
        out.push(set);
    }
    Ok(out)
}

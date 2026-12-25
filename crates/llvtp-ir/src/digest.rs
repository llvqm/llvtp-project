use std::fmt;
use std::str::FromStr;

use sha2::{Digest as _, Sha256};

use crate::decl::Decl;
use crate::error::IrError;
use crate::layout::{self, Sink};
use crate::limits::{Limits, within, work_within};
use crate::module::{Module, name_lengths};
use crate::term::{DeclId, Expr, ExprId, ImportId, LevelId, Name, NameId, StrId};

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

impl Digest {
    /// Digest of the anonymous name, the root of all others.
    pub fn anonymous() -> Self {
        let mut buffer = Vec::new();
        begin(&mut buffer, Domain::Name);
        sha256(&buffer)
    }

    /// Digest of the name with prefix `self` and a string as last component.
    pub fn child(self, part: &str) -> Self {
        let mut buffer = self.name_with(layout::tag::NAME_STR);
        buffer.extend_from_slice(&(part.len() as u64).to_le_bytes());
        buffer.extend_from_slice(part.as_bytes());
        sha256(&buffer)
    }

    /// Digest of the name with prefix `self` and a number as last component.
    pub fn numbered_child(self, part: u64) -> Self {
        let mut buffer = self.name_with(layout::tag::NAME_NUM);
        buffer.extend_from_slice(&part.to_le_bytes());
        sha256(&buffer)
    }

    fn name_with(self, tag: u8) -> Vec<u8> {
        let mut buffer = Vec::with_capacity(96);
        begin(&mut buffer, Domain::Name);
        buffer.push(tag);
        buffer.extend_from_slice(&self.0);
        buffer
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
    Statement = 10,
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
    /// declarations with equal semantic closures mean the same thing. Constants of
    /// one inductive block share it, so it takes the name as well to identify a
    /// constant. Constants that literals stand for are not dependencies.
    pub semantic_closure: Digest,
}

/// Something a declaration mentions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Dep {
    Local(DeclId),
    Import(ImportId),
}

/// Content digests and dependencies of a module.
///
/// For a module with imports they rest on the digests it states for them, and
/// mean something only once [`crate::Library::link`] has confirmed those.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleDigests {
    names: Vec<Digest>,
    decls: Vec<DeclDigests>,
    interfaces: Vec<Digest>,
    deps: Dependencies,
    module: Digest,
    /// What it took to compute them; see [`Limits::extra_work`].
    pub(crate) work: u64,
    /// Bytes of the names of all axioms as they are shown.
    pub(crate) axiom_names: u64,
}

impl ModuleDigests {
    pub fn compute(module: &Module, limits: &Limits) -> Result<Self, IrError> {
        let (lengths, bytes) = name_lengths(&module.tables)?;
        // To hash a byte of a name takes less time than to visit a term.
        work_within(bytes, module.entries(), limits)?;
        let axioms = module.decls().iter().filter(|decl| matches!(decl, Decl::Axiom { .. }));
        let axiom_names = axioms.map(|decl| u64::from(lengths[decl.name().index()])).sum();
        drop(lengths);
        let (names, levels) = symbol_digests(module);
        let (exact, semantic, deps) = std::thread::scope(|scope| {
            let exact = scope.spawn(|| decl_digests::<false>(module, &names, &levels).0);
            let semantic = scope.spawn(|| decl_digests::<true>(module, &names, &levels));
            let deps = dependencies(module, bytes, limits);
            let join = "digest computation does not panic";
            (exact.join().expect(join), semantic.join().expect(join), deps)
        });
        let ((semantic, interfaces), (deps, work)) = (semantic, deps?);
        let closure = closures(Domain::Closure, module, &names, &exact, &deps);
        let semantic_closure = closures(Domain::SemanticClosure, module, &names, &semantic, &deps);
        let meta = &module.meta;
        let digest = declarations_digest(&meta.theory, meta.theory_revision, closure.iter());
        let decls = (0..closure.len())
            .map(|at| DeclDigests {
                exact: exact[at],
                semantic: semantic[at],
                closure: closure[at],
                semantic_closure: semantic_closure[at],
            })
            .collect();
        Ok(Self { names, decls, interfaces, deps, module: digest, work, axiom_names })
    }

    pub fn decl(&self, id: DeclId) -> &DeclDigests {
        &self.decls[id.index()]
    }

    pub fn name(&self, id: NameId) -> &Digest {
        &self.names[id.index()]
    }

    /// What other declarations can rely on: the statement of a theorem, and all
    /// of any other declaration, as in the `semantic` digest. If two libraries
    /// agree on this for a declaration and everything before it, either one's
    /// can stand in for the other's.
    pub fn interface(&self, id: DeclId) -> &Digest {
        &self.interfaces[id.index()]
    }

    /// The declarations that `id` mentions directly, sorted. A recursive
    /// declaration is not listed as depending on itself.
    pub fn deps(&self, id: DeclId) -> &[Dep] {
        &self.deps[id.index()]
    }

    /// Digest of the theory, its revision and all declarations in order. It
    /// does not cover the producer fields.
    pub fn module(&self) -> Digest {
        self.module
    }
}

/// See [`ModuleDigests::module`].
pub(crate) fn declarations_digest<'a>(
    theory: &str,
    revision: u32,
    closures: impl ExactSizeIterator<Item = &'a Digest>,
) -> Digest {
    let mut buffer = Vec::with_capacity(64 + 32 * closures.len());
    begin(&mut buffer, Domain::Module);
    buffer.extend_from_slice(&(theory.len() as u64).to_le_bytes());
    buffer.extend_from_slice(theory.as_bytes());
    buffer.extend_from_slice(&revision.to_le_bytes());
    buffer.extend_from_slice(&layout::len32(closures.len()).to_le_bytes());
    closures.for_each(|digest| buffer.extend_from_slice(&digest.0));
    sha256(&buffer)
}

fn symbol_digests(module: &Module) -> (Vec<Digest>, Vec<Digest>) {
    let mut buffer = Vec::new();
    let mut names: Vec<Digest> = Vec::with_capacity(module.names().len());
    for &name in module.names() {
        names.push(match name {
            Name::Anonymous => Digest::anonymous(),
            Name::Str(prefix, part) => names[prefix.index()].child(module.string(part)),
            Name::Num(prefix, part) => names[prefix.index()].numbered_child(part),
        });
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

/// Returns digests of the declarations and of their interfaces. The latter are
/// meaningful only if `SEMANTIC`.
fn decl_digests<const SEMANTIC: bool>(
    module: &Module,
    names: &[Digest],
    levels: &[Digest],
) -> (Vec<Digest>, Vec<Digest>) {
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
    let mut digest = |domain: Domain, decl: &Decl| {
        begin(&mut buffer, domain);
        let tables = Tabled { module, names, levels, exprs: &exprs };
        layout::decl(&mut Hasher::<SEMANTIC> { tables, buffer: &mut buffer }, decl);
        sha256(&buffer)
    };
    (module.decls().iter())
        .map(|decl| {
            let own = digest(decl_domain, decl);
            let interface = match decl {
                // The statement takes the place of the proof.
                Decl::Theorem { head, .. } if SEMANTIC => {
                    let (head, value) = (head.clone(), head.ty);
                    let statement = Decl::Theorem { head, value, all: Box::new([]) };
                    digest(Domain::Statement, &statement)
                }
                _ => own,
            };
            (own, interface)
        })
        .unzip()
}

/// For every term, one that mentions the same constants and that is no larger, or
/// nothing if there are none. Most terms only wrap another one in this sense, so
/// fewer have to be visited.
fn cores(module: &Module) -> Vec<Option<ExprId>> {
    let mut cores: Vec<Option<ExprId>> = Vec::with_capacity(module.exprs().len());
    for (at, &expr) in (0..).zip(module.exprs()) {
        let own = matches!(expr, Expr::Const(..) | Expr::Proj { .. });
        let mut core = own.then_some(ExprId(at));
        module.tables.for_each_child(expr, |child| {
            core = match (core, cores[child.index()]) {
                (None, other) | (other, None) => other,
                (Some(core), Some(other)) if core == other => Some(core),
                _ => Some(ExprId(at)),
            };
        });
        cores.push(core);
    }
    cores
}

/// Each dependency is sorted and hashed twice, which takes about as long as this
/// many visits to a term.
const DEP_WORK: u64 = 32;

/// What each declaration mentions directly.
type Dependencies = Vec<Box<[Dep]>>;

/// The dependencies of each declaration, and the work so far.
fn dependencies(
    module: &Module,
    mut work: u64,
    limits: &Limits,
) -> Result<(Dependencies, u64), IrError> {
    let mut memory = module.memory();
    let cores = cores(module);
    let mut seen = vec![u32::MAX; module.exprs().len()];
    let mut stack = Vec::new();
    let mut all = Vec::with_capacity(module.decls().len());
    for id in module.decl_ids() {
        let mut deps = Vec::new();
        stack.extend(module.decl(id).roots().into_iter().filter_map(|root| cores[root.index()]));
        while let Some(expr) = stack.pop() {
            if std::mem::replace(&mut seen[expr.index()], id.0) == id.0 {
                continue;
            }
            work += 1;
            let expr = module.expr(expr);
            if let Expr::Const(name, _) | Expr::Proj { type_name: name, .. } = expr {
                match module.constants.get(&name) {
                    Some(&dep) if dep == id => {}
                    Some(&dep) => deps.push(Dep::Local(dep)),
                    None => deps.push(Dep::Import(module.imported[&name])),
                }
            }
            module.tables.for_each_child(expr, |child| {
                work += 1;
                if let Some(child) = cores[child.index()]
                    && seen[child.index()] != id.0
                {
                    stack.push(child);
                }
            });
        }
        deps.sort_unstable();
        deps.dedup();
        work += deps.len() as u64 * DEP_WORK;
        memory += size_of_val(&deps[..]) as u64;
        work_within(work, module.entries(), limits)?;
        within("memory", memory, limits.memory)?;
        all.push(deps.into_boxed_slice());
    }
    Ok((all, work))
}

/// A closure digest covers the declaration and, for each direct dependency,
/// its name and closure digest, sorted by name digest.
fn closures(
    domain: Domain,
    module: &Module,
    names: &[Digest],
    own: &[Digest],
    deps: &[Box<[Dep]>],
) -> Vec<Digest> {
    let semantic = matches!(domain, Domain::SemanticClosure);
    let mut out: Vec<Digest> = Vec::with_capacity(own.len());
    let mut buffer = Vec::new();
    for (own, deps) in own.iter().zip(deps) {
        let mut entries: Vec<(Digest, Digest)> = (deps.iter())
            .map(|dep| match *dep {
                Dep::Local(dep) => (names[module.decl(dep).name().index()], out[dep.index()]),
                Dep::Import(dep) => {
                    let key = &module.import(dep).key;
                    (key.name, if semantic { key.semantic_closure } else { key.closure })
                }
            })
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

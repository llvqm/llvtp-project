use std::collections::HashMap;
use std::sync::Arc;

use crate::decl::{
    Constructor, Decl, ExtDecl, Head, InductiveBlock, InductiveType, Recursor, RecursorRule,
};
use crate::digest::Digest;
use crate::error::IrError;
use crate::layout::len32;
use crate::limits::{Limits, module_memory, within};
use crate::module::{DeclKey, Import, Meta, Module, Tables, display_name};
use crate::term::{
    DeclId, Expr, ExprId, ExtChild, ExtId, ExtNode, ImportId, Level, LevelId, LevelsId, Name,
    NameId, StrId,
};

/// Builds a [`Module`]. Equal nodes are shared, references can only point
/// backwards, and declarations must be closed and in dependency order.
///
/// Identifiers are only meaningful for the builder that returned them, and
/// [`finish`](Self::finish) renumbers everything.
#[derive(Debug)]
pub struct ModuleBuilder {
    limits: Limits,
    tables: Tables,
    string_bytes: u64,
    string_ids: HashMap<Arc<str>, StrId>,
    name_ids: HashMap<Name, NameId>,
    level_ids: HashMap<Level, LevelId>,
    level_list_ids: HashMap<Arc<[LevelId]>, LevelsId>,
    ext_ids: HashMap<Arc<ExtNode>, ExtId>,
    expr_ids: HashMap<Expr, ExprId>,
    /// For each term, one more than its largest unbound variable, or zero.
    loose: Vec<u32>,
    /// Terms whose constants are all known to be declared.
    resolved: Vec<bool>,
    decls: Vec<Decl>,
    constants: HashMap<NameId, DeclId>,
    imports: Vec<(DeclKey, Vec<NameId>)>,
    import_ids: HashMap<Digest, ImportId>,
    imported: HashMap<NameId, ImportId>,
}

/// Whether a natural number literal is written the one permitted way: decimal
/// digits without leading zeros.
pub fn is_numeral(text: &str) -> bool {
    !text.is_empty()
        && text.bytes().all(|byte| byte.is_ascii_digit())
        && (text.len() == 1 || !text.starts_with('0'))
}

fn known(what: &'static str, id: u32, len: usize) -> Result<(), IrError> {
    if (id as usize) < len { Ok(()) } else { Err(IrError::BadReference { what, id }) }
}

impl ModuleBuilder {
    pub fn new(limits: Limits) -> Self {
        let mut tables = Tables::default();
        tables.names.push(Name::Anonymous);
        tables.levels.push(Level::Zero);
        Self {
            limits,
            tables,
            string_bytes: 0,
            string_ids: HashMap::new(),
            name_ids: HashMap::from([(Name::Anonymous, NameId::ANONYMOUS)]),
            level_ids: HashMap::from([(Level::Zero, LevelId::ZERO)]),
            level_list_ids: HashMap::new(),
            ext_ids: HashMap::new(),
            expr_ids: HashMap::new(),
            loose: Vec::new(),
            resolved: Vec::new(),
            decls: Vec::new(),
            constants: HashMap::new(),
            imports: Vec::new(),
            import_ids: HashMap::new(),
            imported: HashMap::new(),
        }
    }

    /// Whether nothing has been declared.
    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    /// Number of different terms so far.
    pub fn term_count(&self) -> usize {
        self.tables.exprs.len()
    }

    /// Approximate memory needed to finish the module and compute its digests.
    pub fn memory(&self) -> u64 {
        let tables = &self.tables;
        let symbols = tables.strings.len() + tables.names.len() + tables.levels.len();
        let decls = self.constants.len() + self.imports.len();
        let [terms, symbols, decls] =
            [tables.exprs.len(), symbols, decls].map(|count| count as u64);
        module_memory(terms, symbols, decls, self.string_bytes)
    }

    pub fn limits(&self) -> &Limits {
        &self.limits
    }

    fn string_ok(&self, id: StrId) -> Result<(), IrError> {
        known("string", id.0, self.tables.strings.len())
    }

    fn name_ok(&self, id: NameId) -> Result<(), IrError> {
        known("name", id.0, self.tables.names.len())
    }

    fn level_ok(&self, id: LevelId) -> Result<(), IrError> {
        known("level", id.0, self.tables.levels.len())
    }

    fn expr_ok(&self, id: ExprId) -> Result<(), IrError> {
        known("term", id.0, self.tables.exprs.len())
    }

    fn list_ok(&self, len: usize) -> Result<(), IrError> {
        within("list length", len as u64, self.limits.list_len.into())
    }

    pub fn string(&mut self, value: &str) -> Result<StrId, IrError> {
        if let Some(&id) = self.string_ids.get(value) {
            return Ok(id);
        }
        within("strings", self.tables.strings.len() as u64 + 1, self.limits.symbols.into())?;
        self.string_bytes += value.len() as u64;
        within("string bytes", self.string_bytes, self.limits.string_bytes)?;
        let shared: Arc<str> = value.into();
        let id = StrId(len32(self.tables.strings.len()));
        self.tables.strings.push(Arc::clone(&shared));
        self.string_ids.insert(shared, id);
        Ok(id)
    }

    pub fn name(&mut self, name: Name) -> Result<NameId, IrError> {
        match name {
            Name::Anonymous => {}
            Name::Str(prefix, string) => {
                self.name_ok(prefix)?;
                self.string_ok(string)?;
            }
            Name::Num(prefix, _) => self.name_ok(prefix)?,
        }
        if let Some(&id) = self.name_ids.get(&name) {
            return Ok(id);
        }
        within("names", self.tables.names.len() as u64 + 1, self.limits.symbols.into())?;
        let id = NameId(len32(self.tables.names.len()));
        self.tables.names.push(name);
        self.name_ids.insert(name, id);
        Ok(id)
    }

    pub fn level(&mut self, level: Level) -> Result<LevelId, IrError> {
        match level {
            Level::Zero => {}
            Level::Succ(of) => self.level_ok(of)?,
            Level::Max(left, right) | Level::IMax(left, right) => {
                self.level_ok(left)?;
                self.level_ok(right)?;
            }
            Level::Param(name) => self.name_ok(name)?,
        }
        if let Some(&id) = self.level_ids.get(&level) {
            return Ok(id);
        }
        within("levels", self.tables.levels.len() as u64 + 1, self.limits.symbols.into())?;
        let id = LevelId(len32(self.tables.levels.len()));
        self.tables.levels.push(level);
        self.level_ids.insert(level, id);
        Ok(id)
    }

    pub fn levels(&mut self, levels: &[LevelId]) -> Result<LevelsId, IrError> {
        self.list_ok(levels.len())?;
        levels.iter().try_for_each(|&level| self.level_ok(level))?;
        if let Some(&id) = self.level_list_ids.get(levels) {
            return Ok(id);
        }
        within("lists", self.tables.level_lists.len() as u64 + 1, self.limits.symbols.into())?;
        let shared: Arc<[LevelId]> = levels.into();
        let id = LevelsId(len32(self.tables.level_lists.len()));
        self.tables.level_lists.push(Arc::clone(&shared));
        self.level_list_ids.insert(shared, id);
        Ok(id)
    }

    /// Adds an extension term.
    pub fn ext(&mut self, node: ExtNode) -> Result<ExprId, IrError> {
        self.list_ok(node.children.len())?;
        self.list_ok(node.payload.len())?;
        node.children.iter().try_for_each(|child| self.expr_ok(child.expr))?;
        let next = ExtId(len32(self.tables.exts.len()));
        let id = match self.ext_ids.get(&node) {
            Some(&id) => id,
            None => {
                within("terms", u64::from(next.0) + 1, self.limits.exprs.into())?;
                let shared = Arc::new(node);
                self.tables.exts.push(Arc::clone(&shared));
                self.ext_ids.insert(shared, next);
                next
            }
        };
        self.expr(Expr::Ext(id))
    }

    /// A term that was made before.
    pub fn get(&self, id: ExprId) -> Expr {
        self.tables.exprs[id.index()]
    }

    pub fn expr(&mut self, expr: Expr) -> Result<ExprId, IrError> {
        let loose = self.loose_after(expr)?;
        if let Some(&id) = self.expr_ids.get(&expr) {
            return Ok(id);
        }
        within("terms", self.tables.exprs.len() as u64 + 1, self.limits.exprs.into())?;
        let id = ExprId(len32(self.tables.exprs.len()));
        self.tables.exprs.push(expr);
        self.loose.push(loose);
        self.resolved.push(false);
        self.expr_ids.insert(expr, id);
        Ok(id)
    }

    /// Validates a node's references and computes its unbound variables.
    fn loose_after(&self, expr: Expr) -> Result<u32, IrError> {
        let loose = |id: ExprId| {
            self.expr_ok(id)?;
            Ok::<u32, IrError>(self.loose[id.index()])
        };
        Ok(match expr {
            Expr::BVar(index) => index.checked_add(1).ok_or_else(|| IrError::Invalid {
                what: "variable index",
                detail: index.to_string(),
            })?,
            Expr::Sort(level) => {
                self.level_ok(level)?;
                0
            }
            Expr::Const(name, levels) => {
                self.name_ok(name)?;
                known("level list", levels.0, self.tables.level_lists.len())?;
                0
            }
            Expr::App(function, argument) => loose(function)?.max(loose(argument)?),
            Expr::Lam { name, ty, body, .. } | Expr::Pi { name, ty, body, .. } => {
                self.name_ok(name)?;
                loose(ty)?.max(loose(body)?.saturating_sub(1))
            }
            Expr::Let { name, ty, value, body, .. } => {
                self.name_ok(name)?;
                loose(ty)?.max(loose(value)?).max(loose(body)?.saturating_sub(1))
            }
            Expr::NatLit(digits) => {
                self.string_ok(digits)?;
                let text = &self.tables.strings[digits.index()];
                if !is_numeral(text) {
                    let detail = text.chars().take(40).collect();
                    return Err(IrError::Invalid { what: "numeral", detail });
                }
                0
            }
            Expr::StrLit(string) => {
                self.string_ok(string)?;
                0
            }
            Expr::Proj { type_name, value, .. } => {
                self.name_ok(type_name)?;
                loose(value)?
            }
            Expr::Ext(ext) => {
                known("extension node", ext.0, self.tables.exts.len())?;
                let mut most = 0;
                for child in &self.tables.exts[ext.index()].children {
                    most = most.max(loose(child.expr)?.saturating_sub(child.binders));
                }
                most
            }
        })
    }

    fn display(&self, name: NameId) -> String {
        display_name(&self.tables, name)
    }

    /// Whether a constant has been declared or imported.
    pub fn knows(&self, constant: NameId) -> bool {
        self.constants.contains_key(&constant) || self.imported.contains_key(&constant)
    }

    /// Makes a constant of another module's declaration available. Imports
    /// that no term mentions are left out of the finished module.
    pub fn import(&mut self, constant: NameId, from: &DeclKey) -> Result<(), IrError> {
        self.name_ok(constant)?;
        let next = ImportId(len32(self.imports.len()));
        let id = *self.import_ids.entry(from.name).or_insert(next);
        if id == next {
            within("imports", u64::from(next.0) + 1, self.limits.decls.into())?;
            self.imports.push((*from, Vec::new()));
        }
        if self.imports[id.index()].0 != *from {
            return Err(IrError::ImportMismatch { constant: self.display(constant) });
        }
        if constant == NameId::ANONYMOUS || self.knows(constant) {
            return Err(IrError::DuplicateConstant { constant: self.display(constant) });
        }
        self.imported.insert(constant, id);
        self.imports[id.index()].1.push(constant);
        Ok(())
    }

    /// Adds a declaration. On failure the builder is as before.
    pub fn add_decl(&mut self, decl: Decl) -> Result<DeclId, IrError> {
        self.check_shape(&decl)?;
        let id = DeclId(len32(self.decls.len()));
        let introduced: Vec<NameId> = decl.heads().iter().map(|head| head.name).collect();
        within(
            "declared constants",
            (self.constants.len() + introduced.len()) as u64,
            self.limits.decls.into(),
        )?;
        let mut seen = Vec::new();
        if let Err(error) = self.declare(&decl, id, &introduced, &mut seen) {
            for term in seen {
                self.resolved[term.index()] = false;
            }
            for name in introduced {
                if self.constants.get(&name) == Some(&id) {
                    self.constants.remove(&name);
                }
            }
            return Err(error);
        }
        self.decls.push(decl);
        Ok(id)
    }

    /// Enters the constants of a declaration and looks for those it mentions.
    /// `seen` gets the terms that no declaration before has mentioned.
    fn declare(
        &mut self,
        decl: &Decl,
        id: DeclId,
        introduced: &[NameId],
        seen: &mut Vec<ExprId>,
    ) -> Result<(), IrError> {
        // Constants of this declaration must resolve while its own terms are
        // checked only if the declaration may be recursive.
        let recursive = decl.may_be_recursive();
        if !recursive {
            self.resolve(decl, seen)?;
        }
        for &name in introduced {
            if self.knows(name) {
                return Err(IrError::DuplicateConstant { constant: self.display(name) });
            }
            self.constants.insert(name, id);
        }
        if recursive {
            self.resolve(decl, seen)?;
        }
        Ok(())
    }

    /// Checks references, closedness and list lengths.
    fn check_shape(&self, decl: &Decl) -> Result<(), IrError> {
        let invalid = |detail: &str| {
            let what = "declaration";
            Err(IrError::Invalid { what, detail: format!("{detail} in {}", decl.kind()) })
        };
        let names_ok = |names: &[NameId]| {
            self.list_ok(names.len())?;
            names.iter().try_for_each(|&name| self.name_ok(name))
        };
        for head in decl.heads() {
            names_ok(&head.level_params)?;
            self.name_ok(head.name)?;
            if head.name == NameId::ANONYMOUS {
                return invalid("anonymous constant");
            }
            let mut params = head.level_params.to_vec();
            params.sort_unstable();
            params.dedup();
            if params.len() != head.level_params.len() {
                return invalid("repeated universe parameter");
            }
        }
        for root in decl.roots() {
            self.expr_ok(root)?;
            if self.loose[root.index()] != 0 {
                return Err(IrError::OpenTerm { decl: self.display(decl.name()) });
            }
        }
        match decl {
            Decl::Axiom { .. } | Decl::Quot { .. } => {}
            Decl::Definition { all, .. } | Decl::Theorem { all, .. } | Decl::Opaque { all, .. } => {
                names_ok(all)?
            }
            Decl::Ext(ext) => {
                self.list_ok(ext.exprs.len())?;
                self.list_ok(ext.payload.len())?;
            }
            Decl::Inductive(block) => {
                if block.types.is_empty() {
                    return invalid("no type");
                }
                self.list_ok(block.types.len())?;
                self.list_ok(block.ctors.len())?;
                self.list_ok(block.recursors.len())?;
                for ty in &block.types {
                    names_ok(&ty.all)?;
                    names_ok(&ty.ctors)?;
                }
                for ctor in &block.ctors {
                    self.name_ok(ctor.inductive)?;
                }
                for rec in &block.recursors {
                    names_ok(&rec.all)?;
                    self.list_ok(rec.rules.len())?;
                    rec.rules.iter().try_for_each(|rule| self.name_ok(rule.ctor))?;
                }
                // The constructor lists and the constructors must agree.
                let listed = (block.types.iter())
                    .flat_map(|ty| ty.ctors.iter().map(|&ctor| (ty.head.name, ctor)));
                let given = block.ctors.iter().map(|ctor| (ctor.inductive, ctor.head.name));
                if !listed.eq(given) {
                    return invalid("inconsistent constructors");
                }
            }
        }
        Ok(())
    }

    /// Checks that every constant a declaration mentions has been declared or
    /// imported.
    /// Terms seen by an earlier declaration need no second look, because
    /// declarations are only ever added.
    fn resolve(&mut self, decl: &Decl, seen: &mut Vec<ExprId>) -> Result<(), IrError> {
        let mut stack = decl.roots();
        while let Some(id) = stack.pop() {
            if std::mem::replace(&mut self.resolved[id.index()], true) {
                continue;
            }
            seen.push(id);
            let expr = self.tables.exprs[id.index()];
            if let Expr::Const(name, _) | Expr::Proj { type_name: name, .. } = expr
                && !self.knows(name)
            {
                return Err(IrError::UnknownConstant {
                    decl: self.display(decl.name()),
                    constant: self.display(name),
                });
            }
            self.tables.for_each_child(expr, |child| stack.push(child));
        }
        Ok(())
    }

    /// One more than the largest unbound variable of a term, or zero.
    pub(crate) fn loose(&self, term: ExprId) -> Result<u32, IrError> {
        self.expr_ok(term)?;
        Ok(self.loose[term.index()])
    }

    pub(crate) fn into_tables(self) -> Tables {
        self.tables
    }

    /// Finishes the module, dropping unused nodes and renumbering the rest
    /// into canonical order.
    pub fn finish(self, meta: Meta) -> Module {
        self.finish_canonical(meta).0
    }

    /// Like [`finish`](Self::finish), and also reports whether the tables
    /// already were in canonical order.
    pub(crate) fn finish_canonical(self, meta: Meta) -> (Module, bool) {
        let Self { tables, decls, imports, imported, .. } = {
            let mut used_up = self;
            // The canonical tables need the memory.
            used_up.string_ids = HashMap::new();
            used_up.name_ids = HashMap::new();
            used_up.expr_ids = HashMap::new();
            used_up.loose = Vec::new();
            used_up
        };
        let mut canon = Canonicalizer::new(&tables);
        let decls: Vec<Decl> = decls.iter().map(|decl| canon.decl(decl)).collect();
        let (imports, in_order) = canon.imports(&imports, &imported);
        let unchanged = canon.is_identity() && in_order;
        let tables = canon.new;
        let mut constants = HashMap::with_capacity(decls.len());
        for (id, decl) in decls.iter().enumerate() {
            for head in decl.heads() {
                constants.insert(head.name, DeclId(len32(id)));
            }
        }
        let mut imported = HashMap::new();
        for (id, import) in imports.iter().enumerate() {
            imported.extend(import.constants.iter().map(|&name| (name, ImportId(len32(id)))));
        }
        (Module { meta, tables, decls, constants, imports, imported }, unchanged)
    }
}

impl Tables {
    pub(crate) fn for_each_child(&self, expr: Expr, mut visit: impl FnMut(ExprId)) {
        match expr {
            Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::NatLit(_) | Expr::StrLit(_) => {
            }
            Expr::App(function, argument) => {
                visit(function);
                visit(argument);
            }
            Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => {
                visit(ty);
                visit(body);
            }
            Expr::Let { ty, value, body, .. } => {
                visit(ty);
                visit(value);
                visit(body);
            }
            Expr::Proj { value, .. } => visit(value),
            Expr::Ext(ext) => {
                self.exts[ext.index()].children.iter().for_each(|child| visit(child.expr));
            }
        }
    }
}

const UNSEEN: u32 = u32::MAX;

/// Renumbers tables by first occurrence: declarations are visited in order,
/// their fields in the order of [`crate::layout`], and every node after the
/// nodes it refers to.
pub(crate) struct Canonicalizer<'a> {
    old: &'a Tables,
    new: Tables,
    strings: Vec<u32>,
    names: Vec<u32>,
    levels: Vec<u32>,
    level_lists: Vec<u32>,
    exts: Vec<u32>,
    exprs: Vec<u32>,
    pending: Vec<(ExprId, bool)>,
}

impl<'a> Canonicalizer<'a> {
    pub fn new(old: &'a Tables) -> Self {
        let mut names = vec![UNSEEN; old.names.len()];
        let mut levels = vec![UNSEEN; old.levels.len()];
        names[0] = 0;
        levels[0] = 0;
        let new =
            Tables { names: vec![Name::Anonymous], levels: vec![Level::Zero], ..Tables::default() };
        Self {
            old,
            new,
            strings: vec![UNSEEN; old.strings.len()],
            names,
            levels,
            level_lists: vec![UNSEEN; old.level_lists.len()],
            exts: vec![UNSEEN; old.exts.len()],
            exprs: vec![UNSEEN; old.exprs.len()],
            pending: Vec::new(),
        }
    }

    pub fn into_tables(self) -> Tables {
        self.new
    }

    fn is_identity(&self) -> bool {
        let identity = |map: &[u32]| map.iter().enumerate().all(|(old, &new)| old == new as usize);
        identity(&self.strings)
            && identity(&self.names)
            && identity(&self.levels)
            && identity(&self.exprs)
    }

    /// Keeps the imported constants that terms mention. Constants and imports
    /// are in the order of the name table. Also says whether nothing changed.
    fn imports(
        &self,
        old: &[(DeclKey, Vec<NameId>)],
        imported: &HashMap<NameId, ImportId>,
    ) -> (Vec<Import>, bool) {
        if old.is_empty() {
            return (Vec::new(), true);
        }
        let origins: HashMap<NameId, ImportId> = (imported.iter())
            .filter(|(name, _)| self.names[name.index()] != UNSEEN)
            .map(|(name, &id)| (NameId(self.names[name.index()]), id))
            .collect();
        let mut used: Vec<NameId> = (self.new.exprs.iter())
            .filter_map(|expr| match *expr {
                Expr::Const(name, _) | Expr::Proj { type_name: name, .. } => Some(name),
                _ => None,
            })
            .filter(|name| origins.contains_key(name))
            .collect();
        used.sort_unstable();
        used.dedup();
        let mut order: Vec<ImportId> = Vec::new();
        let mut constants: HashMap<ImportId, Vec<NameId>> = HashMap::new();
        for name in used {
            let list = constants.entry(origins[&name]).or_default();
            if list.is_empty() {
                order.push(origins[&name]);
            }
            list.push(name);
        }
        let new: Vec<Import> = (order.iter())
            .map(|id| Import { key: old[id.index()].0, constants: constants[id][..].into() })
            .collect();
        let unchanged = old.len() == new.len()
            && (old.iter().zip(&new))
                .all(|((key, names), import)| *key == import.key && names[..] == *import.constants);
        (new, unchanged)
    }

    fn string(&mut self, id: StrId) -> StrId {
        let slot = &mut self.strings[id.index()];
        if *slot == UNSEEN {
            *slot = len32(self.new.strings.len());
            self.new.strings.push(Arc::clone(&self.old.strings[id.index()]));
        }
        StrId(*slot)
    }

    fn name(&mut self, id: NameId) -> NameId {
        // Collect the unseen prefixes, then number them outermost first.
        let mut chain = Vec::new();
        let mut current = id;
        while self.names[current.index()] == UNSEEN {
            chain.push(current);
            current = match self.old.names[current.index()] {
                Name::Anonymous => break,
                Name::Str(prefix, _) | Name::Num(prefix, _) => prefix,
            };
        }
        while let Some(current) = chain.pop() {
            let name = match self.old.names[current.index()] {
                Name::Anonymous => Name::Anonymous,
                Name::Str(prefix, string) => {
                    Name::Str(NameId(self.names[prefix.index()]), self.string(string))
                }
                Name::Num(prefix, number) => Name::Num(NameId(self.names[prefix.index()]), number),
            };
            self.names[current.index()] = len32(self.new.names.len());
            self.new.names.push(name);
        }
        NameId(self.names[id.index()])
    }

    fn level(&mut self, id: LevelId) -> LevelId {
        let mut pending = vec![(id, false)];
        while let Some((current, ready)) = pending.pop() {
            if self.levels[current.index()] != UNSEEN {
                continue;
            }
            let level = self.old.levels[current.index()];
            if !ready {
                pending.push((current, true));
                match level {
                    Level::Zero | Level::Param(_) => {}
                    Level::Succ(of) => pending.push((of, false)),
                    Level::Max(left, right) | Level::IMax(left, right) => {
                        pending.push((right, false));
                        pending.push((left, false));
                    }
                }
                continue;
            }
            let at = |id: LevelId| LevelId(self.levels[id.index()]);
            let level = match level {
                Level::Zero => Level::Zero,
                Level::Succ(of) => Level::Succ(at(of)),
                Level::Max(left, right) => Level::Max(at(left), at(right)),
                Level::IMax(left, right) => Level::IMax(at(left), at(right)),
                Level::Param(name) => Level::Param(self.name(name)),
            };
            self.levels[current.index()] = len32(self.new.levels.len());
            self.new.levels.push(level);
        }
        LevelId(self.levels[id.index()])
    }

    fn level_list(&mut self, id: LevelsId) -> LevelsId {
        if self.level_lists[id.index()] == UNSEEN {
            let old = self.old;
            let list = old.level_lists[id.index()].iter().map(|&level| self.level(level)).collect();
            self.level_lists[id.index()] = len32(self.new.level_lists.len());
            self.new.level_lists.push(list);
        }
        LevelsId(self.level_lists[id.index()])
    }

    pub fn expr(&mut self, id: ExprId) -> ExprId {
        self.pending.push((id, false));
        while let Some((current, ready)) = self.pending.pop() {
            if self.exprs[current.index()] != UNSEEN {
                continue;
            }
            let expr = self.old.exprs[current.index()];
            if !ready {
                self.pending.push((current, true));
                // Reversed, so that the first child is popped first.
                let from = self.pending.len();
                let pending = &mut self.pending;
                self.old.for_each_child(expr, |child| pending.push((child, false)));
                self.pending[from..].reverse();
                continue;
            }
            let expr = self.renumber(expr);
            self.exprs[current.index()] = len32(self.new.exprs.len());
            self.new.exprs.push(expr);
        }
        self.at(id)
    }

    fn at(&self, id: ExprId) -> ExprId {
        ExprId(self.exprs[id.index()])
    }

    /// Rewrites a node whose children have been numbered.
    fn renumber(&mut self, expr: Expr) -> Expr {
        match expr {
            Expr::BVar(index) => Expr::BVar(index),
            Expr::Sort(level) => Expr::Sort(self.level(level)),
            Expr::Const(name, levels) => Expr::Const(self.name(name), self.level_list(levels)),
            Expr::App(function, argument) => Expr::App(self.at(function), self.at(argument)),
            Expr::Lam { name, info, ty, body } => {
                Expr::Lam { name: self.name(name), info, ty: self.at(ty), body: self.at(body) }
            }
            Expr::Pi { name, info, ty, body } => {
                Expr::Pi { name: self.name(name), info, ty: self.at(ty), body: self.at(body) }
            }
            Expr::Let { name, nondep, ty, value, body } => Expr::Let {
                name: self.name(name),
                nondep,
                ty: self.at(ty),
                value: self.at(value),
                body: self.at(body),
            },
            Expr::NatLit(digits) => Expr::NatLit(self.string(digits)),
            Expr::StrLit(string) => Expr::StrLit(self.string(string)),
            Expr::Proj { type_name, index, value } => {
                Expr::Proj { type_name: self.name(type_name), index, value: self.at(value) }
            }
            Expr::Ext(ext) => {
                if self.exts[ext.index()] == UNSEEN {
                    let node = &self.old.exts[ext.index()];
                    let children = (node.children.iter())
                        .map(|child| ExtChild { binders: child.binders, expr: self.at(child.expr) })
                        .collect();
                    let payload = node.payload.clone();
                    self.exts[ext.index()] = len32(self.new.exts.len());
                    self.new.exts.push(Arc::new(ExtNode { tag: node.tag, children, payload }));
                }
                Expr::Ext(ExtId(self.exts[ext.index()]))
            }
        }
    }

    fn name_list(&mut self, names: &[NameId]) -> Box<[NameId]> {
        names.iter().map(|&name| self.name(name)).collect()
    }

    fn head(&mut self, head: &Head) -> Head {
        Head {
            name: self.name(head.name),
            level_params: self.name_list(&head.level_params),
            ty: self.expr(head.ty),
        }
    }

    // Struct fields below are evaluated in the order written, which must be
    // the order of `layout::decl`.
    fn decl(&mut self, decl: &Decl) -> Decl {
        match decl {
            Decl::Axiom { head, is_unsafe } => {
                Decl::Axiom { head: self.head(head), is_unsafe: *is_unsafe }
            }
            Decl::Definition { head, value, hints, safety, all } => Decl::Definition {
                head: self.head(head),
                value: self.expr(*value),
                hints: *hints,
                safety: *safety,
                all: self.name_list(all),
            },
            Decl::Theorem { head, value, all } => Decl::Theorem {
                head: self.head(head),
                value: self.expr(*value),
                all: self.name_list(all),
            },
            Decl::Opaque { head, value, is_unsafe, all } => Decl::Opaque {
                head: self.head(head),
                value: self.expr(*value),
                is_unsafe: *is_unsafe,
                all: self.name_list(all),
            },
            Decl::Quot { head, kind } => Decl::Quot { head: self.head(head), kind: *kind },
            Decl::Inductive(block) => {
                let types = (block.types.iter())
                    .map(|ty| InductiveType {
                        head: self.head(&ty.head),
                        all: self.name_list(&ty.all),
                        ctors: self.name_list(&ty.ctors),
                        ..*ty
                    })
                    .collect();
                let ctors = (block.ctors.iter())
                    .map(|ctor| Constructor {
                        head: self.head(&ctor.head),
                        inductive: self.name(ctor.inductive),
                        ..*ctor
                    })
                    .collect();
                let recursors = (block.recursors.iter())
                    .map(|rec| Recursor {
                        head: self.head(&rec.head),
                        all: self.name_list(&rec.all),
                        rules: (rec.rules.iter())
                            .map(|rule| RecursorRule {
                                ctor: self.name(rule.ctor),
                                num_fields: rule.num_fields,
                                rhs: self.expr(rule.rhs),
                            })
                            .collect(),
                        ..*rec
                    })
                    .collect();
                Decl::Inductive(Box::new(InductiveBlock { types, ctors, recursors }))
            }
            Decl::Ext(ext) => Decl::Ext(Box::new(ExtDecl {
                tag: ext.tag,
                head: self.head(&ext.head),
                exprs: ext.exprs.iter().map(|&expr| self.expr(expr)).collect(),
                payload: ext.payload.clone(),
            })),
        }
    }
}

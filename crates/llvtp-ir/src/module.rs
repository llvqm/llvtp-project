use std::collections::HashMap;
use std::fmt::Write;
use std::sync::Arc;

use crate::decl::Decl;
use crate::digest::Digest;
use crate::term::{
    DeclId, Expr, ExprId, ExtId, ExtNode, ImportId, Level, LevelId, LevelsId, Name, NameId, StrId,
};

/// Where a module came from and which theory it claims to belong to. None of
/// it is evidence: a producer can write anything here.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Meta {
    pub theory: String,
    pub theory_revision: u32,
    pub producer_name: String,
    pub producer_version: String,
    pub producer_commit: String,
    pub source_format: String,
    pub source_version: String,
}

/// Identifies a declaration by content, wherever it is stored.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeclKey {
    /// Digest of the declaration's name; for an inductive block, of its first
    /// type's name.
    pub name: Digest,
    pub closure: Digest,
    pub semantic_closure: Digest,
}

/// A declaration of another module that a module uses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Import {
    /// What the module expects. Only [`crate::Library::link`] finds out whether
    /// there is such a declaration.
    pub key: DeclKey,
    /// The declaration's constants that the module mentions, in table order.
    pub constants: Box<[NameId]>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(crate) struct Tables {
    pub strings: Vec<Arc<str>>,
    pub names: Vec<Name>,
    pub levels: Vec<Level>,
    pub level_lists: Vec<Arc<[LevelId]>>,
    pub exts: Vec<Arc<ExtNode>>,
    pub exprs: Vec<Expr>,
}

/// An immutable module in canonical form. Build one with
/// [`crate::ModuleBuilder`] or read one with [`crate::decode`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module {
    pub(crate) meta: Meta,
    pub(crate) tables: Tables,
    pub(crate) decls: Vec<Decl>,
    pub(crate) constants: HashMap<NameId, DeclId>,
    pub(crate) imports: Vec<Import>,
    pub(crate) imported: HashMap<NameId, ImportId>,
}

impl Module {
    pub fn meta(&self) -> &Meta {
        &self.meta
    }

    /// Declarations in dependency order.
    pub fn decls(&self) -> &[Decl] {
        &self.decls
    }

    pub fn decl(&self, id: DeclId) -> &Decl {
        &self.decls[id.index()]
    }

    pub fn decl_ids(&self) -> impl ExactSizeIterator<Item = DeclId> + use<> {
        (0..crate::layout::len32(self.decls.len())).map(DeclId)
    }

    /// Number of constants introduced by all declarations. One inductive block
    /// introduces several.
    pub fn constant_count(&self) -> usize {
        self.constants.len()
    }

    /// The declaration that introduces a constant.
    pub fn declaring(&self, constant: NameId) -> Option<DeclId> {
        self.constants.get(&constant).copied()
    }

    /// Declarations of other modules that this one uses. Empty for a
    /// self-contained module.
    pub fn imports(&self) -> &[Import] {
        &self.imports
    }

    pub fn import(&self, id: ImportId) -> &Import {
        &self.imports[id.index()]
    }

    /// Approximate memory that building this module and its digests took.
    pub fn memory(&self) -> u64 {
        self.memory_with(self.tables.strings.iter().map(|string| string.len() as u64).sum())
    }

    /// The same if there are this many bytes besides what is counted by number.
    pub(crate) fn memory_with(&self, bytes: u64) -> u64 {
        let tables = &self.tables;
        let symbols = tables.strings.len() + tables.names.len() + tables.levels.len();
        let decls = self.constants.len() + self.imports.len();
        let [terms, symbols, decls] =
            [tables.exprs.len(), symbols, decls].map(|count| count as u64);
        crate::limits::module_memory(terms, symbols, decls, bytes)
    }

    pub fn string(&self, id: StrId) -> &str {
        &self.tables.strings[id.index()]
    }

    /// All names; entry 0 is the anonymous name.
    pub fn names(&self) -> &[Name] {
        &self.tables.names
    }

    /// All levels; entry 0 is level zero.
    pub fn levels(&self) -> &[Level] {
        &self.tables.levels
    }

    /// All terms. An entry refers only to earlier entries.
    pub fn exprs(&self) -> &[Expr] {
        &self.tables.exprs
    }

    pub fn expr(&self, id: ExprId) -> Expr {
        self.tables.exprs[id.index()]
    }

    pub fn level_list(&self, id: LevelsId) -> &[LevelId] {
        &self.tables.level_lists[id.index()]
    }

    pub fn ext(&self, id: ExtId) -> &ExtNode {
        &self.tables.exts[id.index()]
    }

    /// Renders a name so that different names never look the same: components
    /// that could be misread are quoted as `«…»`.
    pub fn display_name(&self, id: NameId) -> String {
        display_name(&self.tables, id)
    }

    /// An index for looking constants up by their rendered names.
    pub fn name_index(&self) -> NameIndex<'_> {
        let children = (self.tables.names.iter().enumerate())
            .filter_map(|(id, name)| {
                let key = match *name {
                    Name::Anonymous => return None,
                    Name::Str(prefix, string) => (prefix, Component::Str(self.string(string))),
                    Name::Num(prefix, number) => (prefix, Component::Num(number)),
                };
                Some((key, NameId(crate::layout::len32(id))))
            })
            .collect();
        NameIndex { module: self, children }
    }
}

#[derive(Debug, PartialEq, Eq, Hash)]
enum Component<'a> {
    Str(&'a str),
    Num(u64),
}

/// See [`Module::name_index`].
#[derive(Debug)]
pub struct NameIndex<'a> {
    module: &'a Module,
    children: HashMap<(NameId, Component<'a>), NameId>,
}

impl NameIndex<'_> {
    /// Finds the declaration of a constant such as `Nat.add` or `foo.«a.b».1`.
    /// The comparison is by components, so the single-component name `«Nat.add»`
    /// is not confused with `Nat.add`.
    pub fn find(&self, path: &str) -> Option<DeclId> {
        let mut name = NameId::ANONYMOUS;
        let mut rest = path;
        loop {
            let (component, tail) = if let Some(quoted) = rest.strip_prefix('«') {
                quoted.split_once('»')?
            } else {
                let end = rest.find('.').unwrap_or(rest.len());
                rest.split_at(end)
            };
            // Only the form that `display_name` produces is accepted, so that a
            // path cannot be an alias for some other name.
            let unescaped = unescape(component)?;
            let key = if rest.starts_with('«') {
                Component::Str(&unescaped)
            } else if !needs_quotes(component) {
                Component::Str(component)
            } else {
                let number: u64 = component.parse().ok()?;
                (number.to_string() == component).then_some(Component::Num(number))?
            };
            name = *self.children.get(&(name, key))?;
            if tail.is_empty() {
                return self.module.declaring(name);
            }
            rest = tail.strip_prefix('.')?;
        }
    }
}

fn needs_quotes(component: &str) -> bool {
    component.is_empty()
        || component.bytes().all(|byte| byte.is_ascii_digit())
        || component
            .chars()
            .any(|c| matches!(c, '.' | '«' | '»' | '\\') || c.is_whitespace() || c.is_control())
}

pub(crate) fn display_name(tables: &Tables, id: NameId) -> String {
    let mut components = Vec::new();
    let mut current = id;
    loop {
        match tables.names[current.index()] {
            Name::Anonymous => break,
            Name::Str(prefix, string) => {
                components.push(Component::Str(&tables.strings[string.index()]));
                current = prefix;
            }
            Name::Num(prefix, number) => {
                components.push(Component::Num(number));
                current = prefix;
            }
        }
    }
    let mut out = String::new();
    for component in components.iter().rev() {
        if !out.is_empty() {
            out.push('.');
        }
        match component {
            Component::Num(number) => {
                let _ = write!(out, "{number}");
            }
            Component::Str(string) if needs_quotes(string) => {
                out.push('«');
                for c in string.chars() {
                    if matches!(c, '«' | '»' | '\\') || c.is_control() {
                        let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
                    } else {
                        out.push(c);
                    }
                }
                out.push('»');
            }
            Component::Str(string) => out.push_str(string),
        }
    }
    if out.is_empty() { "[anonymous]".to_owned() } else { out }
}

/// A name as [`Module::display_name`] renders it, but without quotes, as some
/// programs do. Different names can look the same this way.
pub fn unquoted(name: &str) -> Option<String> {
    let mut out = String::with_capacity(name.len());
    let mut rest = name;
    loop {
        let tail = match rest.strip_prefix('«') {
            Some(quoted) => {
                let (component, tail) = quoted.split_once('»')?;
                out.push_str(&unescape(component)?);
                tail
            }
            None => {
                let (component, tail) = rest.split_at(rest.find('.').unwrap_or(rest.len()));
                out.push_str(component);
                tail
            }
        };
        if tail.is_empty() {
            return Some(out);
        }
        rest = tail.strip_prefix('.')?;
        if !out.is_empty() {
            out.push('.');
        }
    }
}

fn unescape(component: &str) -> Option<String> {
    let mut out = String::with_capacity(component.len());
    let mut rest = component;
    while let Some(at) = rest.find('\\') {
        out.push_str(&rest[..at]);
        let (code, tail) = rest[at..].strip_prefix("\\u{")?.split_once('}')?;
        out.push(char::from_u32(u32::from_str_radix(code, 16).ok()?)?);
        rest = tail;
    }
    out.push_str(rest);
    Some(out)
}

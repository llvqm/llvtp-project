use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::Arc;

use crate::decl::Decl;
use crate::digest::Digest;
use crate::error::IrError;
use crate::limits::{Limits, within};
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

impl Import {
    /// The builder groups constants by declaration and drops unused names.
    /// Only the finished module has the list that a reader will see.
    pub(crate) fn check_length(&self, limits: &Limits) -> Result<(), IrError> {
        within("list length", self.constants.len() as u64, limits.list_len.into())
    }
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
    /// that could be misread are quoted as `«…»`. Modules with names that take more
    /// than a mebibyte have no digests, and so they cannot be linked. Of such a name
    /// this shows only the end.
    pub fn display_name(&self, id: NameId) -> String {
        display_name(&self.tables, id)
    }

    /// The same for messages: only the end of a name that is very long.
    pub fn short_name(&self, id: NameId) -> String {
        name_within(&self.tables, id, SHORT)
    }

    /// Number of entries in the tables.
    pub(crate) fn entries(&self) -> u64 {
        let symbols = self.tables.names.len() + self.tables.levels.len();
        (symbols + self.tables.exprs.len() + self.decls.len()) as u64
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

/// Bytes of the longest name that is shown in full.
const LONGEST: usize = 1 << 20;
/// Bytes of a name in a message.
const SHORT: usize = 1000;

pub(crate) fn display_name(tables: &Tables, id: NameId) -> String {
    name_within(tables, id, LONGEST)
}

fn is_escaped(c: char) -> bool {
    matches!(c, '«' | '»' | '\\') || c.is_control()
}

/// Length of a character between quotes.
fn quoted_len(c: char) -> usize {
    // `\u{…}` with as many digits as needed.
    if is_escaped(c) { c.escape_unicode().len() } else { c.len_utf8() }
}

/// Length of a component as [`display_name`] shows it.
fn component_len(component: &str) -> usize {
    if needs_quotes(component) {
        2 * '«'.len_utf8() + component.chars().map(quoted_len).sum::<usize>()
    } else {
        component.len()
    }
}

/// Renders a name, or if it takes more than `max` bytes, `…` and about so many bytes
/// from its end.
fn name_within(tables: &Tables, id: NameId, max: usize) -> String {
    // The components from the last to the first.
    let mut parts: Vec<String> = Vec::new();
    let (mut current, mut left) = (id, max);
    loop {
        let (prefix, part, is_whole) = match tables.names[current.index()] {
            Name::Anonymous => break,
            Name::Str(prefix, string) => {
                let string = &*tables.strings[string.index()];
                let quoted = needs_quotes(string);
                let is_whole = component_len(string) <= left;
                let shown = if is_whole { string } else { end_within(string, left) };
                let mut part = String::new();
                part.push_str(if is_whole { "" } else { "…" });
                part.push_str(if quoted { "«" } else { "" });
                for c in shown.chars() {
                    if quoted && is_escaped(c) {
                        part.extend(c.escape_unicode());
                    } else {
                        part.push(c);
                    }
                }
                part.push_str(if quoted { "»" } else { "" });
                (prefix, part, is_whole)
            }
            Name::Num(prefix, number) => (prefix, number.to_string(), true),
        };
        left = left.saturating_sub(part.len() + usize::from(!parts.is_empty()));
        parts.push(part);
        if !is_whole {
            break;
        }
        if left == 0 && prefix != NameId::ANONYMOUS {
            parts.push("…".to_owned());
            break;
        }
        current = prefix;
    }
    parts.reverse();
    if parts.is_empty() { "[anonymous]".to_owned() } else { parts.join(".") }
}

/// The longest end of a text that takes at most `max` bytes between quotes.
fn end_within(text: &str, max: usize) -> &str {
    let mut left = max;
    let start = (text.char_indices().rev())
        .take_while(|&(_, c)| {
            let fits = quoted_len(c) <= left;
            left = left.saturating_sub(quoted_len(c));
            fits
        })
        .last()
        .map_or(text.len(), |(at, _)| at);
    &text[start..]
}

/// The same as [`Module::short_name`] for a name that is already rendered.
pub fn shorten(name: &str) -> Cow<'_, str> {
    if name.len() <= SHORT {
        return Cow::Borrowed(name);
    }
    Cow::Owned(format!("…{}", end_within(name, SHORT)))
}

/// The length of every name as it is shown, and the size of the strings in them, counted
/// for each name that has them. Names share strings and prefixes, so both can be far
/// larger than the tables.
pub(crate) fn name_lengths(tables: &Tables) -> Result<(Vec<u32>, u64), IrError> {
    let strings: Vec<usize> = tables.strings.iter().map(|string| component_len(string)).collect();
    let mut lengths: Vec<u32> = Vec::with_capacity(tables.names.len());
    let mut bytes = 0;
    for &name in &tables.names {
        let (prefix, own) = match name {
            Name::Anonymous => {
                lengths.push(0);
                continue;
            }
            Name::Str(prefix, string) => {
                bytes += tables.strings[string.index()].len() as u64;
                (prefix, strings[string.index()])
            }
            Name::Num(prefix, number) => {
                (prefix, 1 + number.checked_ilog10().unwrap_or(0) as usize)
            }
        };
        let before = lengths[prefix.index()] as usize;
        let length = before + usize::from(before > 0) + own;
        within("bytes of a name", length as u64, LONGEST as u64)?;
        lengths.push(crate::layout::len32(length));
    }
    Ok((lengths, bytes))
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

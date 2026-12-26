//! Terms, universe levels and names, each kept only once.
//!
//! A [`Base`] is filled while modules are loaded and does not change afterwards,
//! so all threads can read it. Each thread adds the terms it computes to a
//! [`Store`] of its own, which it empties after every declaration. An entry that
//! the base has is never added again. Two handles from the same store are
//! therefore equal exactly if the terms are, up to the names of bound variables,
//! which are not kept at all.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Arc;

use crate::control::{Meter, Result, limit};
use crate::memo::{Memo, mix};
use crate::nat::Nat;
use llvtp_ir::shorten;

macro_rules! handle {
    ($($name:ident)*) => {$(
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub(crate) struct $name(pub u32);
    )*};
}

handle!(Term Level Levels Name Text BigNat);

impl Name {
    pub const ANONYMOUS: Self = Self(0);
}

impl Level {
    pub const ZERO: Self = Self(0);
}

impl Levels {
    pub const NONE: Self = Self(0);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum NameNode {
    Anonymous,
    Str(Name, Text),
    Num(Name, u64),
    /// A name that no module can contain.
    Fresh(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum LevelNode {
    Zero,
    Succ(Level),
    Max(Level, Level),
    IMax(Level, Level),
    Param(Name),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Node {
    /// A variable bound further out, counted from the inside.
    Bound(u32),
    /// A variable whose binder has been opened.
    Free(u32),
    Sort(Level),
    Const(Name, Levels),
    App(Term, Term),
    Lam(Term, Term),
    Pi(Term, Term),
    Let(Term, Term, Term),
    Nat(u64),
    /// Only for numbers that do not fit in [`Node::Nat`].
    BigNat(BigNat),
    Str(Text),
    Proj(Name, u32, Term),
}

impl Node {
    fn hash(self) -> u64 {
        let two = |tag: u64, left: u32, right: u32| {
            mix(u64::from(left) << 32 | u64::from(right)).wrapping_add(tag << 56)
        };
        mix(match self {
            Self::Bound(index) => two(1, 0, index),
            Self::Free(index) => two(2, 0, index),
            Self::Sort(level) => two(3, 0, level.0),
            Self::Const(name, levels) => two(4, name.0, levels.0),
            Self::App(function, argument) => two(5, function.0, argument.0),
            Self::Lam(ty, body) => two(6, ty.0, body.0),
            Self::Pi(ty, body) => two(7, ty.0, body.0),
            Self::Let(ty, value, body) => mix(two(8, ty.0, value.0)) ^ u64::from(body.0),
            Self::Nat(value) => mix(value) ^ 9,
            Self::BigNat(id) => two(10, 0, id.0),
            Self::Str(text) => two(11, 0, text.0),
            Self::Proj(name, index, value) => mix(two(12, name.0, value.0)) ^ u64::from(index),
        })
    }
}

/// Facts about a term: one more than its largest loose variable, whether it has
/// free variables, and whether it has universe parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Facts(u32);

const FREE: u32 = 1 << 31;
const PARAM: u32 = 1 << 30;
/// Loose variables are numbered below this.
pub(crate) const MAX_BOUND: u32 = 1 << 29;

impl Facts {
    fn loose(self) -> u32 {
        self.0 & (PARAM - 1)
    }

    fn under_binder(self) -> Self {
        Self(self.0 & (FREE | PARAM) | self.loose().saturating_sub(1))
    }

    fn and(self, other: Self) -> Self {
        Self((self.0 | other.0) & (FREE | PARAM) | self.loose().max(other.loose()))
    }
}

/// Hashes the small keys of the tables below.
#[derive(Debug, Default, Clone, Copy)]
pub(crate) struct KeyHasher(u64);

impl Hasher for KeyHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }
    fn write_u8(&mut self, value: u8) {
        self.write_u64(value.into());
    }
    fn write_u32(&mut self, value: u32) {
        self.write_u64(value.into());
    }
    fn write_u64(&mut self, value: u64) {
        self.0 = mix(self.0.rotate_left(23) ^ value);
    }
    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }
    fn write_isize(&mut self, value: isize) {
        self.write_u64(value as u64);
    }
}

pub(crate) type KeyMap<K, V> = HashMap<K, V, BuildHasherDefault<KeyHasher>>;

/// Small tables of anything but terms.
#[derive(Debug)]
struct Table<T> {
    items: Vec<T>,
    ids: KeyMap<T, u32>,
}

impl<T> Default for Table<T> {
    fn default() -> Self {
        Self { items: Vec::new(), ids: KeyMap::default() }
    }
}

impl<T: Hash + Eq + Clone> Table<T> {
    /// Adds an item to a table that continues another one with `start` items.
    fn intern(&mut self, start: usize, item: T) -> u32 {
        *self.ids.entry(item).or_insert_with_key(|item| {
            self.items.push(item.clone());
            (start + self.items.len() - 1) as u32
        })
    }

    fn clear(&mut self) {
        if self.ids.capacity() > 1 << 12 {
            *self = Self::default();
        } else {
            self.items.clear();
            self.ids.clear();
        }
    }
}

/// The table of terms. Its index has positions only and compares the terms
/// themselves, which takes a third of the memory of a hash map.
#[derive(Debug)]
struct Terms {
    nodes: Vec<Node>,
    facts: Vec<Facts>,
    /// One more than a position in `nodes`, or zero.
    index: Vec<u32>,
}

/// About as many limbs as fit into the memory for one term, with all that is
/// remembered about it.
const TERM_LIMBS: usize = 8;
/// The same for the levels in a list, and for the bytes of a text.
const TERM_LEVELS: usize = 16;
const TERM_BYTES: usize = 32;
/// About as many operations on limbs as take the time of one step.
const LIMB_STEPS: usize = 64;

const START: usize = 1 << 10;
const KEEP: usize = 1 << 15;

impl Default for Terms {
    fn default() -> Self {
        Self { nodes: Vec::new(), facts: Vec::new(), index: vec![0; START] }
    }
}

impl Terms {
    #[inline]
    fn find(&self, hash: u64, node: Node) -> std::result::Result<u32, usize> {
        let mask = self.index.len() - 1;
        let mut at = hash as usize & mask;
        loop {
            match self.index[at] {
                0 => return Err(at),
                id if self.nodes[id as usize - 1] == node => return Ok(id - 1),
                _ => at = (at + 1) & mask,
            }
        }
    }

    /// Adds a term that is not there. `at` is where `find` ended.
    fn add(&mut self, at: usize, node: Node, facts: Facts) -> u32 {
        self.nodes.push(node);
        self.facts.push(facts);
        let id = self.nodes.len() as u32;
        self.index[at] = id;
        if self.nodes.len() * 8 > self.index.len() * 5 {
            let mask = self.index.len() * 2 - 1;
            self.index = vec![0; mask + 1];
            for (id, node) in (1..).zip(&self.nodes) {
                let mut at = node.hash() as usize & mask;
                while self.index[at] != 0 {
                    at = (at + 1) & mask;
                }
                self.index[at] = id;
            }
        }
        id - 1
    }

    fn clear(&mut self) {
        if self.index.len() > KEEP {
            *self = Self::default();
        } else {
            self.nodes.clear();
            self.facts.clear();
            self.index.fill(0);
        }
    }
}

/// What is known about a level.
#[derive(Debug, Clone, Copy)]
struct LevelFacts {
    has_param: bool,
    /// The level without its outer successors, and how many there are.
    base: Level,
    count: u32,
}

/// Facts about a new level.
fn level_facts(node: LevelNode, own: Level, of: impl Fn(Level) -> LevelFacts) -> LevelFacts {
    let plain = |has_param| LevelFacts { has_param, base: own, count: 0 };
    match node {
        LevelNode::Zero => plain(false),
        LevelNode::Param(_) => plain(true),
        LevelNode::Succ(below) => {
            let below = of(below);
            LevelFacts { count: below.count + 1, ..below }
        }
        LevelNode::Max(left, right) | LevelNode::IMax(left, right) => {
            plain(of(left).has_param || of(right).has_param)
        }
    }
}

#[derive(Debug, Default)]
struct Layer {
    terms: Terms,
    levels: Table<LevelNode>,
    level_facts: Vec<LevelFacts>,
    lists: Table<Arc<[Level]>>,
    names: Table<NameNode>,
    texts: Table<Arc<str>>,
    /// The table has every item twice, and numbers can be large.
    nats: Table<Arc<Nat>>,
}

impl Layer {
    fn clear(&mut self) {
        self.terms.clear();
        self.levels.clear();
        self.level_facts.clear();
        self.lists.clear();
        self.names.clear();
        self.texts.clear();
        self.nats.clear();
    }
}

/// Everything that was loaded.
#[derive(Debug)]
pub(crate) struct Base(Layer);

impl Base {
    pub fn display(&self, name: Name) -> String {
        display(
            name,
            |name| self.0.names.items[name.0 as usize],
            |text| &self.0.texts.items[text.0 as usize],
        )
    }
}

/// Where terms are looked up and added.
pub(crate) struct Store<'a> {
    base: &'a Layer,
    /// Handles below this belong to the base.
    base_terms: u32,
    own: Layer,
    pub meter: Meter<'a>,
    term_limit: usize,
    /// The size of everything else that was made, in terms.
    other_terms: usize,
    /// For one walk over a term at a time.
    pub walk: Memo,
    pub free_count: u32,
    fresh_names: u32,
}

/// Adds to the layer that will become the base.
#[derive(Debug, Default)]
pub(crate) struct BaseBuilder(Layer);

fn node_facts(
    node: Node,
    of_term: impl Fn(Term) -> Facts,
    level_has_param: impl Fn(Level) -> bool,
    list_has_param: impl Fn(Levels) -> bool,
) -> Facts {
    let param = |has: bool| Facts(if has { PARAM } else { 0 });
    match node {
        Node::Bound(index) => Facts(index + 1),
        Node::Free(_) => Facts(FREE),
        Node::Sort(level) => param(level_has_param(level)),
        Node::Const(_, levels) => param(list_has_param(levels)),
        Node::App(function, argument) => of_term(function).and(of_term(argument)),
        Node::Lam(ty, body) | Node::Pi(ty, body) => of_term(ty).and(of_term(body).under_binder()),
        Node::Let(ty, value, body) => {
            of_term(ty).and(of_term(value)).and(of_term(body).under_binder())
        }
        Node::Nat(_) | Node::BigNat(_) | Node::Str(_) => Facts(0),
        Node::Proj(_, _, value) => of_term(value),
    }
}

impl BaseBuilder {
    pub fn new() -> Self {
        let mut this = Self::default();
        this.name(NameNode::Anonymous);
        this.level(LevelNode::Zero);
        this.levels(&[]);
        this
    }

    pub fn term(&mut self, node: Node) -> Term {
        let layer = &mut self.0;
        let hash = node.hash();
        Term(layer.terms.find(hash, node).unwrap_or_else(|at| {
            let facts = node_facts(
                node,
                |term| layer.terms.facts[term.0 as usize],
                |level| layer.level_facts[level.0 as usize].has_param,
                |list| {
                    let list = &layer.lists.items[list.0 as usize];
                    list.iter().any(|level| layer.level_facts[level.0 as usize].has_param)
                },
            );
            layer.terms.add(at, node, facts)
        }))
    }

    pub fn terms(&self) -> usize {
        self.0.terms.nodes.len()
    }

    /// Approximate memory in use, in bytes, including what a table needs
    /// while it grows. Texts are not worth counting.
    pub fn memory(&self) -> u64 {
        let Layer { terms, levels, lists, names, texts, nats, .. } = &self.0;
        let terms = terms.nodes.capacity() * 30 + terms.index.len() * 4;
        let others = [&levels.items.len(), &lists.items.len(), &names.items.len()];
        let others = others.into_iter().sum::<usize>() + texts.items.len() + nats.items.len();
        (terms + others * 100) as u64
    }

    pub fn is_closed(&self, term: Term) -> bool {
        self.0.terms.facts[term.0 as usize].loose() == 0
    }

    pub fn level(&mut self, node: LevelNode) -> Level {
        let level = Level(self.0.levels.intern(0, node));
        if self.0.level_facts.len() < self.0.levels.items.len() {
            let facts = level_facts(node, level, |part| self.0.level_facts[part.0 as usize]);
            self.0.level_facts.push(facts);
        }
        level
    }

    pub fn levels(&mut self, list: &[Level]) -> Levels {
        Levels(self.0.lists.intern(0, list.into()))
    }

    pub fn name(&mut self, node: NameNode) -> Name {
        Name(self.0.names.intern(0, node))
    }

    /// A name made of plain components, such as `Nat.add`.
    pub fn path(&mut self, path: &str) -> Name {
        path.split('.').fold(Name::ANONYMOUS, |prefix, component| {
            let text = self.text(component);
            self.name(NameNode::Str(prefix, text))
        })
    }

    pub fn names(&self) -> usize {
        self.0.names.items.len()
    }

    pub fn text(&mut self, text: &str) -> Text {
        Text(self.0.texts.intern(0, text.into()))
    }

    pub fn nat(&mut self, value: Nat) -> Term {
        match value.small() {
            Some(value) => self.term(Node::Nat(value)),
            None => {
                let id = BigNat(self.0.nats.intern(0, value.into()));
                self.term(Node::BigNat(id))
            }
        }
    }

    pub fn display(&self, name: Name) -> String {
        display(
            name,
            |name| self.0.names.items[name.0 as usize],
            |text| &self.0.texts.items[text.0 as usize],
        )
    }

    pub fn finish(self) -> Base {
        Base(self.0)
    }
}

/// The name for a message, which shows only the end of a long one.
fn display<'t>(
    name: Name,
    node: impl Fn(Name) -> NameNode,
    text: impl Fn(Text) -> &'t str,
) -> String {
    let mut parts: Vec<String> = Vec::new();
    let (mut rest, mut len) = (name, 0);
    while len <= 1000 {
        rest = match node(rest) {
            NameNode::Anonymous => break,
            NameNode::Str(prefix, component) => {
                parts.push(shorten(text(component)).into_owned());
                prefix
            }
            NameNode::Num(prefix, number) => {
                parts.push(number.to_string());
                prefix
            }
            NameNode::Fresh(_) => {
                parts.push("a nested type".to_owned());
                break;
            }
        };
        len += parts.last().map_or(0, String::len) + 1;
    }
    parts.reverse();
    if parts.is_empty() { "[anonymous]".to_owned() } else { shorten(&parts.join(".")).into_owned() }
}

/// Reads an entry of a table that continues another one.
macro_rules! entry {
    ($self:ident, $table:ident, $id:expr) => {{
        let (id, start) = ($id.0 as usize, $self.base.$table.items.len());
        if id < start { &$self.base.$table.items[id] } else { &$self.own.$table.items[id - start] }
    }};
}

/// Finds or adds an entry of a table that continues another one. If it is new, it
/// counts as `$size` terms.
macro_rules! intern {
    ($self:ident, $table:ident, $item:expr, $size:expr) => {{
        let item = $item;
        match $self.base.$table.ids.get(&item) {
            Some(&id) => id,
            None => {
                let known = $self.own.$table.items.len();
                let id = $self.own.$table.intern($self.base.$table.items.len(), item);
                if $self.own.$table.items.len() > known {
                    $self.other_terms += $size;
                }
                id
            }
        }
    }};
}

impl<'a> Store<'a> {
    pub fn new(base: &'a Base, meter: Meter<'a>, term_limit: usize) -> Self {
        Self {
            base: &base.0,
            base_terms: base.0.terms.nodes.len() as u32,
            own: Layer::default(),
            meter,
            term_limit,
            other_terms: 0,
            walk: Memo::default(),
            free_count: 0,
            fresh_names: 0,
        }
    }

    /// Forgets everything that the base does not have.
    pub fn clear(&mut self) {
        self.own.clear();
        self.other_terms = 0;
        self.free_count = 0;
        self.fresh_names = 0;
    }

    /// To be asked at every step of a recursion.
    #[inline(always)]
    pub fn step(&mut self) -> Result<()> {
        self.meter.step(self.own.terms.nodes.len() + self.other_terms, self.term_limit)
    }

    /// Temporary tables count only while they are in use. Check before growing one.
    pub fn check_scratch(&self, entries: usize) -> Result<()> {
        let used = self.own.terms.nodes.len() + self.other_terms;
        if entries > self.term_limit.saturating_sub(used) {
            return limit("too many terms");
        }
        Ok(())
    }

    /// Counts work that takes as long as this many steps. To be called when it is
    /// done.
    pub fn steps(&mut self, steps: usize) -> Result<()> {
        self.meter.charge(steps, self.own.terms.nodes.len() + self.other_terms, self.term_limit)
    }

    /// Like [`steps`](Self::steps) for work with big numbers, whose cost is given in
    /// operations on limbs.
    pub fn charge(&mut self, limb_steps: usize) -> Result<()> {
        self.steps(limb_steps / LIMB_STEPS)
    }

    #[inline]
    pub fn node(&self, term: Term) -> Node {
        match term.0.checked_sub(self.base_terms) {
            None => self.base.terms.nodes[term.0 as usize],
            Some(id) => self.own.terms.nodes[id as usize],
        }
    }

    #[inline]
    fn facts(&self, term: Term) -> Facts {
        match term.0.checked_sub(self.base_terms) {
            None => self.base.terms.facts[term.0 as usize],
            Some(id) => self.own.terms.facts[id as usize],
        }
    }

    /// One more than the largest variable that is bound outside the term.
    #[inline]
    pub fn loose(&self, term: Term) -> u32 {
        self.facts(term).loose()
    }

    #[inline]
    pub fn has_free(&self, term: Term) -> bool {
        self.facts(term).0 & FREE != 0
    }

    #[inline]
    pub fn has_param(&self, term: Term) -> bool {
        self.facts(term).0 & PARAM != 0
    }

    pub fn term(&mut self, node: Node) -> Term {
        let hash = node.hash();
        // A term with a part that is not in the base is not there either.
        let old = |term: Term| term.0 < self.base_terms;
        let may_be_old = match node {
            Node::Free(_) => false,
            Node::App(left, right) | Node::Lam(left, right) | Node::Pi(left, right) => {
                old(left) && old(right)
            }
            Node::Let(ty, value, body) => old(ty) && old(value) && old(body),
            Node::Proj(_, _, value) => old(value),
            _ => true,
        };
        if may_be_old && let Ok(id) = self.base.terms.find(hash, node) {
            return Term(id);
        }
        let id = self.own.terms.find(hash, node).unwrap_or_else(|at| {
            let facts = node_facts(
                node,
                |term| self.facts(term),
                |level| self.level_has_param(level),
                |list| self.list(list).iter().any(|&level| self.level_has_param(level)),
            );
            self.own.terms.add(at, node, facts)
        });
        Term(self.base_terms + id)
    }

    pub fn app(&mut self, function: Term, argument: Term) -> Term {
        self.term(Node::App(function, argument))
    }

    pub fn apps(&mut self, function: Term, arguments: &[Term]) -> Term {
        arguments.iter().fold(function, |function, &argument| self.app(function, argument))
    }

    pub fn sort(&mut self, level: Level) -> Term {
        self.term(Node::Sort(level))
    }

    pub fn constant(&mut self, name: Name, levels: Levels) -> Term {
        self.term(Node::Const(name, levels))
    }

    /// The function and the arguments, first to last.
    pub fn spine(&self, term: Term) -> (Term, Vec<Term>) {
        let mut arguments = Vec::new();
        let mut head = term;
        while let Node::App(function, argument) = self.node(head) {
            arguments.push(argument);
            head = function;
        }
        arguments.reverse();
        (head, arguments)
    }

    #[inline]
    pub fn head(&self, term: Term) -> Term {
        let mut head = term;
        while let Node::App(function, _) = self.node(head) {
            head = function;
        }
        head
    }

    pub fn argument_count(&self, term: Term) -> usize {
        let (mut head, mut count) = (term, 0);
        while let Node::App(function, _) = self.node(head) {
            (head, count) = (function, count + 1);
        }
        count
    }

    /// The constant at the head of the term.
    #[inline]
    pub fn head_const(&self, term: Term) -> Option<(Name, Levels)> {
        match self.node(self.head(term)) {
            Node::Const(name, levels) => Some((name, levels)),
            _ => None,
        }
    }

    pub fn level_node(&self, level: Level) -> LevelNode {
        *entry!(self, levels, level)
    }

    fn level_facts(&self, level: Level) -> LevelFacts {
        let (id, start) = (level.0 as usize, self.base.level_facts.len());
        if id < start { self.base.level_facts[id] } else { self.own.level_facts[id - start] }
    }

    pub fn level_has_param(&self, level: Level) -> bool {
        self.level_facts(level).has_param
    }

    /// Splits off all outer successors and counts them.
    pub fn offset(&self, level: Level) -> (Level, u32) {
        let LevelFacts { base, count, .. } = self.level_facts(level);
        (base, count)
    }

    pub fn level(&mut self, node: LevelNode) -> Level {
        let level = Level(intern!(self, levels, node, 1));
        if self.own.level_facts.len() < self.own.levels.items.len() {
            let facts = level_facts(node, level, |part| self.level_facts(part));
            self.own.level_facts.push(facts);
        }
        level
    }

    pub fn list(&self, levels: Levels) -> &Arc<[Level]> {
        entry!(self, lists, levels)
    }

    pub fn levels(&mut self, list: Arc<[Level]>) -> Levels {
        let size = 1 + list.len() / TERM_LEVELS;
        Levels(intern!(self, lists, list, size))
    }

    pub fn name_node(&self, name: Name) -> NameNode {
        *entry!(self, names, name)
    }

    pub fn name(&mut self, node: NameNode) -> Name {
        Name(intern!(self, names, node, 1))
    }

    /// A name that is different from all others.
    pub fn fresh_name(&mut self) -> Name {
        self.fresh_names += 1;
        self.name(NameNode::Fresh(self.fresh_names))
    }

    pub fn child(&mut self, prefix: Name, component: &str) -> Name {
        let text = self.text(component);
        self.name(NameNode::Str(prefix, text))
    }

    /// The same name with a number after its last component, as in `rec_1`.
    pub fn numbered(&mut self, name: Name, number: usize) -> Name {
        match self.name_node(name) {
            NameNode::Str(prefix, text) => {
                let text = format!("{}_{number}", self.text_str(text));
                self.child(prefix, &text)
            }
            _ => self.fresh_name(),
        }
    }

    pub fn text(&mut self, text: &str) -> Text {
        Text(intern!(self, texts, Arc::from(text), 1 + text.len() / TERM_BYTES))
    }

    pub fn text_str(&self, text: Text) -> &Arc<str> {
        entry!(self, texts, text)
    }

    pub fn nat(&mut self, value: Nat) -> Term {
        match value.small() {
            Some(value) => self.term(Node::Nat(value)),
            None => {
                let size = value.limbs().div_ceil(TERM_LIMBS);
                let id = BigNat(intern!(self, nats, value.into(), size));
                self.term(Node::BigNat(id))
            }
        }
    }

    pub fn big_nat(&self, id: BigNat) -> &Nat {
        entry!(self, nats, id)
    }

    /// The decimal digits of a number.
    pub fn digits(&mut self, id: BigNat) -> Result<String> {
        let value = Arc::clone(entry!(self, nats, id));
        value.to_decimal(|limbs| self.charge(limbs))
    }

    pub fn display(&self, name: Name) -> String {
        display(name, |name| self.name_node(name), |text| self.text_str(text))
    }
}

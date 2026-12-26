use std::collections::HashSet;
use std::fmt;

use llvtp_ir::{
    BinderInfo, Constructor, Digest, Expr, ExprId, Module, ModuleDigests, Name, NameId,
};

/// Limit of all work, about one for each byte that is written or compared. Shared terms
/// are written each time, so that small modules can have a large source.
pub const MAX_WORK: usize = 16 << 20;

/// Nesting of terms, which is recursion here and in the prover.
pub const MAX_DEPTH: usize = 1000;

/// Something that cannot be written as source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EmitError {
    Unsupported(String),
    Limit(String),
}

impl EmitError {
    pub fn in_declaration(self, name: &str) -> Self {
        match self {
            Self::Unsupported(why) => Self::Unsupported(format!("`{name}`: {why}")),
            Self::Limit(why) => Self::Limit(format!("`{name}`: {why}")),
        }
    }
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (Self::Unsupported(why) | Self::Limit(why)) = self;
        write!(f, "cannot be written as source: {why}")
    }
}

impl std::error::Error for EmitError {}

type Result<T> = std::result::Result<T, EmitError>;

pub fn cannot<T>(why: impl Into<String>) -> Result<T> {
    Err(EmitError::Unsupported(why.into()))
}

/// Modules as one file of source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    /// The logical name of the file, such as `["Transport"]`.
    pub library: Vec<String>,
    pub text: String,
    /// All declarations with their semantic closure digests, in order. Those of the
    /// prover's own library are not in the text, but it must have the same.
    pub declarations: Vec<(String, Digest)>,
}

/// Writes modules as source that has the same declarations.
///
/// Provers read source through an elaborator, which fills in what is left out. As
/// little as possible is left out, but the result still has to be compared with the
/// modules.
pub trait EmitSource: Send {
    fn module(&mut self, module: &Module, digests: &ModuleDigests) -> Result<()>;

    /// Approximate memory in use, in bytes.
    fn memory(&self) -> u64;

    fn finish(self: Box<Self>) -> Result<Source>;
}

/// What names look like in a language.
#[derive(Debug)]
pub struct Language {
    /// Whether the text has the form of a name.
    pub is_plain: fn(&str) -> bool,
    /// What has this form but is read as something else.
    pub keywords: &'static [&'static str],
}

impl Language {
    pub fn is_name(&self, text: &str) -> bool {
        (self.is_plain)(text) && !self.keywords.contains(&text)
    }

    /// Names come from a file, and source can do more than to declare something. So
    /// nothing gets into it that is not certainly a name.
    pub fn check(&self, text: &str) -> Result<()> {
        if self.is_name(text) {
            return Ok(());
        }
        let start: String = text.chars().take(80).collect();
        cannot(format!("{start:?} is not a plain identifier"))
    }

    /// A name whose components are identifiers, joined by dots.
    pub fn path(&self, module: &Module, name: NameId) -> Result<String> {
        let mut parts = Vec::new();
        let mut rest = name;
        loop {
            rest = match module.names()[rest.index()] {
                Name::Anonymous => break,
                Name::Str(prefix, part) => {
                    let part = module.string(part);
                    self.check(part)?;
                    parts.push(part);
                    prefix
                }
                Name::Num(..) => return cannot("a name with a number"),
            };
            if parts.len() > MAX_DEPTH {
                return Err(EmitError::Limit("a name has too many parts".into()));
            }
        }
        parts.reverse();
        Ok(parts.join("."))
    }
}

fn spend(all: &mut usize, work: usize) -> Result<()> {
    *all = all.saturating_add(work);
    if *all > MAX_WORK { Err(EmitError::Limit("it is too large".into())) } else { Ok(()) }
}

/// A source file that is not finished.
#[derive(Debug, Default)]
pub struct Draft {
    library: Option<String>,
    body: String,
    work: usize,
    declarations: Vec<(String, Digest)>,
    /// Names that no variable gets.
    reserved: HashSet<String>,
}

impl Draft {
    /// Notes that the file has something of this library. It can have only one.
    pub fn belongs(&mut self, library: &str) -> Result<()> {
        if *self.library.get_or_insert_with(|| library.to_owned()) != library {
            return cannot("it is not in the same library as those before");
        }
        Ok(())
    }

    /// Counts work that writes nothing.
    pub fn spend(&mut self, work: usize) -> Result<()> {
        spend(&mut self.work, work)
    }

    pub fn declared(&mut self, name: String, digest: Digest) {
        self.declarations.push((name, digest));
    }

    /// No variable gets this name from now on.
    pub fn reserve(&mut self, name: &str) {
        self.reserved.insert(name.to_owned());
    }

    pub fn memory(&self) -> u64 {
        let names = self.declarations.len() + self.reserved.len();
        (self.body.capacity() + 200 * names) as u64
    }

    /// The place to write the next declaration.
    pub fn text<'a>(&'a mut self, module: &'a Module, language: &'static Language) -> Text<'a> {
        Text {
            module,
            language,
            scope: Vec::new(),
            taken: HashSet::new(),
            reserved: &self.reserved,
            depth: 0,
            work: &mut self.work,
            out: &mut self.body,
        }
    }

    /// `head` gets the name of the file and returns what comes before everything else.
    pub fn finish(self, head: impl FnOnce(&str) -> String) -> Result<Source> {
        let Some(library) = self.library else {
            return cannot("everything is in the standard library");
        };
        let text = head(&library) + &self.body;
        let library = library.split('.').map(str::to_owned).collect();
        Ok(Source { library, text, declarations: self.declarations })
    }
}

/// Source that is being written, with the variables that are bound there.
#[derive(Debug)]
pub struct Text<'a> {
    pub module: &'a Module,
    language: &'static Language,
    /// Names of the bound variables, innermost last. `None` cannot be referred to.
    scope: Vec<Option<String>>,
    /// The same names, which all differ.
    taken: HashSet<String>,
    reserved: &'a HashSet<String>,
    depth: usize,
    work: &'a mut usize,
    out: &'a mut String,
}

impl Text<'_> {
    pub fn spend(&mut self, work: usize) -> Result<()> {
        spend(self.work, work)
    }

    pub fn put(&mut self, text: &str) -> Result<()> {
        self.spend(text.len())?;
        self.out.push_str(text);
        Ok(())
    }

    /// Length of what was written so far.
    pub fn len(&self) -> usize {
        self.out.len()
    }

    pub fn is_empty(&self) -> bool {
        self.out.is_empty()
    }

    /// Removes what was written after the text had this length. It still counts.
    pub fn truncate(&mut self, len: usize) {
        self.out.truncate(len);
    }

    pub fn path(&mut self, name: NameId) -> Result<String> {
        let path = self.language.path(self.module, name)?;
        self.spend(path.len())?;
        Ok(path)
    }

    /// Has to be called before each part of a term and [`leave`](Self::leave) after it.
    pub fn enter(&mut self) -> Result<()> {
        if self.depth == MAX_DEPTH {
            return Err(EmitError::Limit("terms are nested too deeply".into()));
        }
        self.depth += 1;
        Ok(())
    }

    pub fn leave(&mut self) {
        self.depth -= 1;
    }

    /// The name of a variable, by its index.
    pub fn variable(&self, index: u32) -> Result<String> {
        let at = self.scope.len().checked_sub(index as usize + 1);
        match at.and_then(|at| self.scope[at].clone()) {
            Some(name) => Ok(name),
            None => cannot("a variable without a name is used"),
        }
    }

    /// What a variable is called in the module, if it has a name of one part.
    pub fn stored_name(&self, name: NameId) -> Result<Option<&str>> {
        match self.module.names()[name.index()] {
            Name::Anonymous => Ok(None),
            Name::Str(NameId::ANONYMOUS, name) => Ok(Some(self.module.string(name))),
            _ => cannot("the name of a variable has several parts"),
        }
    }

    /// Binds more variables. Returns what [`unbind`](Self::unbind) needs.
    pub fn bind(&mut self, names: impl IntoIterator<Item = Option<String>>) -> usize {
        let len = self.scope.len();
        self.scope.extend(names);
        self.taken.extend(self.scope[len..].iter().flatten().cloned());
        len
    }

    pub fn unbind(&mut self, len: usize) {
        for name in self.scope.drain(len..).flatten() {
            self.taken.remove(&name);
        }
    }

    /// The name itself, unless it would hide another variable.
    pub fn fresh(&mut self, name: &str) -> Result<String> {
        let mut candidate = name.to_owned();
        let mut number = 0u32;
        while self.taken.contains(&candidate)
            || self.reserved.contains(&candidate)
            || self.language.keywords.contains(&&*candidate)
        {
            self.spend(candidate.len())?;
            candidate = format!("{name}{number}");
            number += 1;
        }
        Ok(candidate)
    }

    /// The name, domain and remaining type of a data parameter.
    pub fn parameter(&mut self, id: ExprId) -> Result<(String, ExprId, ExprId)> {
        let Expr::Pi { name, info: BinderInfo::Default, ty, body } = self.module.expr(id) else {
            return cannot("a data parameter must be an explicit binder");
        };
        let base = self.stored_name(name)?.unwrap_or("A").to_owned();
        self.language.check(&base)?;
        Ok((self.fresh(&base)?, ty, body))
    }

    /// The source binds the parameters once on the type. Only remove them
    /// from a constructor after comparing each one with that binder.
    pub fn constructor_body(
        &mut self,
        ctor: &Constructor,
        domains: &[ExprId],
        mode: BinderInfo,
    ) -> Result<ExprId> {
        if domains.len() != ctor.num_params as usize {
            return cannot("a constructor has the wrong number of parameters");
        }
        let mut id = ctor.head.ty;
        self.spend(domains.len())?;
        for &domain in domains {
            let Expr::Pi { ty, body, info, .. } = self.module.expr(id) else {
                return cannot("a constructor is missing a parameter");
            };
            if ty != domain || info != mode {
                return cannot("the parameters of a constructor differ from those of its type");
            }
            id = body;
        }
        Ok(id)
    }

    /// The head of an application and its arguments.
    pub fn spine(&self, mut id: ExprId) -> (ExprId, Vec<ExprId>) {
        let mut arguments = Vec::new();
        while let Expr::App(function, argument) = self.module.expr(id) {
            arguments.push(argument);
            id = function;
        }
        arguments.reverse();
        (id, arguments)
    }
}

use std::fmt;

use llvtp_ir::{Digest, Meta};

use crate::audit::PermittedAxiom;
use crate::syntax::{self, Table};
use crate::{agda, rocq};

/// A manifest that could not be read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestError {
    pub line: usize,
    pub message: String,
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "theory manifest, line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for ManifestError {}

/// One revision of a theory: what the reference implementation accepts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Revision {
    pub number: u32,
    /// What sets it apart from other revisions, for documentation.
    pub rules: Vec<String>,
}

/// A release of the reference implementation and the revision it implements.
/// The first release of a revision defines it; others have been audited.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Release {
    pub revision: u32,
    pub producer: String,
    pub version: String,
    pub commit: String,
}

/// A checker version and the revisions whose rules it is known to follow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Checker {
    pub id: String,
    pub version: String,
    pub revisions: Vec<u32>,
    /// What it accepts although the rules of those revisions forbid it. With
    /// such a gap, it is only good as a second opinion.
    pub gaps: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// A constant that checkers recognise by name and evaluate with built-in
    /// code, whatever its declaration says.
    Primitive,
    /// An axiom of the theory's standard library.
    Axiom,
}

/// What a constant must be: the semantic closure digest of the declaration
/// that introduces it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pin {
    pub name: String,
    pub role: Role,
    pub revisions: Vec<u32>,
    pub digest: Digest,
}

/// A checker version that is no longer believed for some revision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Revocation {
    pub revision: u32,
    pub checker: String,
    pub version: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    pub theory: String,
    /// Node kinds that belong to the theory.
    pub terms: Vec<String>,
    /// Declaration kinds that belong to the theory.
    pub declarations: Vec<String>,
    /// Conversion rules of all revisions, for documentation.
    pub conversion: Vec<String>,
    /// Axioms permitted unless a request says otherwise.
    pub default_axioms: Vec<String>,
    pub revisions: Vec<Revision>,
    pub releases: Vec<Release>,
    pub checkers: Vec<Checker>,
    pub pins: Vec<Pin>,
    pub revoked: Vec<Revocation>,
}

const LEAN4: &str = include_str!("../theories/lean4.toml");
const AGDA_DRAFT: &str = include_str!("../theories/agda-draft.toml");
const ROCQ_DRAFT: &str = include_str!("../theories/rocq-draft.toml");

impl Manifest {
    /// The built-in Lean 4 profile.
    pub fn lean4() -> Self {
        Self::parse(LEAN4).expect("the built-in manifest is covered by tests")
    }

    /// The built-in draft of a profile for Rocq, see [`crate::rocq`].
    pub fn rocq_draft() -> Self {
        Self::parse(ROCQ_DRAFT).expect("the built-in manifest is covered by tests")
    }

    /// The built-in draft of a profile for Agda, see [`crate::agda`].
    pub fn agda_draft() -> Self {
        Self::parse(AGDA_DRAFT).expect("the built-in manifest is covered by tests")
    }

    /// The built-in profile of this name.
    pub fn builtin(theory: &str) -> Option<Self> {
        match theory {
            "lean4" => Some(Self::lean4()),
            rocq::THEORY => Some(Self::rocq_draft()),
            agda::THEORY => Some(Self::agda_draft()),
            _ => None,
        }
    }

    pub fn parse(text: &str) -> Result<Self, ManifestError> {
        let mut tables = syntax::parse(text)?.into_iter();
        let mut top = tables.next().expect("there is always a top-level table");
        if top.integer("schema")? != 1 {
            return Err(ManifestError { line: 1, message: "unsupported schema".into() });
        }
        let mut manifest = Self {
            theory: top.string("theory")?,
            terms: top.strings("terms")?,
            declarations: top.strings("declarations")?,
            conversion: top.strings("conversion")?,
            default_axioms: top.strings("default_axioms")?,
            revisions: Vec::new(),
            releases: Vec::new(),
            checkers: Vec::new(),
            pins: Vec::new(),
            revoked: Vec::new(),
        };
        top.finish()?;
        for mut table in tables {
            manifest.read(&mut table)?;
            table.finish()?;
        }
        Ok(manifest)
    }

    fn read(&mut self, table: &mut Table) -> Result<(), ManifestError> {
        let line = table.line;
        let error = |message: String| ManifestError { line, message };
        let known = |manifest: &Self, revisions: &[u32]| {
            let unknown = revisions.iter().find(|&&number| manifest.revision(number).is_none());
            match unknown {
                None if !revisions.is_empty() => Ok(()),
                None => Err(error("no revision given".into())),
                Some(number) => Err(error(format!("revision {number} is not defined above"))),
            }
        };
        match table.name.as_str() {
            "revision" => {
                let revision =
                    Revision { number: table.integer("number")?, rules: table.strings("rules")? };
                if self.revision(revision.number).is_some() {
                    return Err(error(format!("revision {} is defined twice", revision.number)));
                }
                self.revisions.push(revision);
            }
            "release" => {
                let release = Release {
                    revision: table.integer("revision")?,
                    producer: table.string("producer")?,
                    version: table.string("version")?,
                    commit: table.string("commit")?,
                };
                known(self, &[release.revision])?;
                let same = |other: &Release| {
                    other.producer == release.producer && other.version == release.version
                };
                if self.releases.iter().any(same) {
                    let (producer, version) = (&release.producer, &release.version);
                    return Err(error(format!("release {producer} {version} is listed twice")));
                }
                self.releases.push(release);
            }
            "checker" => {
                let checker = Checker {
                    id: table.string("id")?,
                    version: table.string("version")?,
                    revisions: table.integers("revisions")?,
                    gaps: table.strings("gaps")?,
                };
                known(self, &checker.revisions)?;
                self.checkers.push(checker);
            }
            "pin" => {
                let role = match table.string("role")?.as_str() {
                    "primitive" => Role::Primitive,
                    "axiom" => Role::Axiom,
                    other => return Err(error(format!("unknown role `{other}`"))),
                };
                let digest = table.string("digest")?;
                let pin = Pin {
                    name: table.string("name")?,
                    role,
                    revisions: table.integers("revisions")?,
                    digest: digest.parse().map_err(|_| error("malformed digest".into()))?,
                };
                known(self, &pin.revisions)?;
                self.pins.push(pin);
            }
            "revoked" => {
                let revoked = Revocation {
                    revision: table.integer("revision")?,
                    checker: table.string("checker")?,
                    version: table.string("version")?,
                    reason: table.string("reason")?,
                };
                known(self, &[revoked.revision])?;
                self.revoked.push(revoked);
            }
            other => return Err(error(format!("unknown table `{other}`"))),
        }
        Ok(())
    }

    pub fn revision(&self, number: u32) -> Option<&Revision> {
        self.revisions.iter().find(|revision| revision.number == number)
    }

    /// The revision that a producer's release implements. Version and commit
    /// must both match, so that a private build does not pass for a release.
    pub fn revision_of(&self, producer: &str, version: &str, commit: &str) -> Option<u32> {
        (self.releases.iter())
            .find(|release| {
                release.producer == producer
                    && release.version == version
                    && release.commit == commit
            })
            .map(|release| release.revision)
    }

    /// The default axioms, whose statements the pins decide.
    pub fn permitted_by_default(&self) -> impl Iterator<Item = PermittedAxiom> {
        let permit = |name: &String| PermittedAxiom { name: name.clone(), digest: None };
        self.default_axioms.iter().map(permit)
    }

    /// Whether modules are of this theory and from a release that implements the
    /// revision they claim. Everything else in the metadata is what some file
    /// says, and must not decide anything.
    pub fn knows(&self, meta: &Meta) -> bool {
        let release =
            self.revision_of(&meta.producer_name, &meta.producer_version, &meta.producer_commit);
        meta.theory == self.theory && release == Some(meta.theory_revision)
    }

    /// What is known about a checker version, if it follows a revision.
    pub fn checker(&self, id: &str, version: &str, revision: u32) -> Option<&Checker> {
        self.checkers.iter().find(|entry| {
            entry.id == id && entry.version == version && entry.revisions.contains(&revision)
        })
    }

    pub fn revocation(&self, checker: &str, version: &str, revision: u32) -> Option<&Revocation> {
        self.revoked.iter().find(|entry| {
            entry.checker == checker && entry.version == version && entry.revision == revision
        })
    }

    /// The pins that apply to a revision.
    pub fn pins(&self, role: Role, revision: u32) -> impl Iterator<Item = &Pin> {
        self.pins.iter().filter(move |pin| pin.role == role && pin.revisions.contains(&revision))
    }
}

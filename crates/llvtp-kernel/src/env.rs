use std::fmt;
use std::io::BufRead;

use llvtp_ir::{Container, IrError, Limits, Module, ModuleDigests, OptionalSection, decode};
use llvtp_theory::Manifest;
use llvtp4lean::ImportError;

use crate::backend::Backend;
use crate::check::{CheckOptions, Report, check};

/// A module with its digests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loaded {
    pub module: Module,
    pub digests: ModuleDigests,
    /// Optional sections of the container the module was read from.
    pub optional: Vec<OptionalSection>,
}

/// A theory profile, resource limits and at most one module.
#[derive(Debug, Clone)]
pub struct Environment {
    manifest: Manifest,
    limits: Limits,
    loaded: Option<Loaded>,
}

#[derive(Debug)]
#[non_exhaustive]
pub enum EnvError {
    /// The environment already holds a module.
    AlreadyLoaded,
    /// The environment holds no module.
    NothingLoaded,
    Ir(IrError),
    Import(ImportError),
}

impl fmt::Display for EnvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AlreadyLoaded => write!(f, "the environment already holds a module"),
            Self::NothingLoaded => write!(f, "the environment holds no module"),
            Self::Ir(error) => write!(f, "{error}"),
            Self::Import(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for EnvError {}

impl From<IrError> for EnvError {
    fn from(error: IrError) -> Self {
        Self::Ir(error)
    }
}

impl Environment {
    pub fn new(manifest: Manifest, limits: Limits) -> Self {
        Self { manifest, limits, loaded: None }
    }

    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    pub fn loaded(&self) -> Result<&Loaded, EnvError> {
        self.loaded.as_ref().ok_or(EnvError::NothingLoaded)
    }

    /// Reads a container.
    pub fn load_container(&mut self, bytes: &[u8]) -> Result<&Loaded, EnvError> {
        self.vacant()?;
        let Container { module, optional } = decode(bytes, &self.limits)?;
        self.store(module, optional)
    }

    /// Reads a Lean 4 export.
    pub fn load_lean_export(&mut self, input: impl BufRead) -> Result<&Loaded, EnvError> {
        self.vacant()?;
        let module = llvtp4lean::import(input, &self.manifest, &self.limits);
        self.store(module.map_err(EnvError::Import)?, Vec::new())
    }

    fn vacant(&self) -> Result<(), EnvError> {
        if self.loaded.is_some() { Err(EnvError::AlreadyLoaded) } else { Ok(()) }
    }

    fn store(
        &mut self,
        module: Module,
        optional: Vec<OptionalSection>,
    ) -> Result<&Loaded, EnvError> {
        let digests = ModuleDigests::compute(&module, &self.limits)?;
        Ok(self.loaded.insert(Loaded { module, digests, optional }))
    }

    pub fn check(
        &self,
        backends: &[&dyn Backend],
        options: &CheckOptions,
    ) -> Result<Report, EnvError> {
        let loaded = self.loaded()?;
        Ok(check(&self.manifest, &loaded.module, &loaded.digests, backends, options))
    }
}

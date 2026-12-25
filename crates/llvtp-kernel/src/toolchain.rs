use std::fmt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use llvtp_ir::Meta;

use crate::process;

/// An installed Lean toolchain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Toolchain {
    root: PathBuf,
    version: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolchainError {
    pub path: PathBuf,
    pub message: String,
}

impl fmt::Display for ToolchainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Lean toolchain {}: {}", self.path.display(), self.message)
    }
}

impl std::error::Error for ToolchainError {}

/// Which toolchain provides the external checkers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Choice<'a> {
    /// What the user asked for, a version or a directory.
    Given(&'a str),
    /// The release that modules are from. This is never a path, because it was
    /// read from a file.
    Release(&'a str),
}

impl<'a> Choice<'a> {
    /// What the user asked for, or else the release that modules are from.
    pub fn new(given: Option<&'a str>, meta: &'a Meta) -> Self {
        given.map_or(Self::Release(&meta.producer_version), Self::Given)
    }

    pub fn find(self) -> Result<Toolchain, ToolchainError> {
        match self {
            Self::Given(spec) => Toolchain::find(spec),
            Self::Release(version) => Toolchain::release(version),
        }
    }
}

/// Whether this can only be a version, never a way to another directory.
fn is_version(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_digit())
        && text.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '-'))
}

impl Toolchain {
    /// Finds a toolchain by version (`4.37.0` or `v4.37.0`, as installed by
    /// elan) or by the path of its root directory. This runs a program from
    /// there, so never pass on what a file says; see [`Toolchain::release`].
    pub fn find(spec: &str) -> Result<Self, ToolchainError> {
        let version = spec.strip_prefix('v').unwrap_or(spec);
        if is_version(version) { Self::release(version) } else { Self::at(Path::new(spec)) }
    }

    /// Finds the toolchain of a release that elan has installed.
    pub fn release(version: &str) -> Result<Self, ToolchainError> {
        if !is_version(version) {
            let message = "not a version".into();
            return Err(ToolchainError { path: version.into(), message });
        }
        let elan = std::env::var_os("ELAN_HOME")
            .map(PathBuf::from)
            .or_else(|| std::env::home_dir().map(|home| home.join(".elan")));
        let name = format!("leanprover--lean4---v{version}");
        Self::at(&elan.unwrap_or_default().join("toolchains").join(name))
    }

    /// Asks the toolchain itself which release it is.
    fn at(root: &Path) -> Result<Self, ToolchainError> {
        let error = |message: String| ToolchainError { path: root.to_owned(), message };
        if !root.is_dir() {
            return Err(error("not installed".into()));
        }
        let mut command = Command::new(root.join("bin/lean"));
        command.arg("--version");
        let output = process::run(&mut command, Duration::from_secs(20))
            .map_err(|failure| error(failure.to_string()))?;
        // Lean (version 4.37.0, arm64-apple-darwin24.6.0, commit 8ace68f…, Release)
        let field = |label: &str| {
            let rest = output.stdout.split_once(label)?.1;
            Some(rest.split([',', ')']).next()?.trim().to_owned())
        };
        match (output.status.success(), field("(version "), field("commit ")) {
            (true, Some(version), Some(commit)) if commit.len() >= 12 => {
                let version = format!("{version}+{}", &commit[..12]);
                Ok(Self { root: root.to_owned(), version })
            }
            _ => Err(error(format!("unexpected version: {}", output.text()))),
        }
    }

    /// Release number and abbreviated commit, such as `4.37.0+8ace68f13a4e`.
    /// The commit tells releases from other builds with the same number.
    pub fn version(&self) -> &str {
        &self.version
    }

    pub(crate) fn has(&self, tool: &str) -> bool {
        self.root.join("bin").join(tool).is_file()
    }

    pub(crate) fn error(&self, message: impl Into<String>) -> ToolchainError {
        ToolchainError { path: self.root.clone(), message: message.into() }
    }

    /// A command for one of the toolchain's programs, with an environment that
    /// cannot lead it to another toolchain.
    pub(crate) fn command(&self, tool: &str) -> Command {
        let bin = self.root.join("bin");
        let mut command = Command::new(bin.join(tool));
        let path = std::env::join_paths([bin.as_path(), Path::new("/usr/bin"), Path::new("/bin")]);
        command.env_clear();
        command.env("PATH", path.unwrap_or_else(|_| "/usr/bin:/bin".into()));
        command.env("LEAN_SYSROOT", &self.root);
        command
    }
}

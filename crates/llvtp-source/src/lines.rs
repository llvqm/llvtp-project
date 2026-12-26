use std::fmt;
use std::io::{self, BufRead, Read};

use llvtp_ir::{IrError, Limits};
use serde::de::DeserializeOwned;

/// Why an export could not be read, and where.
#[derive(Debug)]
pub struct ImportError {
    pub line: u64,
    pub kind: ImportErrorKind,
}

impl fmt::Display for ImportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.kind)
    }
}

impl std::error::Error for ImportError {}

/// The caller can distinguish malformed input, unsupported releases and
/// resource limits without parsing a diagnostic string.
#[derive(Debug)]
pub enum ImportErrorKind {
    Io(io::Error),
    Ir(IrError),
    UnsupportedFormat { name: String, version: String },
    UnknownProducer(String),
    Format(String),
}

impl fmt::Display for ImportErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "{error}"),
            Self::Ir(error) => write!(f, "{error}"),
            Self::UnsupportedFormat { name, version } => {
                write!(f, "unknown format {name} {version}")
            }
            Self::UnknownProducer(release) => {
                write!(f, "no theory revision is defined for {release}")
            }
            Self::Format(message) => f.write_str(message),
        }
    }
}

impl From<IrError> for ImportErrorKind {
    fn from(error: IrError) -> Self {
        Self::Ir(error)
    }
}

impl From<String> for ImportErrorKind {
    fn from(message: String) -> Self {
        Self::Format(message)
    }
}

impl From<&str> for ImportErrorKind {
    fn from(message: &str) -> Self {
        Self::Format(message.to_owned())
    }
}

/// An export with one JSON value in each line, the last of which says that it is the
/// last.
pub trait Lines {
    type Line: DeserializeOwned;

    /// Length of the longest line.
    const MAX_LINE: u64;

    fn line(&mut self, line: Self::Line) -> Result<(), ImportErrorKind>;

    /// Whether the last line was there.
    fn ended(&self) -> bool;

    /// Approximate memory in use, in bytes.
    fn memory(&self) -> u64;
}

fn next_line(input: &mut impl BufRead, max: u64, buffer: &mut Vec<u8>) -> io::Result<bool> {
    buffer.clear();
    Ok(input.take(max.saturating_add(1)).read_until(b'\n', buffer)? > 0)
}

pub fn read<L: Lines>(
    lines: &mut L,
    limits: &Limits,
    mut input: impl BufRead,
) -> Result<(), ImportError> {
    let (mut line, mut buffer) = (0, Vec::new());
    let mut go = |line: &mut u64| -> Result<(), ImportErrorKind> {
        loop {
            *line += 1;
            let more = next_line(&mut input, L::MAX_LINE, &mut buffer);
            if !more.map_err(ImportErrorKind::Io)? {
                break;
            }
            if buffer.len() as u64 > L::MAX_LINE {
                return Err(IrError::Limit { what: "export line bytes", limit: L::MAX_LINE }.into());
            }
            if buffer.pop() != Some(b'\n') {
                return Err("the line has no end (expected a newline)".into());
            }
            if lines.ended() {
                return Err("there is something after the end".into());
            }
            lines.line(serde_json::from_slice(&buffer).map_err(|error| error.to_string())?)?;
            if lines.memory() > limits.memory {
                return Err(IrError::Limit { what: "memory", limit: limits.memory }.into());
            }
        }
        if lines.ended() { Ok(()) } else { Err("the export is not complete".into()) }
    };
    go(&mut line).map_err(|kind| ImportError { line, kind })
}

/// Identifiers are given in order, so that each means only one thing.
pub fn push<T>(table: &mut Vec<T>, id: u32, entry: T) -> Result<(), ImportErrorKind> {
    if id as usize != table.len() {
        return Err(format!("expected identifier {}, found {id}", table.len()).into());
    }
    table.push(entry);
    Ok(())
}

pub fn get<T: Copy>(table: &[T], id: u32, what: &str) -> Result<T, ImportErrorKind> {
    table.get(id as usize).copied().ok_or_else(|| format!("{what} {id} is not defined yet").into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Default)]
    struct Records(bool);

    impl Lines for Records {
        type Line = bool;
        const MAX_LINE: u64 = 6;

        fn line(&mut self, line: bool) -> Result<(), ImportErrorKind> {
            self.0 = line;
            Ok(())
        }

        fn ended(&self) -> bool {
            self.0
        }

        fn memory(&self) -> u64 {
            0
        }
    }

    #[test]
    fn line_limits_include_the_newline_and_distinguish_truncation() {
        let parse = |text: &str| read(&mut Records::default(), &Limits::default(), text.as_bytes());
        parse("false\ntrue\n").unwrap();
        let long = parse("false\nfalse \ntrue\n").unwrap_err();
        assert_eq!(long.line, 2);
        assert!(matches!(long.kind, ImportErrorKind::Ir(IrError::Limit { limit: 6, .. })));
        let short = parse("false\ntrue").unwrap_err();
        assert_eq!(short.line, 2);
        assert!(matches!(short.kind, ImportErrorKind::Format(_)));
    }
}

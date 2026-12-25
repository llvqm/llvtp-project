use std::fmt;
use std::io::{self, BufRead, Read};

use llvtp_ir::{IrError, Limits};
use serde::de::DeserializeOwned;

/// Why an export could not be read, and where.
#[derive(Debug)]
pub struct ImportError {
    pub line: u64,
    pub message: String,
}

impl fmt::Display for ImportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for ImportError {}

/// An export with one JSON value in each line, the last of which says that it is the
/// last.
pub trait Lines {
    type Line: DeserializeOwned;

    /// Length of the longest line.
    const MAX_LINE: u64;

    fn line(&mut self, line: Self::Line) -> Result<(), String>;

    /// Whether the last line was there.
    fn ended(&self) -> bool;

    /// Approximate memory in use, in bytes.
    fn memory(&self) -> u64;
}

fn next_line(input: &mut impl BufRead, max: u64, buffer: &mut Vec<u8>) -> io::Result<bool> {
    buffer.clear();
    Ok(input.take(max + 1).read_until(b'\n', buffer)? > 0)
}

pub fn read<L: Lines>(
    lines: &mut L,
    limits: &Limits,
    mut input: impl BufRead,
) -> Result<(), ImportError> {
    let (mut line, mut buffer) = (0, Vec::new());
    let mut go = |line: &mut u64| {
        loop {
            *line += 1;
            let more = next_line(&mut input, L::MAX_LINE, &mut buffer);
            if !more.map_err(|error| error.to_string())? {
                break;
            }
            if buffer.pop() != Some(b'\n') {
                return Err("the line is too long or has no end".into());
            }
            if lines.ended() {
                return Err("there is something after the end".into());
            }
            lines.line(serde_json::from_slice(&buffer).map_err(|error| error.to_string())?)?;
            if lines.memory() > limits.memory {
                return Err(IrError::Limit { what: "memory", limit: limits.memory }.to_string());
            }
        }
        if lines.ended() { Ok(()) } else { Err("the export is not complete".into()) }
    };
    go(&mut line).map_err(|message| ImportError { line, message })
}

/// Identifiers are given in order, so that each means only one thing.
pub fn push<T>(table: &mut Vec<T>, id: u32, entry: T) -> Result<(), String> {
    if id as usize != table.len() {
        return Err(format!("expected identifier {}, found {id}", table.len()));
    }
    table.push(entry);
    Ok(())
}

pub fn get<T: Copy>(table: &[T], id: u32, what: &str) -> Result<T, String> {
    table.get(id as usize).copied().ok_or_else(|| format!("{what} {id} is not defined yet"))
}

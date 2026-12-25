use std::fmt;
use std::io::{self, Read};

use crate::decode::{Container, container_len, decode};
use crate::encode::HEADER_LEN;
use crate::error::IrError;
use crate::limits::Limits;

/// Why the next container could not be read.
#[derive(Debug)]
pub enum ReadError {
    Io(io::Error),
    Ir(IrError),
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "{error}"),
            Self::Ir(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for ReadError {}

impl From<io::Error> for ReadError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

impl From<IrError> for ReadError {
    fn from(error: IrError) -> Self {
        Self::Ir(error)
    }
}

/// Reads containers that follow each other in one file, one at a time.
///
/// Nothing in a file says how many there should be. A file that ends between
/// two containers reads as a shorter library, whose digest is another one.
#[derive(Debug)]
pub struct Containers<R> {
    input: R,
    limits: Limits,
}

impl<R: Read> Containers<R> {
    pub fn new(input: R, limits: Limits) -> Self {
        Self { input, limits }
    }

    /// Returns `None` at the end of the input.
    pub fn read_next(&mut self) -> Result<Option<Container>, ReadError> {
        let mut bytes = Vec::with_capacity(HEADER_LEN);
        (&mut self.input).take(HEADER_LEN as u64).read_to_end(&mut bytes)?;
        if bytes.is_empty() {
            return Ok(None);
        }
        let len = container_len(&bytes, &self.limits)?;
        // Grows with what is really there, whatever the header says.
        (&mut self.input).take(len.saturating_sub(bytes.len() as u64)).read_to_end(&mut bytes)?;
        Ok(Some(decode(&bytes, &self.limits)?))
    }
}

use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};

/// A file that appears under its name only when it is complete. Until then an
/// older file of that name stays as it is.
#[derive(Debug)]
pub struct Output {
    writer: Option<BufWriter<File>>,
    /// Where the contents are until they are complete, if not in `path`.
    partial: Option<PathBuf>,
    path: PathBuf,
}

impl Output {
    pub fn create(path: impl AsRef<Path>) -> io::Result<Self> {
        // Replace what a link refers to, not the link.
        let path = path.as_ref();
        let path = fs::canonicalize(path).unwrap_or_else(|_| path.to_owned());
        let existing = fs::metadata(&path).ok();
        // Something like `/dev/null` cannot be replaced.
        if existing.as_ref().is_some_and(|existing| !existing.is_file()) {
            let file = File::options().write(true).open(&path)?;
            return Ok(Self { writer: Some(BufWriter::new(file)), partial: None, path });
        }
        let (partial, file) = create_beside(&path)?;
        let mut output = Self { writer: None, partial: Some(partial), path };
        if let Some(existing) = existing {
            file.set_permissions(existing.permissions())?;
        }
        output.writer = Some(BufWriter::with_capacity(1 << 20, file));
        Ok(output)
    }

    /// Writes a complete file.
    pub fn save(path: impl AsRef<Path>, bytes: &[u8]) -> io::Result<()> {
        let mut output = Self::create(path)?;
        output.write_all(bytes)?;
        output.finish()
    }

    /// Puts the file in its place.
    pub fn finish(mut self) -> io::Result<()> {
        let writer = self.writer.take().expect("only taken here");
        drop(writer.into_inner().map_err(io::IntoInnerError::into_error)?);
        if let Some(partial) = &self.partial {
            fs::rename(partial, &self.path)?;
            self.partial = None;
        }
        Ok(())
    }

    fn writer(&mut self) -> &mut BufWriter<File> {
        self.writer.as_mut().expect("present until finished")
    }
}

fn create_beside(path: &Path) -> io::Result<(PathBuf, File)> {
    let name = path.file_name().ok_or(io::ErrorKind::InvalidFilename)?;
    for number in 0u32.. {
        let mut partial = name.to_owned();
        partial.push(format!(".partial-{}-{number}", std::process::id()));
        let partial = path.with_file_name(partial);
        match File::create_new(&partial) {
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            result => return result.map(|file| (partial, file)),
        }
    }
    Err(io::ErrorKind::AlreadyExists.into())
}

impl Write for Output {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.writer().write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.writer().flush()
    }
}

impl Drop for Output {
    fn drop(&mut self) {
        if let Some(partial) = &self.partial {
            let _ = fs::remove_file(partial);
        }
    }
}

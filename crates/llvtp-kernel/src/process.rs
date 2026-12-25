//! Running checkers as child processes.

use std::fmt;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::{Duration, Instant};

/// Output beyond this is read but not kept.
const MAX_OUTPUT: usize = 64 << 10;

pub(crate) struct Output {
    pub status: ExitStatus,
    pub stdout: String,
    pub stderr: String,
}

impl Output {
    /// Both streams, for messages.
    pub fn text(&self) -> String {
        format!("{}\n{}", self.stdout.trim(), self.stderr.trim()).trim().to_owned()
    }
}

#[derive(Debug)]
pub(crate) enum RunError {
    Start(io::Error),
    Wait(io::Error),
    Timeout(Duration),
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Start(error) => write!(f, "cannot start: {error}"),
            Self::Wait(error) => write!(f, "cannot wait for the process: {error}"),
            Self::Timeout(limit) => write!(f, "no answer within {} s", limit.as_secs_f64()),
        }
    }
}

/// Runs a command to its end or kills it at the time limit.
///
/// The child gets no input. Writing to a pipe whose reader has exited raises
/// SIGPIPE, which would end a host program that is not written in Rust.
pub(crate) fn run(command: &mut Command, timeout: Duration) -> Result<Output, RunError> {
    let start = Instant::now();
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(RunError::Start)?;
    let stdout = child.stdout.take().expect("stdout is piped");
    let stderr = child.stderr.take().expect("stderr is piped");
    std::thread::scope(|scope| {
        let stdout = scope.spawn(|| read_head(stdout));
        let stderr = scope.spawn(|| read_head(stderr));
        let mut pause = Duration::from_millis(1);
        let status = loop {
            match child.try_wait() {
                Ok(Some(status)) => break Ok(status),
                Ok(None) if start.elapsed() < timeout => {
                    std::thread::sleep(pause);
                    pause = (pause * 2).min(Duration::from_millis(20));
                }
                failed => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break Err(match failed {
                        Err(error) => RunError::Wait(error),
                        Ok(_) => RunError::Timeout(timeout),
                    });
                }
            }
        };
        let [stdout, stderr] =
            [stdout, stderr].map(|stream| stream.join().expect("reading does not panic"));
        Ok(Output { status: status?, stdout, stderr })
    })
}

fn read_head(mut stream: impl Read) -> String {
    let mut head = Vec::new();
    let mut chunk = [0; 4096];
    while let Ok(len @ 1..) = stream.read(&mut chunk) {
        let keep = len.min(MAX_OUTPUT - head.len());
        head.extend_from_slice(&chunk[..keep]);
    }
    String::from_utf8_lossy(&head).into_owned()
}

/// A private directory that is removed when dropped.
#[derive(Debug)]
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new() -> io::Result<Self> {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        loop {
            let number = NEXT.fetch_add(1, Ordering::Relaxed);
            let name = format!("llvtp-{}-{number}", std::process::id());
            let path = std::env::temp_dir().join(name);
            // Creation fails if the path exists, so nobody else's directory
            // or link is ever used.
            match builder.create(&path) {
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                result => return result.map(|()| Self(path)),
            }
        }
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

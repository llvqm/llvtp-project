//! Running checkers as child processes.

use std::fmt;
use std::fs::File;
use std::io::{self, Read};
use std::process::{Child, Command, ExitStatus, Stdio};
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
    run_with(command.stdout(Stdio::piped()), timeout)
}

/// Like [`run`], but standard output goes to a file, where nothing of it is lost.
pub(crate) fn run_into(
    command: &mut Command,
    file: File,
    timeout: Duration,
) -> Result<Output, RunError> {
    run_with(command.stdout(file), timeout)
}

fn run_with(command: &mut Command, timeout: Duration) -> Result<Output, RunError> {
    let start = Instant::now();
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(command, 0);
    let mut child =
        command.stdin(Stdio::null()).stderr(Stdio::piped()).spawn().map_err(RunError::Start)?;
    let stdout = child.stdout.take();
    let stderr = child.stderr.take().expect("stderr is piped");
    // A descendant could even leave the process group and keep a pipe open.
    #[cfg(unix)]
    {
        use rustix::io::ioctl_fionbio;
        let result = ioctl_fionbio(&stderr, true)
            .and_then(|()| stdout.iter().try_for_each(|stream| ioctl_fionbio(stream, true)));
        if let Err(error) = result {
            stop(&mut child);
            return Err(RunError::Start(error.into()));
        }
    }
    let stdout = std::thread::spawn(move || match stdout {
        Some(stream) => read_head(stream, start, timeout),
        None => Ok(String::new()),
    });
    let stderr = std::thread::spawn(move || read_head(stderr, start, timeout));
    let mut pause = Duration::from_millis(1);
    let error = loop {
        let remaining = timeout.saturating_sub(start.elapsed());
        if remaining.is_zero() {
            break RunError::Timeout(timeout);
        }
        // Keep the leader's PID reserved until both pipes close. A wrapper can
        // exit first, leaving us with a process group that still needs killing.
        if stdout.is_finished() && stderr.is_finished() {
            match child.try_wait() {
                Ok(Some(status)) => {
                    let [stdout, stderr] = [stdout, stderr]
                        .map(|reader| reader.join().expect("reading does not panic"));
                    return Ok(Output { status, stdout: stdout?, stderr: stderr? });
                }
                Ok(None) => {}
                Err(error) => break RunError::Wait(error),
            }
        }
        std::thread::sleep(pause.min(remaining));
        pause = (pause * 2).min(Duration::from_millis(20));
    };
    stop(&mut child);
    // Unix readers use nonblocking pipes and the same deadline. Finish both
    // threads before returning control to a host that may unload the library.
    #[cfg(unix)]
    for reader in [stdout, stderr] {
        let _ = reader.join();
    }
    Err(error)
}

fn stop(child: &mut Child) {
    #[cfg(unix)]
    {
        use rustix::process::{Pid, Signal, kill_process_group};
        let _ = kill_process_group(Pid::from_child(child), Signal::KILL);
    }
    let _ = child.kill();
    let _ = child.wait();
}

fn read_head(mut stream: impl Read, start: Instant, timeout: Duration) -> Result<String, RunError> {
    let mut head = Vec::new();
    let mut chunk = [0; 4096];
    let mut pause = Duration::from_millis(1);
    while start.elapsed() < timeout {
        match stream.read(&mut chunk) {
            Ok(0) => return Ok(String::from_utf8_lossy(&head).into_owned()),
            Ok(len) => {
                let keep = len.min(MAX_OUTPUT - head.len());
                head.extend_from_slice(&chunk[..keep]);
                pause = Duration::from_millis(1);
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                std::thread::sleep(pause);
                pause = (pause * 2).min(Duration::from_millis(10));
            }
            Err(error) => return Err(RunError::Wait(error)),
        }
    }
    Err(RunError::Timeout(timeout))
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use llvtp4lean::TempDir;

    #[test]
    fn timeout_stops_the_wrappers_children() {
        let dir = TempDir::new().unwrap();
        let mut command = Command::new("/bin/sh");
        command.current_dir(dir.path()).args([
            "-c",
            "(echo ready > started; sleep 2; echo done > finished) & sleep 10; exit 0",
        ]);
        let start = Instant::now();
        let result = run(&mut command, Duration::from_secs(1));
        assert!(matches!(result, Err(RunError::Timeout(_))));
        assert!(start.elapsed() < Duration::from_secs(5));
        assert!(dir.path().join("started").exists());
        std::thread::sleep(Duration::from_secs(2));
        assert!(!dir.path().join("finished").exists());
    }

    #[test]
    fn an_exited_wrapper_can_leave_stderr_open() {
        let dir = TempDir::new().unwrap();
        let file = File::create_new(dir.path().join("out")).unwrap();
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "sleep 10 & exit 0"]);
        let start = Instant::now();
        let result = run_into(&mut command, file, Duration::from_secs(1));
        assert!(matches!(result, Err(RunError::Timeout(_))));
        assert!(start.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn both_pipes_are_drained_past_the_capture_limit() {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "dd if=/dev/zero bs=1024 count=256 2>/dev/null; echo done >&2"]);
        let output = run(&mut command, Duration::from_secs(20)).unwrap();
        assert!(output.status.success());
        assert_eq!(output.stdout.len(), MAX_OUTPUT);
        assert_eq!(output.stderr, "done\n");
    }
}

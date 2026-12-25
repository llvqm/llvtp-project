//! The `llvtp` command-line tool.
#![forbid(unsafe_code)]

mod args;
mod commands;

use std::process::ExitCode;

const USAGE: &str = "\
Usage: llvtp COMMAND

  import EXPORT -o FILE              Convert a Lean export (or `-`) to a container
  export FILE [-o EXPORT]            Convert a container back to a Lean export
  check FILE [OPTIONS]               Check all proofs of a module
  certificate FILE CERTIFICATE       Check that a certificate still applies
  info FILE [--decl NAME]...         Show a module or some of its declarations
  diff OLD NEW                       Compare the declarations of two modules

FILE, OLD and NEW may be containers or Lean exports.

Options of `check`:
  --backend leanchecker|nanoda       Checker to use; may be repeated
  --cross-check                      Use all checkers and require agreement
  --toolchain VERSION|DIR            Lean toolchain that provides the checkers;
                                     by default the one that produced the module
  --require NAME                     Fail unless this constant is present
  --axiom NAME[=DIGEST]              Permit another axiom
  --no-default-axioms                Permit only axioms given with --axiom
  --allow-other-revision             Accept a checker of another theory revision
  --timeout SECONDS                  Time limit for each checker (default 600)
  --certificate FILE                 Write a certificate if accepted

Exit status: 0 success, 1 not accepted or different, 2 usage error, 3 other error.
";

fn main() -> ExitCode {
    match commands::run(std::env::args().skip(1).collect()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(commands::Error::Usage(message)) => {
            eprintln!("llvtp: {message}\n\n{USAGE}");
            ExitCode::from(2)
        }
        Err(commands::Error::Failed(message)) => {
            eprintln!("llvtp: {message}");
            ExitCode::from(3)
        }
    }
}

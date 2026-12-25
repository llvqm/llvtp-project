//! Tests the shared library from outside, through the C header.

use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn run(command: &mut Command) -> String {
    let output = command.output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{command:?}: {}\n{text}{errors}", output.status);
    text
}

/// Builds the shared library and returns the directory it is in. `cargo test`
/// by itself builds only what Rust tests link against.
fn library_dir() -> PathBuf {
    let target = Path::new(env!("CARGO_TARGET_TMPDIR")).parent().unwrap();
    run(Command::new(env!("CARGO"))
        .args(["build", "--offline", "--quiet", "--package", "llvtp-capi", "--target-dir"])
        .arg(target));
    target.join("debug")
}

fn library(dir: &Path) -> PathBuf {
    let name = if cfg!(target_os = "macos") { "libllvtp.dylib" } else { "libllvtp.so" };
    dir.join(name)
}

#[test]
fn c_client_works() {
    c_client("smoke", &root().join("include"));
}

/// A client that was compiled when ABI 1.0 was frozen still works.
#[test]
fn c_client_of_abi_1_0_works() {
    c_client("smoke-1.0", &root().join("../../tests/abi/1.0"));
}

fn c_client(name: &str, include: &Path) {
    let dir = library_dir();
    let program = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    run(Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-I"])
        .arg(include)
        .arg(root().join("tests/c/smoke.c"))
        .arg(library(&dir))
        .arg(format!("-Wl,-rpath,{}", dir.display()))
        .arg("-o")
        .arg(&program));
    let scratch = llvtp4lean::TempDir::new().unwrap();
    let fixtures = root().join("../../tests/fixtures");
    let installed = llvtp_kernel::Toolchain::find("4.37.1");
    if std::env::var_os("LLVTP_REQUIRE_TOOLCHAINS").is_some() {
        installed.as_ref().unwrap();
    }
    if let Err(error) = &installed {
        eprintln!("SKIPPED checking proofs: {error}");
    }
    run(Command::new(program)
        .arg(fixtures.join("core-4.37.1.ndjson"))
        .arg(fixtures.join("forged-nat-add.ndjson"))
        .arg(if installed.is_ok() { "4.37.1" } else { "-" })
        .arg(scratch.path().join("scratch.llvtp")));
}

#[test]
fn header_is_valid_cpp() {
    run(Command::new("c++")
        .args(["-std=c++17", "-Wall", "-Wextra", "-Werror", "-pedantic", "-fsyntax-only", "-x"])
        .arg("c++")
        .arg(root().join("include/llvtp.h")));
}

/// `abi/v1.symbols` lists every status and function. Entries may be added;
/// changing or removing one breaks clients.
#[test]
fn abi_matches_its_record() {
    let statuses = llvtp::STATUSES.iter().map(|(name, value)| format!("status {name} {value}"));
    let nm = if cfg!(target_os = "macos") { "-gU" } else { "-gD" };
    let mut arguments = vec![nm];
    if !cfg!(target_os = "macos") {
        arguments.push("--defined-only");
    }
    let symbols = run(Command::new("nm").args(arguments).arg(library(&library_dir())));
    let mut functions: Vec<String> = (symbols.lines())
        .filter_map(|line| line.split_whitespace().last())
        .map(|name| if cfg!(target_os = "macos") { &name[1..] } else { name })
        .map(|name| format!("function {name}"))
        .collect();
    functions.sort_unstable();
    let found: Vec<String> = statuses.chain(functions.iter().cloned()).collect();
    let recorded = std::fs::read_to_string(root().join("abi/v1.symbols")).unwrap();
    let recorded: Vec<&str> = recorded.lines().filter(|line| !line.starts_with('#')).collect();
    assert_eq!(found, recorded, "found:\n{}", found.join("\n"));

    // The header declares the same things.
    let header = std::fs::read_to_string(root().join("include/llvtp.h")).unwrap();
    let words = |line: &str| line.split_whitespace().map(str::to_owned).collect::<Vec<_>>();
    let defined: Vec<String> = (header.lines().map(words))
        .filter(|line| line.len() == 3 && line[0] == "#define")
        .filter(|line| line[1] == "LLVTP_OK" || line[1].starts_with("LLVTP_E_"))
        .map(|line| format!("status {} {}", line[1], line[2]))
        .collect();
    let mut declared: Vec<String> = (header.lines())
        .filter_map(|line| line.strip_prefix("llvtp_status "))
        .filter_map(|line| Some(format!("function {}", line.split_once('(')?.0)))
        .collect();
    declared.sort_unstable();
    assert_eq!([defined, declared].concat(), recorded);
}

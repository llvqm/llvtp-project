//! Tests the shared library from outside, through the C header.

use std::path::{Path, PathBuf};
use std::process::Command;

/// The Lean releases that the ABI is tested with.
const VERSIONS: [&str; 3] = ["4.35.0", "4.36.0", "4.37.0"];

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
        .args([
            "build",
            "--offline",
            "--locked",
            "--quiet",
            "--package",
            "llvtp-capi",
            "--target-dir",
        ])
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

fn symbols(path: &str) -> Vec<String> {
    let text = std::fs::read_to_string(root().join(path)).unwrap();
    text.lines().filter(|line| !line.starts_with('#')).map(str::to_owned).collect()
}

/// Whatever a client of ABI 1.0 can use still exists, with the same values.
#[test]
fn symbols_of_abi_1_0_are_kept() {
    let (recorded, now) = (symbols("../../tests/abi/1.0/v1.symbols"), symbols("abi/v1.symbols"));
    assert!(recorded.len() > 30);
    for symbol in recorded {
        assert!(now.contains(&symbol), "{symbol} is gone");
    }
}

fn compile(name: &str, include: &Path, source: &str) -> PathBuf {
    let dir = library_dir();
    let program = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    run(Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-I"])
        .arg(include)
        .arg(root().join("tests/c").join(source))
        .arg(library(&dir))
        .arg(format!("-Wl,-rpath,{}", dir.display()))
        .arg("-o")
        .arg(&program));
    program
}

fn c_client(name: &str, include: &Path) {
    let program = compile(name, include, "smoke.c");
    let scratch = llvtp4lean::TempDir::new().unwrap();
    let fixtures = root().join("../../tests/fixtures");
    std::thread::scope(|scope| {
        for version in VERSIONS {
            let (program, scratch, fixtures) = (&program, &scratch, &fixtures);
            scope.spawn(move || {
                let installed = llvtp_kernel::Toolchain::find(version);
                if std::env::var_os("LLVTP_REQUIRE_TOOLCHAINS").is_some() {
                    installed.as_ref().unwrap();
                }
                if let Err(error) = &installed {
                    eprintln!("SKIPPED checking proofs: {error}");
                }
                run(Command::new(program)
                    .arg(fixtures.join(format!("core-{version}.ndjson")))
                    .arg(fixtures.join("forged-nat-add.ndjson"))
                    .arg(if installed.is_ok() { version } else { "-" })
                    .arg(scratch.path().join(version)));
            });
        }
    });
}

#[test]
fn symbols_of_abi_1_1_are_kept() {
    let recorded = symbols("../../tests/abi/1.1/v1.symbols");
    let now = symbols("abi/v1.symbols");
    assert!(recorded.len() > symbols("../../tests/abi/1.0/v1.symbols").len());
    for symbol in recorded {
        assert!(now.contains(&symbol), "{symbol} is gone");
    }
}

#[cfg(unix)]
#[test]
fn c_clients_of_abi_1_1_can_select_the_prover() {
    let project = root().join("../..").canonicalize().unwrap();
    let reference = project.join("tests/abi/1.1");
    let scratch = llvtp4lean::TempDir::new().unwrap();
    let clients = [
        compile("profiles-1.1", &reference, "profiles.c"),
        compile("profiles", &root().join("include"), "profiles.c"),
    ];
    let home = std::env::home_dir().unwrap_or_default();
    for (theory, other, variable, default, required) in [
        ("rocq", "agda", "ROCQ_PREFIX", ".opam/llvtp-rocq-9.3.1", "LLVTP_REQUIRE_ROCQ"),
        ("agda", "rocq", "AGDA_PREFIX", ".local/share/llvtp/agda-2.9.0", "LLVTP_REQUIRE_AGDA"),
    ] {
        let prefix = std::env::var_os(variable).map_or_else(|| home.join(default), PathBuf::from);
        let installed = prefix.join("bin").join(theory).is_file();
        let mut exporter = "";
        let tools = if installed {
            let link = scratch.path().join(theory);
            std::os::unix::fs::symlink(prefix.canonicalize().unwrap(), link).unwrap();
            if theory == "rocq" {
                run(&mut Command::new(project.join("scripts/rocq_exporter.sh")));
                exporter = "exporter";
                std::os::unix::fs::symlink(
                    project.join("target/rocq-exporter"),
                    scratch.path().join(exporter),
                )
                .unwrap();
            }
            theory
        } else {
            assert!(
                std::env::var_os(required).is_none(),
                "missing {theory} in {}",
                prefix.display()
            );
            eprintln!("SKIPPED checking proofs with {theory} through C");
            "-"
        };
        for client in &clients {
            run(Command::new(client)
                .current_dir(scratch.path())
                .env("LLVTP_ROCQ_EXPORTER", exporter)
                .arg(theory)
                .arg(project.join(format!("tests/fixtures/{theory}/lists.ndjson")))
                .arg(reference.join(format!("{theory}-lists.llvtp")))
                .arg(reference.join(format!("{theory}-lists.cert")))
                .arg(reference.join(format!("{other}-lists.llvtp")))
                .arg(reference.join(format!("{other}-lists.cert")))
                .arg("source")
                .arg(tools)
                .arg(exporter));
        }
    }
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
    let listed = run(Command::new("nm").args(arguments).arg(library(&library_dir())));
    let mut functions: Vec<String> = (listed.lines())
        .filter_map(|line| line.split_whitespace().last())
        .map(|name| if cfg!(target_os = "macos") { &name[1..] } else { name })
        .map(|name| format!("function {name}"))
        .collect();
    functions.sort_unstable();
    let found: Vec<String> = statuses.chain(functions.iter().cloned()).collect();
    let recorded = symbols("abi/v1.symbols");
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

# LLVTP

LLVTP (Low-Level Virtual Theorem Prover) stores proofs in canonical,
content-addressed modules. A module exported today should stay readable,
identifiable and checkable after the prover that wrote it has moved on.

| Theory | Reference releases | How proofs are checked |
|---|---|---|
| [`lean4`](docs/lean4-profile.md), revisions 1 and 3 | Lean 4.35.0, 4.36.0 and 4.37.0 | `leanchecker`, LLVTP's own checker, `nanoda` or all three |
| [`rocq`](docs/rocq-profile.md), revision 1 | Rocq 9.3.1 | Compile regenerated source, run `rocqchk`, export and compare |
| [`agda`](docs/agda-profile.md), revision 1 | Agda 2.9.0 | Check regenerated source with `--safe --without-K --double-check`, export and compare |

Rocq and Agda cover equality, induction, structural recursion and uniform
data parameters in `Set`, including lists and options. Each profile has a
[defined scope](docs/theory-abi.md#revisions) and its own
[trust assumptions](docs/trust-boundary.md). A library belongs to one
theory and revision. LLVTP does no translation between provers.

The **container and IR remain at 1.0**. The **C ABI is 1.1** and runs clients
built with 1.0. To move files from the experimental profiles in v0.1.2,
follow the [migration guide](docs/migration-0.2.md).

The [built-in Lean checker](docs/lean4-checker.md) is written in Rust and
needs no Lean installation. It checks Lean's `Init`, `Std` and `Lean`
libraries together in 10 seconds on a 10-core Mac, and all of
[Mathlib](docs/lean4-profile.md#size) in 3 minutes. Some parts have
[verified models](docs/verification.md).

## Use

Build with Rust 1.100 or later.

```bash
cargo build --locked --release
```

Use `.llvtp` or its short form `.llp` for container files in any theory.
For example, `funext.llvtp` can be renamed to `funext.llp` without changing
its [module digest or certificate](docs/proof-abi.md#libraries).

### Lean 4

Lean is the default. An
[elan](https://github.com/leanprover/elan) toolchain of Lean 4.35.0, 4.36.0 or
4.37.0 is needed to export proofs from Lean, and for the checkers `leanchecker` and
`nanoda`, which come with it.

```bash
scripts/lean_export.sh 4.37.0 funext.ndjson Init funext
```

```bash
target/release/llvtp import funext.ndjson -o funext.llvtp
```

```bash
target/release/llvtp check funext.llvtp --cross-check --require funext
```

`--backend llvtp` instead of `--cross-check` runs only the checker that is built in.

A library can be spread over several files. See
[how libraries build on each other](docs/lean4-profile.md#libraries-that-build-on-each-other).

`llvtp term` answers
[questions about single terms](docs/lean4-checker.md#questions-about-single-terms): what
type a term has, whether a proof proves a statement, and whether two terms are equal by
definition.

### Rocq and Agda

Follow the setup instructions for [Rocq](docs/rocq-profile.md#setup) and
[Agda](docs/agda-profile.md#setup). The following commands check associativity
of list append from the recorded exports. A fresh export is only needed when
the source changes.

```bash
scripts/rocq_exporter.sh
export LLVTP_ROCQ_EXPORTER=target/rocq-exporter
target/release/llvtp check --theory rocq tests/fixtures/rocq/lists.ndjson \
    --toolchain "${ROCQ_PREFIX:-$HOME/.opam/llvtp-rocq-9.3.1}" --require Lists.append_assoc
target/release/llvtp check --theory agda tests/fixtures/agda/lists.ndjson \
    --toolchain "${AGDA_PREFIX:-$HOME/.local/share/llvtp/agda-2.9.0}" --require Lists.append-assoc
```

`import` converts NDJSON to a container. For these two theories, `export`
writes source. `check` calls the selected prover on source regenerated from
the stored proof. Only Lean supports `term`, `--base` and `--module-terms`.

`llvtp help` lists all commands. Programs can use the [C interface](docs/kernel-abi.md)
declared in [llvtp.h](crates/llvtp-capi/include/llvtp.h).

## Why checking an export is not enough

Lean's kernel evaluates `Nat.add` and some other constants with built-in code
that it selects by name, and it takes axioms as given. That is fine for files
that Lean itself wrote. For a file from somewhere else it is not:
[forged-nat-add.ndjson](tests/fixtures/forged-nat-add.ndjson) redefines `Nat.add`
and proves both `1 + 1 = 2` and `1 + 1 = 1`, and every checker accepts it. LLVTP compares such constants and axioms with
[pinned digests](docs/theory-abi.md#pins) first, and refuses the file.

## Documentation

- [Architecture](docs/architecture.md), [Proof ABI](docs/proof-abi.md),
  [Theory ABI](docs/theory-abi.md) and [Kernel ABI](docs/kernel-abi.md)
- Profiles for [Lean 4](docs/lean4-profile.md), [Rocq](docs/rocq-profile.md)
  and [Agda](docs/agda-profile.md)
- [Moving from the v0.1.2 profiles](docs/migration-0.2.md)
- [LLVTP's Lean checker](docs/lean4-checker.md), [kernel audit](docs/lean4-audit.md),
  [formal verification](docs/verification.md) and [wrong proofs](docs/wrong-proofs.md)
- [Trust boundary](docs/trust-boundary.md) and [roadmap](docs/roadmap.md)

## Tests

```bash
LLVTP_REQUIRE_TOOLCHAINS=1 LLVTP_REQUIRE_ROCQ=1 LLVTP_REQUIRE_AGDA=1 \
    cargo test --locked --workspace -- --show-output
scripts/results.sh
```

Without the corresponding variable, tests that need a missing prover
print a message and skip that part. [CI](.github/workflows/ci.yml)
requires all five installations on Linux x86-64 and macOS arm64. It
compares exports, regenerated source, containers, digests and certificates
byte for byte and exercises clients of both C ABI versions.

## License

Apache-2.0

# LLVTP

LLVTP (Low-Level Virtual Theorem Prover) is a common layer below theorem
provers, in the way LLVM is a common layer below compilers. Its first goal is a
**stable ABI for proofs**: a module exported today should stay readable,
identifiable and checkable when the prover that wrote it has moved on.

It stores Lean 4 exports in canonical, content-addressed modules and checks them with
its own type checker, with existing Lean kernels, or with all of them. The
[checker](docs/lean4-checker.md) is written in Rust and needs no Lean installation. It
checks Lean's `Init`, `Std` and `Lean` libraries together in 10 seconds on a 10-core
Mac, and all of [Mathlib](docs/lean4-profile.md#size) in 3 minutes. Models of some of
its parts are [proved to be right](docs/verification.md).

The container format, the theory revisions and the C interface are frozen as
**ABI 1.0**. It is tested with Lean 4.35.0, 4.36.0 and 4.37.0 on Linux (x86-64) and
macOS (arm64).

```
Lean 4 export ──> llvtp4lean ──> LLVTP IR ──> .llvtp container
                                    │
                                  audit      axioms and built-in constants
                                    │
                        ┌───────────┼───────────┐
                   leanchecker    llvtp      nanoda
```

## Use

Rust 1.100 or later is needed to build. An
[elan](https://github.com/leanprover/elan) toolchain of Lean 4.35.0, 4.36.0 or
4.37.0 is needed to export proofs from Lean, and for the checkers `leanchecker` and
`nanoda`, which come with it.

```bash
cargo build --release
```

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

`llvtp help` lists all commands. Programs can use the C interface in
[llvtp.h](crates/llvtp-capi/include/llvtp.h).

## Why checking an export is not enough

Lean's kernel evaluates `Nat.add` and some other constants with built-in code
that it selects by name, and it takes axioms as given. That is fine for files
that Lean itself wrote. For a file from somewhere else it is not:
[forged-nat-add.ndjson](tests/fixtures/forged-nat-add.ndjson) redefines `Nat.add`
and proves both `1 + 1 = 2` and `1 + 1 = 1`, and every checker accepts it. LLVTP compares such constants and axioms with
[pinned digests](docs/theory-abi.md#pins) first, and refuses the file.

## Documentation

- [Architecture](docs/architecture.md): the three ABIs and the crates
- [Proof ABI](docs/proof-abi.md): IR, digests and the container format
- [Theory ABI](docs/theory-abi.md): revisions, pins, axioms, certificates, revocation
- [Kernel ABI](docs/kernel-abi.md): the C interface
- [Lean 4 profile](docs/lean4-profile.md): how Lean exports are read and checked
- [Draft profile for Rocq](docs/rocq-profile.md) and [for Agda](docs/agda-profile.md):
  experiments with proofs about equality and by induction
- [LLVTP's own checker](docs/lean4-checker.md): how it follows Lean, and questions about terms
- [Kernel audit](docs/lean4-audit.md): how the kernels of Lean 4.35.0 to 4.37.1 differ
- [Formal verification](docs/verification.md): what is proved about the checker, and what is not
- [Wrong proofs](docs/wrong-proofs.md): what the three checkers say about proofs that are wrong
- [Trust boundary](docs/trust-boundary.md): what an accepted module rests on
- [Roadmap](docs/roadmap.md)

## Tests

```bash
LLVTP_REQUIRE_TOOLCHAINS=1 cargo test --workspace
```

Without the variable, tests that need a missing Lean toolchain are skipped with
a message.

[CI](.github/workflows/ci.yml) runs them with all three toolchains on Linux (x86-64) and
macOS (arm64) for every pull request to `main`. It also checks that both systems make the
same exports, modules and certificates, byte for byte.

## License

Apache-2.0

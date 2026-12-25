# Lean 4 profile

| Revision | Lean | `leanchecker` | `nanoda` |
|---|---|---|---|
| 1 | 4.35.0 | bundled | 0.4.19 |
| 2 | 4.36.0 | bundled | 0.4.17 |
| 3 | 4.37.1 | bundled | 0.4.31 |

## Reading exports

`llvtp4lean` reads the NDJSON format of `leanexport`, version 3.1. It rejects
unknown records and keys, identifiers out of sequence, references to something
not yet defined, input that does not end with a line break, and Lean versions
without a revision.

The writer produces the same records with the tables first and the declarations
last. Reading its output gives an equal module.

### Behaviour of `leanexport`

Found with the versions above:

- It takes its library from the `lean` on `PATH`, not from its own toolchain.
- If a requested constant does not exist, it prints a panic message, leaves the
  constant out and **exits with status 0**.
- Unsafe constants, such as `lcProof`, are left out without a message.

`scripts/lean_export.sh` sets `PATH` and treats any message as an error.

## Checkers

Both run as separate processes with a time limit and an environment that contains
only their own toolchain.

They read the module from one temporary file that LLVTP writes from the IR and
deletes after the check. It is as large as the export, so checking `Init` needs
about 370 MB of temporary disk space. They get no standard input.

**leanchecker** is Lean's own kernel. It accepts any axiom and any redefinition
of built-in constants. It also accepts an export without declarations. It prints
its acceptance line even if a later comparison of the quotient constants fails, so
both the exit status and the exact output are required.

**nanoda** is an independent implementation. It checks axioms by name only and
has the same gap for built-in constants. It reports how many constants it checked,
which must equal the number in the module. It panics on incorrect declarations, so
a bug in nanoda looks like a rejection.

The files `tests/fixtures/forged-*.ndjson` demonstrate the gaps. Both checkers
accept them, and the [audit](theory-abi.md#audit) refuses them.

## Size

The whole `Init` library of Lean 4.37.1 has 61,002 declarations and 6.5 million
terms. On a 10-core Apple Silicon Mac:

| | |
|---|---|
| export | 369 MB |
| container | 70 MB |
| import | 2.0 s, 1.1 GB of memory |
| load and compute digests | 1.3 s, 1.0 GB of memory |
| check with both checkers | 35 to 45 s |

The checkers run at the same time. `leanchecker` uses one thread and takes most of
the time: 38 s when started by hand, against 15 s for `nanoda` with 4 threads.

Modules are held in memory, which will not do for Mathlib.

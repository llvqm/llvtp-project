# Lean 4 profile

| Lean | Revision | `leanchecker` | Bundled `nanoda` | Revision of `nanoda` |
|---|---|---|---|---|
| 4.35.0 | 1 | implements it | 0.4.19 | 1, with gaps |
| 4.36.0 | 1 | implements it | 0.4.17 | 1, with gaps |
| 4.37.0 | 3 | implements it | 0.4.31 | 1, with gaps |

The [audit](lean4-audit.md) explains the revisions and the gaps. `nanoda` alone is never
enough. Next to another checker, every version counts. [LLVTP's own checker](lean4-checker.md), named `llvtp`,
implements both revisions.

Other releases, including 4.37.1, are not known to LLVTP. Their exports are refused.

## Reading exports

`llvtp4lean` reads the NDJSON format of `leanexport`, version 3.1. It rejects
unknown records and keys, identifiers out of sequence, references to something
not yet defined, input that does not end with a line break, and Lean versions
without a revision.

The writer produces the same records with each module's tables before its
declarations. Entries that several modules share are written once, because
`nanoda` stops at the second copy of a name, level or term. Reading the output
gives equal modules.

### Division into modules

An export is read as a stream. A module ends with the declaration at which it has
`--module-terms` different terms (262,144 by default) and imports what it needs
from earlier ones. The division depends on nothing else, in particular not on the
memory limit, so equal input gives equal files.

Terms that several modules use are stored in each of them. Smaller modules need
less memory and more space: all of `Lean` takes 234 MB in modules of 262,144
terms, 277 MB with 65,536 and 139 MB as a single one.

### Libraries that build on each other

`leanexport` always writes everything a module depends on, so the export of `Std`
repeats what it uses of `Init`. With `--base`, this is compared and left out:

```bash
llvtp import Init.ndjson -o Init.llvtp
```

```bash
llvtp import Std.ndjson --base Init.llvtp -o Std.llvtp
```

```bash
llvtp check Init.llvtp Std.llvtp
```

### Projects with packages

The exporter finds the compiled modules of a Lake project and of its packages with
`LEAN_PATH`. An export need not be stored. This is how to import Mathlib, in the
directory of a project that uses it and has been built:

```bash
set -o pipefail
LEAN_PATH=$(lake env printenv LEAN_PATH) \
    path/to/llvtp/scripts/lean_export.sh 4.35.0 /dev/stdout Mathlib |
    llvtp import - --base Init.llvtp --base Std.llvtp --base Lean.llvtp -o Mathlib.llvtp
```

Without `pipefail` an exporter that stops early goes unnoticed.

### What varies between exports

The same Lean release does not write the same declaration the same way in every
export. Two things depend on what else is exported:

- **Binder names.** The exporter treats terms that differ only in binder names as
  equal and writes the first one it meets for all of them. `OfNat` has a recursor
  rule with a variable `val` in the export of `Init` and `ofNat` in that of `Std`.
- **Proofs of generated lemmas.** Lean proves lemmas such as `Nat.repeat.eq_def`
  in each module that needs them. If it loads several, it keeps one. In 4.35.0,
  four theorems of `Init` have another proof in the export of `Std`.

A repeated declaration therefore has to agree with the base in what others can
rely on: the statement of a theorem, everything but binder names, binder info,
hints and `all` lists otherwise. Lean itself applies the same rule to theorems
when it imports modules. The base's version is the one that is stored and checked.
Anything else is an error.

It also means that exact and closure digests from different exports can differ
where nothing of substance does. Semantic digests are not affected by names, but
are by proofs.

### Behaviour of `leanexport`

Found with the versions above:

- It takes its library from the `lean` on `PATH`, not from its own toolchain.
- If a requested constant does not exist, it prints a panic message, leaves the
  constant out and **exits with status 0**.
- Unsafe constants, such as `lcProof`, are left out without a message.

`scripts/lean_export.sh` sets `PATH` and treats any message as an error.

## Checkers

`llvtp` is part of LLVTP and has [a page of its own](lean4-checker.md). The other two
run as separate processes with a time limit and an environment that contains only their
own toolchain.

They read all modules as one export, from a temporary file that LLVTP writes from
the IR and deletes after the check. It is as large as Lean's own export, 744 MB for `Init`,
`Std` and `Lean` together. They get no standard input.

**leanchecker** is Lean's own kernel. It accepts any axiom and any redefinition
of built-in constants. It also accepts an export without declarations. It prints
its acceptance line even if a later comparison of the quotient constants fails, so
both the exit status and the exact output are required.

It adds declarations in the order in which it needs them, and this can fail for a
correct library: if the first one that uses `Quot.lift` does not mention `Quot`, it
rejects the quotient constants. This is a matter of `leanchecker` and not of the
kernel. We have seen it only with small examples made by hand, never with an export of
Lean's libraries.

**nanoda** is an independent implementation. It checks axioms by name only and
has the same gap for built-in constants. It reports how many constants it checked,
which must equal the number in the module. It panics on incorrect declarations, so
a bug in nanoda looks like a rejection. All versions that come with the supported
releases accept [a proof of `False`](wrong-proofs.md#a-proof-of-false-that-nanoda-accepts),
so it is not enough alone.

nanoda 0.4.19, which comes with Lean 4.35.0, does not finish with
`Std.Time.Week.Offset.ofMilliseconds`, even in Lean's own export of only that
constant. `--cross-check` of `Std` or `Lean` for 4.35.0 is therefore inconclusive.
Version 0.4.31 accepts it at once and implements revision 1 as well, so it can be used
in a second run:

```bash
llvtp check Init.llvtp Std.llvtp Lean.llvtp --backend llvtp --backend nanoda --toolchain 4.37.0
```

The files `tests/fixtures/forged-*.ndjson` demonstrate the gaps. All checkers
accept them, and the [audit](theory-abi.md#audit) refuses them.

## Size

The libraries of Lean 4.35.0 on a 10-core Apple Silicon Mac with the default
settings. Each builds on the ones before it, and the last column is the peak
resident size.

| | Export | New declarations | Container | Import | Memory |
|---|---|---|---|---|---|
| `Init` | 346 MB | 57,919 | 97 MB | 5 s | 650 MB |
| `Std` | 562 MB | 42,607 | 66 MB | 7 s | 720 MB |
| `Lean` | 742 MB | 63,495 | 46 MB | 9 s | 730 MB |
| `Mathlib` | 6.3 GB | 560,325 | 1.8 GB | 102 s | 1.0 GB |

`Mathlib` is commit `56a005855ea1` for Lean 4.35.0 with the eight packages it uses.
Lean's exporter needs 5 minutes and more than 10 GB of memory for it.

Checking without and with Mathlib:

| | Constants | `leanchecker` 4.35.0 | `nanoda` 0.4.31 | `llvtp` |
|---|---|---|---|---|
| `Init`, `Std`, `Lean` | 171,710 | 96 s | 28 s with 5 threads | 10 s with 8 threads |
| and `Mathlib` | 742,270 | 23 min, 9.0 GB | 173 s with 6 threads, 7.2 GB | 170 s with 8 threads, 6.7 GB |

All three accept all constants. Of the axioms only `propext`, `Classical.choice` and
`Quot.sound` are used. Other programs were running during the measurements with Mathlib,
and the time of `llvtp` varied between 2 and 5 minutes. The external checkers were
started by hand on what `llvtp export` wrote.

`llvtp check` needs `--max-memory 6G` for these modules. With the external checkers it
also needs space for a temporary file of 6.3 GB, and `leanchecker` a longer
`--timeout` than the default of 10 minutes.

## Memory

`--max-memory` (1 GiB by default) limits what LLVTP keeps in memory, as estimated
from the number of entries. Reaching it is an error; nothing is ever left out.
Terms of the export that are not needed at the moment go to a temporary file. What
stays in memory is one module, the names of the export, and about 200 bytes for
each constant.

What was imported can be read again with the same limit. Checking needs more, because
the modules are prepared for the checkers meanwhile.

It does not cover

- **the external checkers.** They hold everything at once and need more than LLVTP.
  For `llvtp` the modules are counted, but not what it makes
  [while checking](lean4-checker.md#limits).
- **memory that is free but not returned to the system.** This matters on macOS,
  whose allocator keeps large blocks. All of `Lean` can be imported with
  `--max-memory 256M`, but the process then grows to 680 MB. With
  `--module-terms 65536` as well, blocks are smaller and it stays at 170 MB.

Temporary files are in directories named `llvtp-*` in the system's temporary
directory. They are deleted at the end, but not if LLVTP is killed. External checkers that
are running then go on until they are done.

## Names in messages

Names can contain any character. In messages, `llvtp` writes characters such as a soft
hyphen as `\u{ad}`, so `prop\u{ad}ext` can be distinguished from `propext`. This applies
to control characters except tab, line and paragraph separators, the blank braille
pattern, interlinear annotation controls and characters with the
[`Default_Ignorable_Code_Point` property](https://www.unicode.org/Public/18.0.0/ucd/DerivedCoreProperties.txt).
These include direction marks and variation selectors, even after emoji.

Lines after the first of a message are indented. So a line that begins with `accepted`
is always the answer of LLVTP. The messages of the [C interface](kernel-abi.md) are
treated in the same way.

Messages show only the end of a name with more than about 1000 characters. Exports,
certificates and the list of axioms have it in full.

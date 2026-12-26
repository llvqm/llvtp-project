# Agda profile

`agda` revision 1 uses **Agda 2.9.0** with `--safe --without-K --double-check`.
The [manifest](../crates/llvtp-theory/theories/agda.toml) records the release as
`2.9.0` and `v2.9.0`. Reflection provides no build commit. Use a trusted
installation.

The [recorded examples](../tests/fixtures/agda) cover transport along
equality, induction on natural numbers and associativity of list append
with uniform type parameters. The checker needs neither the original
source nor its interface file. For v0.1.2 files use the
[migration guide](migration-0.2.md).

## Setup

Build the CLI from the repository root. Download the archive for the
current platform from [Agda 2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0).
The commands below use Apple silicon. On Linux x86-64 the file is
`Agda-v2.9.0-linux.tar.xz`. The [CI installer](../scripts/ci_provers.sh)
records and verifies the SHA-256 of both archives.

```bash
cargo build --locked --release -p llvtp-cli
export AGDA_PREFIX="$HOME/.local/share/llvtp/agda-2.9.0"
mkdir -p "$AGDA_PREFIX/bin" "$AGDA_PREFIX/share"
tar -xJf Agda-v2.9.0-macOS-arm64.tar.xz -C "$AGDA_PREFIX/bin" agda
Agda_datadir="$AGDA_PREFIX/share" "$AGDA_PREFIX/bin/agda" --setup
test -f "$AGDA_PREFIX/share/2.9.0/lib/prim/Agda/Primitive.agda"
```

Create `share` before running `--setup`. Agda otherwise falls back to the
user's data directory. The script defaults to the prefix above.

## Checking a library

[agda_export.sh](../scripts/agda_export.sh) checks the source and exports
the named roots plus their dependencies. `first` is an additional root
because the proof of associativity does not use it.

```bash
scripts/agda_export.sh lists.ndjson tests/fixtures/agda/Lists.agda first append-assoc
target/release/llvtp import --theory agda lists.ndjson -o lists.llvtp
target/release/llvtp check --theory agda lists.llvtp --toolchain "$AGDA_PREFIX" \
    --require Lists.first --require Lists.append-assoc --certificate lists.cert
target/release/llvtp certificate --theory agda lists.llvtp lists.cert
target/release/llvtp export --theory agda lists.llvtp
```

The last command prints source for `Lists.agda`. Only `check` and the
initial export script need the installation. The Agda exporter is part
of LLVTP and requires no separate plugin.

## Export format 1.0

The [reader](../crates/llvtp4agda/src/import.rs) accepts UTF-8 NDJSON with
a newline after each record, up to 16 MiB per line. One metadata record is
followed by `data` or `function` records in dependency order, then one
`end.declarations` count. A data type includes its constructors in the
same record.

```json
{"meta":{"format":{"name":"agda-export","version":"1.0"},"agda":"2.9.0"}}
```

Terms use space-separated postfix words. `v` and `c` take a variable
index or a qualified constant name. `a`, `l` and `p` stand for application,
lambda and Pi, with uppercase variants for hidden arguments. A Pi also
carries the binder name. `U z s m S` denote the level type, zero,
successor, maximum and a sort. `d` makes a dot pattern and `k` takes
a hyphen followed by the visibility of each constructor argument
(`v` visible or `h` hidden). The [reference exports](../tests/fixtures/agda)
and [compatibility files](../tests/abi/1.1) fix the translation to IR.

## What is stored

The exporter is [a program in Agda](../agda/LlvtpExport.agda), which uses reflection. It
gets the terms that Agda has after it checked a file, not the source. Normally Agda leaves
out the parameters of constructors, but it can be told to put them back.

| Agda | IR |
|---|---|
| `Level`, `lzero`, `lsuc l`, `l ⊔ m` | extension terms 1 to 4 |
| `Set l` | extension term 5 |
| `λ x → t` | extension term 6 |
| constructor in a pattern | extension term 7 |
| `.t` in a pattern | extension term 8 |
| clause | `lam` for each of its variables, and in them extension term 9 |
| function, proof | extension declaration 1 |
| data type | inductive block without recursors |

Levels are terms in Agda, and functions take them as arguments. So they are nodes, and the
levels of the IR are not used at all.

Agda's terms do not say what type the variable of a `λ` has, but its clauses do. Therefore
the `lam` of the IR is only used for clauses, and `λ` is a node with one child under one
variable. Its payload is one byte, 1 if the argument is hidden.

All other extension terms have no payload and bind zero variables.
Level and zero have no children, successor and `Set` have one, and
maximum has its two operands in order. A dot pattern has one child.
A function declaration has no payload and stores its clauses in order.

| Node | Children |
|---|---|
| constructor in a pattern | the constructor, and a pattern for each argument that is not a parameter |
| clause | a pattern for each argument, and then the result |

A variable in a pattern is a variable of the clause. Each is bound by exactly one pattern.
In `transport A F x .x refl u = u`, matching on `refl` is what makes `y` the same as `x`. This
is stored as the dot pattern `.x`.

A function may call itself in its clauses. Why this ends is not stored, because Agda finds
it out again. Nested recursion like in Ackermann's function works as well.

### Data and hidden arguments

Data types use the [shared rules for plain data](rocq-profile.md#data-types-and-recursion).
The parameters in `data List (A : Set) : Set` are explicit in the type and
hidden in its constructors. The source writer restores them once on the
declaration and checks the constructor parameter prefix before dropping it.

A Pi records argument visibility. The importer and source writer follow
transparent aliases defined by one equation without arguments, including
chains of aliases. They preserve the alias in the stored term. Hidden
applications through a variable or an arbitrary computed type remain
unsupported. The [semantic digest](proof-abi.md#digests) ignores Pi binder
visibility. The flag in an extension lambda is part of its payload.

### What is refused

The exporter refuses postulates, `abstract` definitions, unsupported
primitives, records, generated `with` auxiliaries, absurd patterns,
copatterns, pattern lambdas, literals, instance arguments, irrelevance,
erasure, `Prop`, `Setω`, partially applied level functions, mutual
definitions, and indexed families other than the pinned equality.
Agda itself limits which modules can be imported under the chosen flags.

Agda gives a generated `with` auxiliary a final name of the form
`with-` followed by digits. This spelling is reserved even if the user
writes it directly. Ordinary names such as `with-default` are supported.

The importer refuses names that are not made of ASCII letters, digits, `'` and `-`. This
includes local functions in a `where`, for which Agda makes names with `_`.

Of Agda's own library, only levels and the equality can be used. The numbers in
`Agda.Builtin.Nat` are plain data, but Agda also computes with them in ways that no
declaration shows. So no source is written for a module with them.

The [audit](theory-abi.md#audit) refuses data types that are not
[plain data](rocq-profile.md#data-types-and-recursion), except for the equality in
`Agda.Builtin.Equality`, which has a [pin](theory-abi.md#pins). It also refuses nodes that do
not have the form above.

## How it is checked

LLVTP writes explicit source and requires both steps to succeed.

1. Agda checks the source with `--safe --without-K --double-check` in an empty directory. All
   warnings are errors. There are no libraries, settings or environment variables of the
   user.
2. Another process exports the definitions of the result. Their names and semantic
   closure digests must agree with those of the module.

| Answer | Meaning |
|---|---|
| accepted | both steps succeeded |
| rejected | step 1 ended with an error about types, termination, missing cases, or a match that needs the rule K |
| inconclusive | anything else, such as a syntax error or another result in step 2 |

Settings of the original file are not stored. A proof that was made with K, with
`{-# TERMINATING #-}` or with missing cases can be exported, but the check rejects it.

Agda looks for a file `*.agda-lib` in all directories above, even with `--no-libraries`, and
reads interface files from beside it. If temporary files are in a directory that is shared
with others, they could put one there. So LLVTP puts its own file next to the source, where
the search ends.

## What to trust

- **Agda.** There is no program like `rocqchk`. With `--double-check`, Agda checks its own terms
  a second time after it elaborated the source, but by the same code in the same process.
  A mistake in Agda's rules for conversion, termination or coverage is not noticed by
  anything else.
- **The exporter and the importer**, in step 2. If one of them left something out, it would do
  so both times. Agda's reflection cannot list what a module declares, so the exporter writes
  what it is asked for and all that this needs.
- **Agda as a program.** It runs with the permissions of the user, without a sandbox or a limit
  for memory, on source that follows from the file. If LLVTP is killed, it goes on until it is
  done.
- **The library that comes with Agda.** Step 2 compares its equality with the pin.

## Tests

The [kernel tests](../crates/llvtp-kernel/tests/agda.rs) cover all three
reference libraries, multiplication, aliases, `with-default`, unsupported
generated helpers and proofs with altered clauses. The
[profile tests](../crates/llvtp-kernel/tests/profiles.rs) also check the
recorded bytes without running Agda.

```bash
LLVTP_REQUIRE_AGDA=1 cargo test --locked -p llvtp-kernel --test agda
```

CI sets this variable on both systems. Without it a missing installation
skips the checks that need Agda.

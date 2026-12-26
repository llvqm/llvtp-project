# Rocq profile

`rocq` revision 1 uses **Rocq 9.3.1** and its core library. The
[manifest](../crates/llvtp-theory/theories/rocq.toml) identifies this release by
`9.3.1` and `vo-90301`. The latter is the compiled-file version. It cannot
distinguish private builds with the same identifiers. Use a trusted installation.

The [recorded examples](../tests/fixtures/rocq) cover transport along
equality, induction on natural numbers and associativity of list append
with uniform type parameters. The checker reads a stored module without
the original source or compiled file. To reuse work from v0.1.2, follow the
[migration guide](migration-0.2.md).

## Setup

Build the CLI from the repository root. The following commands use a
separate opam switch and leave the current selection unchanged. If the
switch already exists, use its prefix and rebuild the plugin.

```bash
cargo build --locked --release -p llvtp-cli
opam switch create llvtp-rocq-9.3.1 ocaml-base-compiler.5.5.2 --no-switch
opam install --switch=llvtp-rocq-9.3.1 rocq-core.9.3.1
export ROCQ_PREFIX="$(opam var --switch=llvtp-rocq-9.3.1 prefix)"
scripts/rocq_exporter.sh
export LLVTP_ROCQ_EXPORTER="$PWD/target/rocq-exporter"
```

The [plugin](../rocq/src/llvtp_export.ml) is compiled by
[rocq_exporter.sh](../scripts/rocq_exporter.sh) outside the switch. Both Rocq
scripts default to `~/.opam/llvtp-rocq-9.3.1`. A plugin and any compiled
libraries must be rebuilt with the selected release.

## Checking a library

```bash
scripts/rocq_export.sh lists.ndjson tests/fixtures/rocq/Lists.v
target/release/llvtp import --theory rocq lists.ndjson -o lists.llvtp
target/release/llvtp check --theory rocq lists.llvtp --toolchain "$ROCQ_PREFIX" \
    --require Lists.append_assoc --certificate lists.cert
target/release/llvtp certificate --theory rocq lists.llvtp lists.cert
target/release/llvtp export --theory rocq lists.llvtp
```

The last command prints regenerated source. Save it as `Lists.v` in a
fresh directory to retain the original logical name. `check` needs both
the toolchain and exporter directories. Import, source export and
certificate validation need neither. The C interface takes the exporter
path in [theory options](kernel-abi.md#selecting-a-theory).

## Export format 1.0

The [reader](../crates/llvtp4rocq/src/ndjson.rs) accepts UTF-8 NDJSON with
a newline after each record, up to 1 MiB per line. A file begins with one
metadata record and ends with `end.declarations` counting definitions and
inductive blocks.

```json
{"meta":{"format":{"name":"rocq-export","version":"1.0"},"rocq":{"version":"9.3.1","vo":90301}}}
```

Name (`in`), level (`il`) and expression (`ie`) identifiers are consecutive
within their own tables. Name 0 is anonymous and level 0 is zero. Expression
indices begin at 0. References use earlier entries. The declaration records
are `def` and `inductive`. The [reference exports](../tests/fixtures/rocq)
and [compatibility files](../tests/abi/1.1) fix the translation to IR.

## What is stored

The exporter reads what Rocq's kernel has after a compiled file was loaded, proofs that
end in `Qed` included. It does not look at the source.

| Rocq | IR |
|---|---|
| `Prop` | `Sort 0` |
| `Set` | `Sort (succ 0)` |
| `Type@{l}` | `Sort (succ l)` |
| `match` | extension term 1 |
| `fix` | extension term 2 |
| definition, theorem | extension declaration 1 |
| inductive type | inductive block without recursors |

Children of a `match`, which has no payload:

| Child | Variables bound | |
|---|---|---|
| type | 0 | the inductive type with its parameters, without its indices |
| result | number of indices + 1 | the type of the result under the indices and then the value |
| value | 0 | what is matched |
| one for each constructor | number of its arguments | the result for this constructor |

The second one is what transport is about. In `match e in _ = y' return F y' with …`, the
result is `F` applied to variable 1, which stands for the index `y'`. If it was the outer
`y`, or `x`, this would be another term, and Rocq rejects it.

The names of these variables are not stored. Rocq's kernel does not use them, and in a
payload they would count for the [semantic digest](proof-abi.md#digests). Names under
`fun` and `forall` are kept.

Children of a `fix` are its type and, under one variable for the function itself, its value.
The payload is the zero-based number of the decreasing argument as an
unsigned 32-bit little-endian integer.

A constant has its value and then two terms `Type@{l}`, `Type@{r}` for each universe
constraint. The first payload byte is 1 for opaque and 0 for transparent. Each
constraint contributes one more byte, 0 for `l < r` and 1 for `l <= r`.

### Universes

Rocq's universes are global unless a declaration is polymorphic. They have names such as
`Transport.transport.u0`. A declaration has those as parameters that it introduced. Every
use of a constant has exactly these as arguments, because Rocq has no others.

The constraints of a declaration are all relations between `Set` and the universes that
occur in it, whether or not it needs them. So they do not depend on how Rocq came to know
them. As the universes are global, a later declaration in the same file can add to what is
known about earlier ones, and then their digests change too.

`eq` is *template polymorphic*: each use may have another universe, but the kernel's terms
do not say which. The IR has no place to note this. Therefore the exporter requires it of
all universes of an inductive type, and refuses the type otherwise.

### Data types and recursion

A plain data declaration has one inductive type in `Set` with no indices.
Zero or more explicit type parameters may range over `Set`. For example,
`List (A : Set)` has constructors `nil : List A` and
`cons : A -> List A -> List A`. The [shared audit](../crates/llvtp-theory/src/data.rs)
checks the following conditions for both provers.

- Each constructor abstracts the same parameters and returns the declared
  type applied to every parameter in its original order. Rocq binds these
  constructor parameters explicitly and Agda binds them implicitly.
- A field may be a parameter, the type itself, or an earlier plain type in
  the module. Applied field types must use the complete parameter list in
  order. An earlier type with no parameters is also allowed.
- Constructors cannot depend on earlier fields, substitute a new argument
  under recursion, or contain a nested recursive occurrence. Arity, field
  and parameter counts, order and recursion metadata must agree.

Each `fix` defines one function. Another one may occur in it, either locally or
through a named definition. For instance, multiplication may call addition. Rocq
checks that recursive calls decrease on the specified argument.

For each inductive type, Rocq declares principles of induction. They are exported like other
constants, except for `N_sind`, which is about `SProp`. The script says that it was left out.
If a proof used it, that would be an error.

### What is refused

The exporter refuses axioms, mutual `fix`, `cofix`, `let`,
casts, primitive values and projections, `SProp`, universe and sort polymorphism, mutual and
coinductive types, recursive types that are not plain data, records, modules within a file,
rewrite rules, names that are not ASCII, universes that belong to no declaration, and
whatever was made with a check of Rocq turned off.

The [audit](theory-abi.md#audit) refuses inductive types that are neither plain data nor
`eq`, which has a [pin](theory-abi.md#pins). It also refuses nodes that
do not have the form above, and constants that mention themselves.

## How it is checked

Rocq reads only source and its own compiled files, so LLVTP writes source. Everything that
is stored is in it, with full names and universes. All three steps must succeed.

1. `rocq compile` makes a compiled file in an empty directory. It has the core library, but
   no other libraries, settings, plugins or environment variables of the user.
2. `rocqchk` checks this file, and reports that it depends on no axiom and on nothing that
   was not checked.
3. In another process, the exporter reads this file. The result must have exactly the
   declaration names and semantic closure digests of the module.

The third step is there because of how source is read. Rocq's elaborator fills in what is
missing and can change terms. Whatever it does, the answer is about the stored proof or
there is none. Names in the source are plain identifiers, or nothing is written, because
Rocq's commands can also write files.

| Answer | Meaning |
|---|---|
| accepted | all three steps succeeded |
| rejected | step 1 ended with an error about types, universes, elimination or recursion |
| inconclusive | anything else, such as a syntax error or another result in step 3 |

The error in step 1 comes from the elaborator, not from the kernel. A term that only the
elaborator does not understand would be rejected as well, although the proof is right. This
has not happened so far.

## What to trust

- **Rocq.** All steps are its own code. `rocqchk` shares most of its kernel with `rocq`. LLVTP
  has no checker of its own for this theory.
- **The exporter and the importer**, in step 3. If one of them left something out, it would do
  so both times, and the comparison would not show it.
- **Rocq as a program.** It runs with the permissions of the user, without a sandbox or a limit
  for memory, on source that follows from the file. If LLVTP is killed, it goes on until it is
  done.
- **The core library** of the installed Rocq. The third step compares its `eq` with the pin.

[Rocq 9.3.1](https://github.com/rocq-prover/rocq/releases/tag/V9.3.1) corrects the
guard checking errors that required the restriction on nested fixpoints in the
draft for 9.3.0. Rebuild the plugin and compiled libraries for 9.3.1.

## Tests

The [kernel tests](../crates/llvtp-kernel/tests/rocq.rs) exercise the three
reference libraries, multiplication through addition, a local nested
fixpoint, rejection of wrong proofs, universe constraints and opacity.
Regeneration may rename a shadowed variable in `Natural`. The semantic
comparison ignores this difference. The [profile tests](../crates/llvtp-kernel/tests/profiles.rs)
also check the recorded bytes without running Rocq.

```bash
LLVTP_REQUIRE_ROCQ=1 cargo test --locked -p llvtp-kernel --test rocq
```

CI sets this variable on both systems. Without it a missing installation
skips the checks that need Rocq.

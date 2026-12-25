# Draft profile for Rocq

`rocq-draft` is an experiment: can a proof that Rocq made be stored in LLVTP's modules
and checked again by Rocq, without its source and without the compiled file? It covers

- [transport along an equality](../tests/fixtures/rocq/Transport.v), and
- [addition](../tests/fixtures/rocq/Natural.v) on a type of numbers with a proof by
  induction.

The answer is yes for both. There is a [draft for Agda](agda-profile.md) with the same two
examples.

Nothing about it is stable. The [ABIs](architecture.md#three-abis) promise that a module
stays readable and keeps its digest, but not that its nodes keep their meaning under this
name. A profile that is meant to last will be called something else.

## Trying it

This needs Rocq 9.3.0, for example from opam in a switch of its own. Only the core library
is used.

```bash
opam switch create llvtp-rocq-9.3.0 ocaml-base-compiler.5.5.2
```

```bash
opam install --switch=llvtp-rocq-9.3.0 rocq-core.9.3.0
```

[rocq_exporter.sh](../scripts/rocq_exporter.sh) builds the exporter, a
[plugin](../rocq/src/llvtp_export.ml) for Rocq, without installing it.
[rocq_export.sh](../scripts/rocq_export.sh) compiles a file and exports it. Both look for
Rocq in `$ROCQ_PREFIX`, by default `~/.opam/llvtp-rocq-9.3.0`.

```bash
scripts/rocq_exporter.sh
```

```bash
scripts/rocq_export.sh transport.ndjson tests/fixtures/rocq/Transport.v
```

```bash
llvtp import --theory rocq-draft transport.ndjson -o transport.llvtp
```

From here on, only the module is needed.

```bash
LLVTP_ROCQ_EXPORTER=target/rocq-exporter llvtp check --theory rocq-draft transport.llvtp --toolchain ~/.opam/llvtp-rocq-9.3.0
```

`llvtp export --theory rocq-draft` shows the source that Rocq gets to read.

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
The payload is the number of the argument that gets smaller, in four bytes.

A constant has its value and then two terms `Type@{l}`, `Type@{r}` for each universe
constraint. Its payload is one byte that says whether it is opaque, and one for each
constraint, 0 for `l < r` and 1 for `l <= r`.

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

A module can declare *plain data*: a type in `Set` without parameters and indices, whose
constructors take only values of this type or of plain types before it. Numbers, `bool` and
binary trees are plain data, lists of any type are not. The rules of a prover for inductive
types are simple in this case, and there is nothing in the declaration that only the
exporter could know.

Recursion is a single `fix`. **None may be in another one**, not even in a constant that is
used there. With this, `add` on numbers is possible, but not `mul`, which calls `add`.

The reason is that Rocq 9.3.0 has two errors in how it checks `fix`, by which `False` can be
proved. [One](https://github.com/rocq-prover/rocq/issues/22759) needs a `let` before the
`fix`, and there are none here. [The other](https://github.com/rocq-prover/rocq/pull/22645)
needs one `fix` in another. The kernel looks into constants while it checks a `fix`, so those
count as well. Both the exporter and the audit look for this. Rocq 9.3.1 has corrected the
two errors, so with that release the rule would not be needed.

For each inductive type, Rocq declares principles of induction. They are exported like other
constants, except for `N_sind`, which is about `SProp`. The script says that it was left out.
If a proof used it, that would be an error.

### What is refused

Everything else is an error of the exporter: axioms, mutual `fix`, `cofix`, `let`,
casts, primitive values and projections, `SProp`, universe and sort polymorphism, mutual and
coinductive types, recursive types that are not plain data, records, modules within a file,
rewrite rules, names that are not ASCII, universes that belong to no declaration, and
whatever was made with a check of Rocq turned off.

The [audit](theory-abi.md#audit) refuses inductive types that are neither plain data nor
`eq`, which has a [pin](theory-abi.md#pins). It also refuses a `fix` in a `fix`, nodes that
do not have the form above, and constants that mention themselves.

## How it is checked

Rocq reads only source and its own compiled files, so LLVTP writes source. Everything that
is stored is in it, with full names and universes. Then all of this has to succeed:

1. `rocq compile` makes a compiled file in an empty directory. It has the core library, but
   no other libraries, settings, plugins or environment variables of the user.
2. `rocqchk` checks this file, and reports that it depends on no axiom and on nothing that
   was not checked.
3. In another process, the exporter reads this file. The result must have exactly the
   declarations of the module, with the same semantic digests.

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

Rocq 9.3.1 corrects several errors of 9.3.0 with which `False` can be proved. By their
[descriptions](https://github.com/rocq-prover/rocq/blob/V9.3.1/doc/sphinx/changes.rst) they
need fixpoints or cofixpoints, `let` in constructors, `SProp`, primitive arrays, modules,
cumulative types, an impredicative `Set`, or the compilers for reduction. Only fixpoints are
covered here, with [the rule](#data-types-and-recursion) that is there because of this, and the
check turns the compilers off. Before another one is added, it has to be decided again whether
9.3.0 is good enough.

## What came out

- For transport, the export that is made from the regenerated source has the same bytes as the
  original, names included. For addition, a variable that hid another one has a new name.
  Rocq needs less than a second for each check.
- `transport_refl` says that transport along `eq_refl` does nothing. It has no proof
  without unfolding and reducing the `match`. If `transport` is changed to be opaque, only this
  theorem is rejected.
- Leaving out how the result depends on the index, or a universe constraint that is needed,
  is noticed by Rocq.
- The same nodes are enough for a result that depends on the equation itself (the `J` rule),
  for what `rewrite` and `destruct` make, and for lemmas from the core library.
- Extension nodes were enough. Two things did not fit well: a node cannot contain a
  universe, so constraints have to be written as pairs of types, and an inductive block has
  no place for what only Rocq knows about it.

Not tried: inductive types with parameters, mutual recursion and universe polymorphism.

## Tests

`cargo test -p llvtp-kernel --test rocq` has the round trips, proofs that were made wrong, and
source that the exporter has to refuse. Without Rocq it does only what needs none, and says
so. `LLVTP_REQUIRE_ROCQ=1` makes this an error. CI has no Rocq.

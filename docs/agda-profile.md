# Draft profile for Agda

`agda-draft` is the same experiment as the [draft for Rocq](rocq-profile.md) with a prover
that works in another way: can a proof that Agda made be stored in LLVTP's modules and
checked again by Agda, without its source and without the interface file? It covers

- [transport along an equality](../tests/fixtures/agda/Transport.agda), and
- [addition](../tests/fixtures/agda/Natural.agda) on a type of numbers with a proof by
  induction.

The answer is yes for both, but less is known after a check than for Rocq: there is
[no second program](#what-to-trust) that looks at the result.

Nothing about it is stable, as with the draft for Rocq. Nothing is translated between the
two either. A proof from Rocq is checked by Rocq, and one from Agda by Agda.

## Trying it

This needs Agda 2.9.0. The
[release](https://github.com/agda/agda/releases/tag/v2.9.0) has programs that need nothing
else. Program and data files have to be in one directory, as follows, because LLVTP does not
use what is installed elsewhere. The archive in this example is for a Mac with Apple silicon.

```bash
mkdir -p ~/.local/share/llvtp/agda-2.9.0/bin
```

```bash
tar -xJf Agda-v2.9.0-macOS-arm64.tar.xz -C ~/.local/share/llvtp/agda-2.9.0/bin
```

```bash
Agda_datadir=~/.local/share/llvtp/agda-2.9.0/share ~/.local/share/llvtp/agda-2.9.0/bin/agda --setup
```

[agda_export.sh](../scripts/agda_export.sh) checks a file and exports the definitions that
are named, with all that they need. It looks for Agda in `$AGDA_PREFIX`, by default the
directory above.

```bash
scripts/agda_export.sh transport.ndjson tests/fixtures/agda/Transport.agda transport-refl
```

```bash
llvtp import --theory agda-draft transport.ndjson -o transport.llvtp
```

From here on, only the module is needed.

```bash
llvtp check --theory agda-draft transport.llvtp --toolchain ~/.local/share/llvtp/agda-2.9.0
```

`llvtp export --theory agda-draft` shows the source that Agda gets to read.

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

The children of the others are:

| Node | Children |
|---|---|
| constructor in a pattern | the constructor, and a pattern for each argument that is not a parameter |
| clause | a pattern for each argument, and then the result |

A variable in a pattern is a variable of the clause. Each is bound by exactly one pattern.
In `transport A F x .x refl u = u`, matching on `refl` is what makes `y` the same as `x`. This
is stored as the dot pattern `.x`.

A function may call itself in its clauses. Why this ends is not stored, because Agda finds
it out again. Nested recursion like in Ackermann's function works as well.

### Hidden arguments

Whether an argument is hidden is noted at the `pi`, and for uses it must follow from the
type of the constant. If a variable has a type like `{x : A} → A`, its uses with an argument
are refused. [Semantic digests](proof-abi.md#digests) do not include which arguments are
hidden, since this does not change what is proved.

### What is refused

These are errors of the exporter, never left out: postulates, `abstract`, primitives, records,
`with`, absurd patterns, copatterns, functions with patterns inside of terms, literals,
instance arguments, irrelevance, erasure, `Prop`, `Setω`, functions on levels without their
arguments, mutual definitions, and data types with parameters or indices other than the
standard equality. Agda does not even let it open a file with `--cubical`, `--sized-types` or
`--prop`.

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

LLVTP writes source, in which everything is said explicitly. Then this has to succeed:

1. Agda checks the source with `--safe --without-K --double-check` in an empty directory. All
   warnings are errors. There are no libraries, settings or environment variables of the
   user.
2. Another process exports the definitions of the result. They must have the same semantic
   digests as those of the module.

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

The open reports of contradictions in Agda 2.9.0 are about sized types, Cubical Agda and
univalence, and those that were corrected since are about Cubical Agda and floating-point
numbers. None of these can be used here.

## What came out

- The export that is made from the regenerated source has the same bytes as the original,
  names included. A check needs less than a second.
- Definitions by clauses fit in extension nodes as well as Rocq's `match` and `fix` do. The IR
  did not have to change, and neither did the container.
- Less of the IR is used than for Rocq. Its levels, sorts and functions follow Lean and Rocq,
  and Agda has its own of each.
- `transport-refl` is only accepted because of the clause of `transport`, and `add-zero` only
  because of both clauses of `add`. Each was changed to see this.

Not tried: data types with parameters, `with`, and more than one module.

## Tests

`cargo test -p llvtp-kernel --test agda` has the round trips, proofs that were made wrong, and
source that the exporter has to refuse. Without Agda it does only what needs none, and says
so. `LLVTP_REQUIRE_AGDA=1` makes this an error. CI has no Agda.

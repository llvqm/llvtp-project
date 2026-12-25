# Audit of Lean's kernel, 4.35.0 to 4.37.1

Two releases of Lean may share a [theory revision](theory-abi.md#revisions) only if
their kernels accept the same declarations. This is the comparison behind the
revisions of the [Lean 4 profile](lean4-profile.md).

| | Result |
|---|---|
| 4.35.0 and 4.36.0 | no difference found: both are revision 1 |
| 4.36.0 and 4.37.1 | conversion differs in both directions: 4.37.1 is revision 3 |
| 4.37.0 and 4.37.1 | the same kernel: both are revision 3 |

The manifest has 4.35.0, 4.36.0 and 4.37.0. The audit was made with 4.37.1, which had
replaced 4.37.0 by then, and what it says holds for both. 4.37.1 can be added as
revision 3 without another audit.

## What was compared

The complete differences between the commits that the manifest names, for

- all of `src/kernel`,
- what it calls in `src/runtime`, `src/util` and `src/include/lean/lean.h`,
- about 80 functions written in Lean that the kernel calls or whose data it reads,
  such as those for names, levels, terms and environments,
- `LeanChecker.lean`, `Replay.lean` and the export reader behind `leanchecker`, and
- `nanoda`, between the commits that the three releases build.

Resource limits are left out: a kernel that gives up earlier or runs faster has
the same theory. So are the compiler and the build options of the releases.

**This is one reading of the source, by Claude, an AI model.** Nobody has repeated
it, and nothing about it is proved. The [witnesses](#witnesses) and the
[libraries](#libraries) are tests that could have contradicted it and did not.

## 4.35.0 to 4.36.0

In `src/kernel` only unused functions, constructors and a cache were removed. The
other changes do not affect results: faster string and array operations, floating
point, and Lean's own JSON reader in place of a private one. No pin differs.

## 4.36.0 to 4.37.1

Three changes make conversion decide differently:

1. **Proofs are not reduced for recursors.** The major premise of a recursor is
   brought to normal form only if it is not a proof. `Acc.rec` applied to a theorem
   used to compute and no longer does. *4.37.1 accepts less.*
2. **Eta for proofs of structures.** Whether a recursor replaces its major premise by
   a constructor application now depends on whether it has large elimination, not on
   whether the type is a proposition. `And.rec f h` now computes for a variable `h`.
   Where a type eliminates only into `Prop`, the expansion is no longer done, which
   matters only between proofs. *4.37.1 accepts more.*
3. **Eta for constructors that lack arguments.** To compare a function `t` with
   `S.mk a`, where `S.mk` needs more arguments, both are applied to variables for the
   missing ones and then compared field by field. Older kernels give up.
   *4.37.1 accepts more.*

All of these are decisions about how far to go in deciding the same ideal equality.
No new axiom or typing rule is involved, but neither release accepts everything
that the other does.

Changes without an effect on what is accepted:

- Proof irrelevance is tried earlier.
- Counts have 64 bits. Older kernels could cut off counts from 2^32; the IR has no
  such counts.
- Inductive types are checked for loose variables earlier. The IR has no open terms.
- Hashing, caches, the order of lookups and the handling of deep recursion changed.
- `leanchecker` adds `String.ofList` and `Char.ofNat` before other constants.

Six pins differ: `String`, `String.ofList`, `Nat.gcd`, `Nat.land`, `Nat.lor` and
`Nat.xor`.

## 4.37.0 to 4.37.1

4.37.1 only updates OpenSSL in the build and the version number. In the repository,
`src/kernel`, `src/runtime`, `src/util`, `lean.h` and `LeanChecker.lean` have the
same Git hashes in both releases. Both come with the same `nanoda` program, their
exports of `Init` have the same 61,002 declarations, and no pin differs.

## Witnesses

[witnesses.lean](../tests/fixtures/witnesses.lean) has a theorem for each change.
Its proof is `Eq.refl`, so the kernel alone decides. The test
`checkers_follow_their_revisions` runs them, and exports of `Init` parts by each
release, through these checkers. [LLVTP's own checker](lean4-checker.md) answers like the
`leanchecker` of the revision that it is asked for.

| | `leanchecker` 4.35.0, 4.36.0 | `leanchecker` 4.37.0, 4.37.1 | `nanoda` 0.4.17, 0.4.19 | `nanoda` 0.4.31 |
|---|---|---|---|---|
| `accTheorem` (1) | accepted | **rejected** | accepted | accepted |
| `propEta` (2) | rejected | **accepted** | rejected | rejected |
| `partialEta` (3) | rejected | **accepted** | rejected | rejected |
| `accIntro` (control) | accepted | accepted | accepted | accepted |
| projection that names another structure | rejected | rejected | **accepted** | rejected |

## nanoda

nanoda did not follow Lean 4.37.1: version 0.4.31 answers like revision 1 in every
case above. Next to `leanchecker` 4.37.1 it is still a useful second opinion, but
the two can disagree about correct proofs, in either direction.

Versions 0.4.17 and 0.4.19 ignore the structure name in a projection. They use the
structure of the term's type instead, so this gives no wrong theorem that we know
of.

All three versions accept recursor rules that compute the wrong case, which proves
[`False`](wrong-proofs.md#a-proof-of-false-that-nanoda-accepts), and universe parameters
in the type of an inductive type that are not declared. The audit did not find this, but
the comparison on wrong proofs did. For each of these reasons their answer alone is
[not enough](theory-abi.md#checkers).

Other changes up to 0.4.31 are stricter checks of recursors and quotient constants,
a shortcut for terms that differ only in names, and speed. nanoda has not been
compared with Lean's kernel rule by rule.

## What checkers do not compare

Lean's kernel computes the number of indices, the number of nested types and
whether a type is recursive or reflexive. No release of `leanchecker` compares its
results with what the export says, and nanoda does not compare the last one. A
module could state them wrongly and be accepted. The
[audit](theory-abi.md#audit) now recomputes them.

A type can also be reflexive *through a type that it is nested in*. Lean decides this by how
the arguments of that type's constructors are written, before anything is computed. The audit
finds it out from the recursor and from the declaration of the other type.
[nested.lean](../tests/fixtures/nested.lean) has examples of both answers.

**One kind of type is refused although it is right.** If a function type in a constructor is
marked with `no_index`, as in `node : no_index (Nat → T) → T`, Lean does not see that it is
one and says that `T` is not reflexive. `leanexport` leaves the mark out, so nothing in the
export explains the answer. The audit refuses it, and would accept the opposite. The checkers
do not use this value. No type in `Lean` or Mathlib is written like this.

## Libraries

All of these were accepted, without a rejection anywhere:

| Export | Checkers |
|---|---|
| `Init` of 4.35.0 | `leanchecker` 4.36.0 and 4.37.1 |
| `Init` of 4.36.0 | `leanchecker` 4.35.0 and 4.37.1, `nanoda` 0.4.17 |
| `Init` of 4.37.0 | `leanchecker` 4.35.0, 4.36.0 and 4.37.0, `nanoda` 0.4.31 |
| `Init` of 4.37.1 | `leanchecker` 4.35.0 and 4.36.0 |
| `Init`, `Std` and `Lean` of 4.35.0 | `leanchecker` 4.36.0 and 4.37.1 |

`nanoda` 0.4.19 gave no answer on `Init` of 4.37.1 within 10 minutes. We did not look
for the cause; it [hangs elsewhere](lean4-profile.md#checkers) as well.

The differences between revisions are therefore rare in practice. They still
matter for anyone who relies on a certificate for a release that did not issue it.

`llvtp diff` shows how much the libraries themselves changed. A declaration has
other dependencies if anything that it rests on changed.

| `Init` | Changed | Added | Removed | Same, with other dependencies | Same |
|---|---|---|---|---|---|
| 4.35.0 to 4.36.0 | 663 | 1,065 | 437 | 20,779 | 36,040 |
| 4.36.0 to 4.37.1 | 1,541 | 3,086 | 631 | 30,398 | 25,977 |

## Adding a release

1. Take the commit that the release reports and the commit of the nanoda it builds.
2. Read all differences in the files listed above since the last audited release.
3. If a difference can change what is accepted, or if in doubt, use a new revision
   number, and write a witness for each such change.
4. Enter the release and its checkers in the manifest and add the output of
   `scripts/gen_pins.sh`. The script fails if releases of one revision have different
   pins.
5. Run every checker on the witnesses and on `Init` of all releases.
6. Record the result here before LLVTP is released with it. From then on the entries
   cannot be changed.

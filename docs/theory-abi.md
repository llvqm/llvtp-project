# Theory ABI

A proof is valid *under certain rules*. The Theory ABI gives those rules a name.

## Revisions

A theory is identified by a name and a revision number, such as `lean4` 3. A
revision stands for the set of declarations that a release of the reference
implementation accepts within the documented fragment, apart from resource
limits. Each manifest identifies which releases implement a revision.

| Theory | Revision | Producer version | Build identifier in metadata | Checker |
|---|---|---|---|---|
| [`lean4`](lean4-profile.md) | 1 | 4.35.0, 4.36.0 | full Lean commit | `leanchecker`, `llvtp`, `nanoda` with gaps |
| `lean4` | 3 | 4.37.0 | full Lean commit | `leanchecker`, `llvtp` |
| [`rocq`](rocq-profile.md) | 1 | 9.3.1 | `vo-90301` | `rocq` 9.3.1 |
| [`agda`](agda-profile.md) | 1 | 2.9.0 | `v2.9.0` | `agda` 2.9.0 |

Rocq and Agda each have one checker. `--cross-check` invokes all checkers
of the chosen theory, so it adds no independent verification for either one.
An unknown checker version cannot issue a usable certificate.

Releases share a revision only if an [audit](lean4-audit.md) of the changes between
them found nothing that affects this set. The two revisions of Lean's theory aim at
the same ideal rules, but each accepts proofs that the other does not. A higher
number is not a better or a stronger theory.

A module's revision follows from its declared producer. Lean records a commit.
Rocq reports its compiled-file version and Agda's exporter uses the release
tag. These last two identifiers do not distinguish private builds. Metadata
does not authenticate the installed binaries or the file's origin.
Modules may link only within the same theory and revision.

### Stability

These rules apply to the Lean revisions introduced with ABI 1.0 and to
`rocq` 1 and `agda` 1 introduced with ABI 1.1.

- A release keeps its revision, and a number keeps its meaning. Module digests and
  certificates contain it.
- Numbers are not reused. `lean4` 2 was used in drafts and does not exist.
- A checker version stays in the manifest with its revisions, so certificates that name
  it can still be validated. Gaps that are found later are added. If its answer is of no
  use any more, not even next to another checker, it is revoked.
- If an audit turns out to be wrong, the releases get new numbers and the checkers
  are revoked for the old one. Modules have to be imported again. Their
  declarations keep their digests, only the module digest changes.

For Rocq and Agda, revision 1 fixes the meaning of the extension tags,
the supported data declarations, the pins and the checkers in the
[profile manifests](../crates/llvtp-theory/theories). Reader compatibility
is tested against [reference files](../tests/abi/1.1). A change to the
meaning of an existing extension requires a new revision. Incompatible
changes to an export format require a new format version. The original
v0.1.2 experiments have [separate migration instructions](migration-0.2.md).

## Manifest

A theory is described by a manifest in a subset of TOML: comments, `[[table]]`
headers, and one-line `key = value` pairs with strings, integers and arrays.
Unknown keys and tables are errors. The library embeds
[lean4.toml](../crates/llvtp-theory/theories/lean4.toml),
[rocq.toml](../crates/llvtp-theory/theories/rocq.toml) and
[agda.toml](../crates/llvtp-theory/theories/agda.toml).

| Table | Meaning |
|---|---|
| (top) | node and declaration kinds, conversion rules (informational), default axioms |
| `revision` | number and what sets it apart (informational) |
| `release` | a release of the reference implementation and its revision |
| `checker` | a checker version, the revisions whose rules it follows, and its known gaps |
| `pin` | what a constant has to be |
| `revoked` | a checker version not to be believed for a revision, and why |

## Audit

The audit runs before any checker and looks for what checkers do not notice. It
refuses a library if a module in it

- has another theory, an unknown revision or a producer that does not fit it,
- uses node kinds the theory does not have,
- contains unsafe or partial declarations,
- states something about an inductive type that does not follow from its
  constructors and recursor, or has a block whose parts disagree about its types and
  parameters,
- declares a built-in constant that does not match its pin,
- declares a permitted axiom with an unexpected statement, or
- has a declaration that depends, through whatever modules, on an axiom that is not
  permitted,

or if the library as a whole is empty or lacks a required constant.

### Pins

A pin is the [semantic closure digest](proof-abi.md#digests) a constant must have
in a revision. There are two kinds.

Rocq pins `Corelib.Init.Logic.eq` and `Corelib.Init.Logic.eq_refl`. Agda pins
`Agda.Builtin.Equality._≡_` and `Agda.Builtin.Equality._≡_.refl`. Each pair
belongs to one inductive block and shares its semantic closure digest.
Both profiles exclude axiom declarations. Adding `--axiom` cannot change
the node kinds a profile admits.

Lean's **primitives** include the arithmetic
functions on `Nat`, the types behind literals, `Eq`, the quotient constants and
`eagerReduce`. Checkers compute `Nat.add 2 3` with machine arithmetic whatever
`Nat.add` is defined as, so a module that redefines it can prove a contradiction.
A module need not declare a primitive, but if it does, the declaration must match.

Checkers recognise four more names, `optParam`, `autoParam`, `outParam` and
`semiOutParam`, and they are not pinned. These mark arguments and mean nothing else.
A checker leaves them out of the type of a recursor that it makes, and then checks the
result like any other term. If a module gives one of them another meaning, that check
fails: the [attacks](wrong-proofs.md) try it.

**Axioms** are the standard axioms. Without the pin, any statement could be
smuggled in under the name `propext`.

Lean's pins are computed from installed toolchains by `scripts/gen_pins.sh`, so they are
as trustworthy as the toolchains it was run with. Of the 37 pinned constants, 31
are the same in both revisions; `String`, `String.ofList`, `Nat.gcd`, `Nat.land`,
`Nat.lor` and `Nat.xor` changed in Lean 4.37.0.

### Axioms

Which axioms are acceptable is part of the question, not of the theory. A
request can add axioms or replace the defaults, with or without a digest. An
axiom that has neither a digest nor a pin is permitted by name alone, and
reports say so.

If a request names an axiom more than once, or names one of the defaults, the order makes
no difference. The axiom must have every digest that is given for it, so two different
ones permit nothing. The pin decides only if no digest is given.

An axiom that is not permitted may be declared as long as nothing depends on it;
Lean's `Init` declares `sorryAx`, for example. It is listed as unused in the
report and the certificate. Requiring such an axiom by name is refused.

### Required constants

Lean's exporter can leave constants out without failing, and an export cut off
after a complete line looks complete. Name the constants you rely on.

## Checkers

All given checkers have to accept, and at least one of them has to *implement* the
modules' revision: it follows its rules and has no known gap. More checkers can only
make the result stricter, so they may follow other revisions.

A **gap** is something that a checker accepts although the rules of the revision forbid
it. The manifest lists the known ones. Some do no harm, others let a false statement
through. In both cases the checker is not enough alone, but its answer is still worth
something next to a checker without gaps: it can only make the result stricter.

Two releases of LLVTP's own checker have some. They accept names that begin with `_nested`,
which Lean reserves: 0.1.0 and 0.1.1 as the name of an inductive type with parameters, and
0.1.0 also in the type of an inductive type. 0.1.0 accepts a quotient type without the usual
equality as well. No false statement is known to follow from any of this.

It is not a gap if a checker recognizes two equal terms or levels as equal where the
reference implementation overlooks it. [LLVTP's own checker](lean4-checker.md#how-it-follows-lean)
and nanoda both do that in some cases.

A request can accept modules without a checker that implements their revision. The result
is then a statement about the rules of the checkers' revisions, which the certificate
names, **apart from their gaps**. The release that wrote the modules may reject them, and
if the only checker is one with a harmful gap, they may be wrong.

## Outcomes

| Outcome | Meaning |
|---|---|
| accepted | the audit passed and every checker accepted |
| rejected | a checker found an incorrect declaration, and none accepted |
| refused | the audit found a violation |
| unsupported | an unknown checker, or none that implements the revision |
| revoked | a checker is revoked for the revision |
| disagreement | some checkers accepted and some rejected |
| inconclusive | a checker timed out, crashed or was not understood |

## Certificates

An accepted check can produce a version 1 certificate.

```
llvtp-certificate 1
module sha256:…
theory lean4 3
checker leanchecker 4.37.0+8ace68f13a4e 3
checker llvtp 0.1.0 3
checker nanoda 0.4.31 1
axiom sha256:… propext
unused-axiom sha256:… sorryAx
```

The revision after a checker is the one whose rules it follows. The format is frozen
since ABI 1.0. It contains no date or host, so the same check gives the same
certificate.

Validating one repeats the audit with exactly the listed axioms and makes sure that none of
its checkers has been revoked since. It does not check proofs again. As for a check, one of
the checkers has to implement the revision without known gaps. If a gap becomes known
later, a certificate that names no other checker does not count any more. As for a check,
`--allow-other-revision` permits it, and then the gaps are shown.

**Certificates are unsigned.** Anyone can write one. Validate only certificates
from a trusted source. [C ABI 1.1](kernel-abi.md#selecting-a-theory) performs
strict validation with `llvtp_certificate_validate_v1`. The same format
applies to all three theories.

## Revocation

A `revoked` entry makes LLVTP refuse to run a checker for a revision, even next to
others, and stop honouring all certificates that name it. Modules remain readable, and can
be checked again with another checker.

That also hits certificates of modules that an unaffected checker accepted as well. A
checker that accepts false statements can therefore get a gap instead, as long as it is
useful next to others. This was decided for nanoda 0.4.17, 0.4.19 and 0.4.31, which accept
[a proof of `False`](wrong-proofs.md#a-proof-of-false-that-nanoda-accepts). LLVTP 0.1.0 let
version 0.4.31 stand alone for revision 1. A certificate from then that names no other
checker [does not count any more](#certificates). Check such modules again. **LLVTP 0.1.1
still accepted these certificates** and only printed a line about it.

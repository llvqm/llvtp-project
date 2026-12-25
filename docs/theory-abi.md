# Theory ABI

A proof is valid *under certain rules*. The Theory ABI gives those rules a name.

## Revisions

A theory is identified by a name and a revision number, such as `lean4` 3. A
revision is defined by one release of the reference implementation, given by
version and commit.

Every supported Lean release currently has its own revision, although their
export format is the same. Two releases may share a revision only after an audit
of the kernel changes between them; none has been done. A module's revision
follows from its producer, and a private build with a release's version number is
not taken for that release.

## Manifest

A theory is described by a manifest in a subset of TOML: comments, `[[table]]`
headers, and one-line `key = value` pairs with strings, integers and arrays.
Unknown keys and tables are errors. [lean4.toml](../crates/llvtp-theory/theories/lean4.toml)
is built into the library.

| Table | Meaning |
|---|---|
| (top) | node and declaration kinds, conversion rules (informational), default axioms |
| `revision` | number and the release that defines it |
| `checker` | a checker version and the revisions it implements |
| `pin` | what a constant has to be |
| `revoked` | a checker version not to be believed for a revision, and why |

## Audit

The audit runs before any checker and looks for what checkers do not notice. It
refuses a library if a module in it

- has another theory, an unknown revision or a producer that does not fit it,
- uses node kinds the theory does not have,
- contains unsafe or partial declarations,
- declares a built-in constant that does not match its pin,
- declares a permitted axiom with an unexpected statement, or
- has a declaration that depends, through whatever modules, on an axiom that is not
  permitted,

or if the library as a whole is empty or lacks a required constant.

### Pins

A pin is the [semantic closure digest](proof-abi.md#digests) a constant must have
in a revision. There are two kinds.

**Primitives** are constants that checkers recognise by name: the arithmetic
functions on `Nat`, the types behind literals, `Eq`, the quotient constants and
`eagerReduce`. Checkers compute `Nat.add 2 3` with machine arithmetic whatever
`Nat.add` is defined as, so a module that redefines it can prove a contradiction.
A module need not declare a primitive, but if it does, the declaration must match.

**Axioms** are the standard axioms. Without the pin, any statement could be
smuggled in under the name `propext`.

Pins are computed from installed toolchains by `scripts/gen_pins.sh`, so they are
as trustworthy as the toolchains it was run with. Of the 37 pinned constants, 31
are the same in all three revisions; `String`, `String.ofList`, `Nat.gcd`,
`Nat.land`, `Nat.lor` and `Nat.xor` changed in Lean 4.37.1.

### Axioms

Which axioms are acceptable is part of the question, not of the theory. A
request can add axioms or replace the defaults, with or without a digest. An
axiom that has neither a digest nor a pin is permitted by name alone, and
reports say so.

An axiom that is not permitted may be declared as long as nothing depends on it;
Lean's `Init` declares `sorryAx`, for example. It is listed as unused in the
report and the certificate. Requiring such an axiom by name is refused.

### Required constants

Lean's exporter can leave constants out without failing, and an export cut off
after a complete line looks complete. Name the constants you rely on.

## Outcomes

| Outcome | Meaning |
|---|---|
| accepted | the audit passed and every checker accepted |
| rejected | a checker found an incorrect declaration, and none accepted |
| refused | the audit found a violation |
| unsupported | no checker, or one not known to implement the revision |
| revoked | a checker is revoked for the revision |
| disagreement | some checkers accepted and some rejected |
| inconclusive | a checker timed out, crashed or was not understood |

A module can be checked by a checker of another revision if the request allows
it. The certificate then names that checker's revision.

## Certificates

An accepted module gets a certificate:

```
llvtp-certificate 1
module sha256:…
theory lean4 3
checker leanchecker 4.37.1+6be762c4573d 3
axiom sha256:… propext
unused-axiom sha256:… sorryAx
```

It contains no date or host, so the same check gives the same certificate.
Validating one repeats the audit with exactly the listed axioms and makes sure
that no checker has been revoked since. It does not check proofs again.

**A certificate is a record, not evidence.** It is not signed, and anyone can
write one. Use it to avoid repeating your own checks.

## Revocation

If a checker turns out to be unsound, a `revoked` entry makes LLVTP refuse to run
it for that revision and stop honouring certificates that name it. Modules
remain readable, and can be checked again with another checker.

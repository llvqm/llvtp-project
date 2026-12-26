# Fixtures

`core-VERSION.ndjson` are exports by the named Lean release, written by
`scripts/gen_fixtures.sh`. They are derived from Lean's `Init` library, which is
Apache-2.0. The releases are 4.35.0, 4.36.0 and 4.37.0, which all tests use.

`rules-4.37.0.ndjson` has the definitions and theorems of `rules.lean`, a small example
for each rule of the type checker, with what they need from `Init`. The same script
writes it.

`nested-4.37.0.ndjson` has the types of `nested.lean`, for what Lean records about types that
are nested in others. The same script writes it.

`attacks-4.37.0.ndjson` has the [wrong proofs](../../docs/wrong-proofs.md) of
`attacks.lean`, which Lean wrote without checking them, and what they need from `Init`.
The same script writes it. `attacks.txt` has the reason for which LLVTP's checker rejects
each, and `wrong-proofs.txt` its answers for 8,000 random cases. After a change that is
meant to affect them, `LLVTP_RECORD=1 cargo test -p llvtp-adversary --test own` writes
both again.

The `forged-*` files were edited by hand from a 4.37.0 export. All checkers accept
them, although they are unsound:

- `forged-nat-add.ndjson` defines `Nat.add` as `fun a b => a`. Checkers evaluate
  `Nat.add` on literals with built-in arithmetic, so the file can prove both
  `1 + 1 = 2` and `1 + 1 = 1`.
- `forged-propext.ndjson` declares an axiom named `propext` that says
  `∀ a : Prop, a`.

The `witness-*` files show where the revisions of the theory differ. Each has one
theorem from `witnesses.lean` that kernels judge differently, except for
`acc-intro`, which all accept. They are exports by Lean 4.36.0 (`acc-*`) and
4.37.0 (`*-eta`), written by `scripts/gen_fixtures.sh` as well.

`verified/*.txt` are questions about universe levels, substitution and big numbers with
the answers of [verified models](../../docs/verification.md). `scripts/verify.sh` writes
them.

[Rocq](../../docs/rocq-profile.md) and [Agda](../../docs/agda-profile.md)
each have three source files and three NDJSON exports. The producers are
Rocq 9.3.1 and Agda 2.9.0. Both export formats are version 1.0.

| Library | Example | Agda roots in order |
|---|---|---|
| `Transport` | transport along equality | `transport-refl` |
| `Natural` | addition and induction | `add-zero` |
| `Lists` | options, lists and associativity of append | `first append-assoc` |

Run [scripts/results.sh](../../scripts/results.sh) to generate fresh exports
in a temporary directory, compare them byte for byte and recheck the
[compatibility files](../abi/1.1). This also exercises the Lean toolchains.

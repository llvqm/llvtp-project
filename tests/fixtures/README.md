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

`rocq/transport.ndjson` and `rocq/natural.ndjson` are exports of `rocq/Transport.v` and
`rocq/Natural.v` by Rocq 9.3.0, for the [draft profile](../../docs/rocq-profile.md).
`scripts/rocq_export.sh` writes them.

`agda/transport.ndjson` and `agda/natural.ndjson` are exports of `transport-refl` in
`agda/Transport.agda` and of `add-zero` in `agda/Natural.agda` by Agda 2.9.0, for the other
[draft profile](../../docs/agda-profile.md). `scripts/agda_export.sh` writes them.

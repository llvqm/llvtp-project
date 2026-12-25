# Fixtures

`core-VERSION.ndjson` are exports by the named Lean release, written by
`scripts/gen_fixtures.sh`. They are derived from Lean's `Init` library, which is
Apache-2.0.

The `forged-*` files were edited by hand from a 4.37.1 export. Both Lean's own
`leanchecker` and `nanoda` accept them, although they are unsound:

- `forged-nat-add.ndjson` defines `Nat.add` as `fun a b => a`. Checkers evaluate
  `Nat.add` on literals with built-in arithmetic, so the file can prove both
  `1 + 1 = 2` and `1 + 1 = 1`.
- `forged-propext.ndjson` declares an axiom named `propext` that says
  `∀ a : Prop, a`.

The `witness-*` files show where the revisions of the theory differ. Each has one
theorem from `witnesses.lean` that kernels judge differently, except for
`acc-intro`, which all accept. They are exports by Lean 4.36.0 (`acc-*`) and
4.37.1 (`*-eta`), written by `scripts/gen_fixtures.sh` as well.

# Moving Rocq and Agda files from v0.1.2

Use v0.1.2 for the experimental profiles and keep the old files intact.
LLVTP 0.2.0 introduces new theory names and export formats. The container
and IR are still 1.0. Existing Lean files need no migration.

| v0.1.2 | 0.2.0 | Producer for a new export |
|---|---|---|
| `rocq-draft`, `rocq-export` 0.1 | `rocq` revision 1, `rocq-export` 1.0 | Rocq 9.3.1, compiled-file version 90301 |
| `agda-draft`, `agda-export` 0.1 | `agda` revision 1, `agda-export` 1.0 | Agda 2.9.0 |

The theory name is part of the module digest and the certificate.
Regenerate both. Editing metadata or renaming a file cannot migrate a
proof. There is no alias, in-place converter or compatibility checker for
the experimental profiles.

## Recover the source if needed

Prefer the original source. If only an old container or NDJSON export
remains, use a separate v0.1.2 executable to regenerate source. Keep the
logical library name as the filename. These examples use `Transport` and
run from the new repository root. Replace the input paths with your own.

```bash
old=$(mktemp -d)
git archive v0.1.2 | tar -xf - -C "$old"
cargo build --locked --release --manifest-path "$old/Cargo.toml" \
    --target-dir "$old/target" -p llvtp-cli
mkdir -p migrated/rocq migrated/agda
"$old/target/release/llvtp" export --theory rocq-draft old/rocq/transport.llvtp \
    -o migrated/rocq/Transport.v
"$old/target/release/llvtp" export --theory agda-draft old/agda/transport.llvtp \
    -o migrated/agda/Transport.agda
```

Use the command for the relevant theory. If v0.1.2 cannot emit the stored
fragment, return to the original source. Recheck the declarations that
matter to you, especially when the export selected only part of a library.

## Rebuild and recheck

Set up [Rocq](rocq-profile.md#setup) or [Agda](agda-profile.md#setup)
first. Those instructions set the paths used below. For Rocq, recompile
both the plugin and libraries with 9.3.1. Leave old compiled files and
Agda interfaces out of the new directory.

### Rocq

```bash
out=migrated/rocq
scripts/rocq_export.sh "$out/transport.ndjson" "$out/Transport.v"
target/release/llvtp import --theory rocq "$out/transport.ndjson" -o "$out/transport.llvtp"
target/release/llvtp check --theory rocq "$out/transport.llvtp" --toolchain "$ROCQ_PREFIX" \
    --require Transport.transport_refl --certificate "$out/transport.cert"
target/release/llvtp certificate --theory rocq "$out/transport.llvtp" "$out/transport.cert"
```

### Agda

Pass every required root to the exporter. It follows dependencies. Add
`--require` for each declaration that must be present in the result.

```bash
out=migrated/agda
scripts/agda_export.sh "$out/transport.ndjson" "$out/Transport.agda" transport-refl
target/release/llvtp import --theory agda "$out/transport.ndjson" -o "$out/transport.llvtp"
target/release/llvtp check --theory agda "$out/transport.llvtp" --toolchain "$AGDA_PREFIX" \
    --require Transport.transport-refl --certificate "$out/transport.cert"
target/release/llvtp certificate --theory agda "$out/transport.llvtp" "$out/transport.cert"
```

## Confirm the result

Expect `accepted` and the intended checker version. Certificate validation
repeats the audit without running a prover. Certificates are unsigned.
A required name checks presence only. Review the statements as well.

If you have a fresh export of the original source, compare it with the
new container using the same stable profile. For the examples above the
repository supplies those reference exports.

```bash
target/release/llvtp diff --theory rocq tests/fixtures/rocq/transport.ndjson migrated/rocq/transport.llvtp
target/release/llvtp diff --theory agda tests/fixtures/agda/transport.ndjson migrated/agda/transport.llvtp
```

Starting with 0.2.1, an explicit `--theory` on `diff` checks the theory and
revision of both inputs. Without it, binary containers can still be compared
across profiles. In 0.2.0, also run `llvtp info` on each container and verify
that it reports `theory rocq revision 1` or `theory agda revision 1` as
appropriate. A draft can have the same declaration digests.

An exit status of 0 means the declarations and their dependencies have the
same semantic digests. Regenerated source can rename bound variables.
For example, recovering `Natural.v` from v0.1.2 and rechecking it with
9.3.1 changes an inner `n` to `n0` while preserving all eight declarations
under this comparison. Exact bytes and module digests can therefore differ
even between two new exports.

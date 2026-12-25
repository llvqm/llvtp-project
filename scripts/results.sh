#!/bin/bash
# Prints the SHA-256 of modules, exports and certificates that are made from
# tests/fixtures. They must be the same on every system. CI compares them.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
cargo build --quiet --release -p llvtp-cli
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
for version in 4.35.0 4.36.0 4.37.0; do
    name="core-$version"
    target/release/llvtp import "tests/fixtures/$name.ndjson" -o "$work/$name.llvtp"
    # Divided like the containers in tests/abi/1.0.
    target/release/llvtp import "tests/fixtures/$name.ndjson" --module-terms 300 \
        -o "$work/$name-parts.llvtp"
    target/release/llvtp export "$work/$name-parts.llvtp" -o "$work/$name.ndjson"
    target/release/llvtp check "$work/$name.llvtp" --cross-check \
        --certificate "$work/$name.cert"
done >&2
cd "$work"
shasum -a 256 -- *

#!/bin/bash
# Prints the SHA-256 of modules, exports and certificates that are made from
# tests/fixtures. They must be the same on every system. CI compares them.
set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --quiet --locked --release -p llvtp-cli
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
export ROCQ_PREFIX="${ROCQ_PREFIX:-$HOME/.opam/llvtp-rocq-9.3.1}"
export AGDA_PREFIX="${AGDA_PREFIX:-$HOME/.local/share/llvtp/agda-2.9.0}"
export LLVTP_ROCQ_EXPORTER=target/rocq-exporter
scripts/rocq_exporter.sh >&2

# The generated export is the input, so this also checks both real exporters.
# Compare each stage to the published record before comparing across systems.
profile() {
    local theory=$1 module=$2 short=$3 theorem=$4
    local input="tests/fixtures/$1" name="$1-$3" prefix suffix
    local base="$work/$name" reference="tests/abi/1.1/$name"
    shift 4
    if [[ $theory == rocq ]]; then
        prefix=$ROCQ_PREFIX
        suffix=v
        scripts/rocq_export.sh "$base.ndjson" "$input/$module.v"
    else
        prefix=$AGDA_PREFIX
        suffix=agda
        scripts/agda_export.sh "$base.ndjson" "$input/$module.agda" "$@" "$theorem"
    fi
    cmp "$input/$short.ndjson" "$base.ndjson"
    target/release/llvtp import --theory "$theory" "$base.ndjson" -o "$base.llvtp"
    cmp "$reference.llvtp" "$base.llvtp"
    target/release/llvtp info --theory "$theory" "$base.llvtp" | sed -n 's/^module //p' >"$base.digest"
    cmp "$reference.digest" "$base.digest"
    target/release/llvtp export --theory "$theory" "$base.llvtp" -o "$base.$suffix"
    target/release/llvtp check --theory "$theory" --toolchain "$prefix" "$base.llvtp" \
        --require "$module.$theorem" --certificate "$base.cert"
    cmp "$reference.cert" "$base.cert"
    target/release/llvtp certificate --theory "$theory" "$base.llvtp" "$reference.cert"
}
{
    profile rocq Transport transport transport_refl
    profile rocq Natural natural add_zero
    profile rocq Lists lists append_assoc
    profile agda Transport transport transport-refl
    profile agda Natural natural add-zero
    profile agda Lists lists append-assoc first
} >&2
cd "$work"
export LC_ALL=C
shasum -a 256 -- *

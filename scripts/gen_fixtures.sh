#!/bin/bash
# Regenerates core-*.ndjson and witness-*.ndjson in tests/fixtures from the
# installed Lean toolchains.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
pids=()
for version in 4.35.0 4.36.0 4.37.1; do
    # `sorryAx` is there as an axiom that nothing depends on.
    scripts/lean_export.sh "$version" "tests/fixtures/core-$version.ndjson" Init \
        Nat.add Nat.sub_self funext propext Classical.choice List.map_id \
        PSigma.casesOn Lean.opaqueId sorryAx &
    pids+=($!)
done
# Usage: witnesses VERSION [CONSTANT FIXTURE]...
witnesses() {
    local version=$1 lib="$work/$1"
    shift
    mkdir "$lib"
    "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v$version/bin/lean" \
        -o "$lib/Witnesses.olean" tests/fixtures/witnesses.lean >&2
    while [ $# -gt 0 ]; do
        LEAN_PATH="$lib" scripts/lean_export.sh "$version" \
            "tests/fixtures/witness-$2.ndjson" Witnesses "$1"
        shift 2
    done
}
witnesses 4.36.0 accTheorem acc-theorem accIntro acc-intro &
pids+=($!)
witnesses 4.37.1 partialEta partial-eta propEta prop-eta &
pids+=($!)
for pid in "${pids[@]}"; do wait "$pid"; done

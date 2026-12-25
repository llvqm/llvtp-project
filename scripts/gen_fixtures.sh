#!/bin/bash
# Regenerates tests/fixtures/core-*.ndjson from the installed Lean toolchains.
set -euo pipefail
cd "$(dirname "$0")/.."
for version in 4.35.0 4.36.0 4.37.1; do
    # `sorryAx` is there as an axiom that nothing depends on.
    scripts/lean_export.sh "$version" "tests/fixtures/core-$version.ndjson" Init \
        Nat.add Nat.sub_self funext propext Classical.choice List.map_id \
        PSigma.casesOn Lean.opaqueId sorryAx &
    pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done

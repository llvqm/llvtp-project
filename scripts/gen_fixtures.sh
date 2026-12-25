#!/bin/bash
# Regenerates core-*.ndjson, rules-*.ndjson and witness-*.ndjson in tests/fixtures
# from the installed Lean toolchains.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
pids=()
for version in 4.35.0 4.36.0 4.37.0; do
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
witnesses 4.37.0 partialEta partial-eta propEta prop-eta &
pids+=($!)
# Usage: rules VERSION
rules() {
    local version=$1 lib="$work/rules-$1" name names=()
    local lean="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v$version/bin/lean"
    mkdir "$lib"
    "$lean" -o "$lib/Rules.olean" tests/fixtures/rules.lean >&2
    cat >"$lib/names.lean" <<'LEAN'
import Rules
import Lean
run_cmd do
  let env ← Lean.getEnv
  for name in env.header.moduleData[(env.getModuleIdx? `Rules).get!.toNat]!.constNames do
    IO.println name
LEAN
    # Without what Lean defines for its own use.
    while IFS= read -r name; do
        names+=("$name")
    done < <(LEAN_PATH="$lib" "$lean" "$lib/names.lean" | LC_ALL=C sort | grep -vE \
        'izeOf|_private|noConfusion|injEq|\.inj$|_unsafe_rec|_sunfold|\.eq_|\._f$|below|brecOn|casesOn|recOn|ctorIdx|ctorElim|toCtorIdx|_flat_ctor|_default|_inherited|\.elim$|ofNat|match_')
    LEAN_PATH="$lib" scripts/lean_export.sh "$version" \
        "tests/fixtures/rules-$version.ndjson" Rules "${names[@]}"
}
rules 4.37.0 &
pids+=($!)
for pid in "${pids[@]}"; do wait "$pid"; done

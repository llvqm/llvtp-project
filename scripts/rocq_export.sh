#!/bin/bash
# Usage: rocq_export.sh OUTPUT SOURCE.v
#
# Compiles a file that needs only Rocq's core library, and exports what the kernel
# made of it. The output does not contain the source. See rocq_exporter.sh for how to
# build the exporter.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
prefix=$(cd "${ROCQ_PREFIX:-$HOME/.opam/llvtp-rocq-9.3.1}" && pwd -P)
version=$("$prefix/bin/rocq" --print-version)
if [[ ${version%% *} != 9.3.1 ]]; then
    echo "Rocq 9.3.1 required, found ${version%% *}" >&2
    exit 1
fi
exporter="$root/target/rocq-exporter"
library=$(basename "$2" .v)
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
cp "$2" "$work/$library.v"
cat >"$work/llvtp_run.v" <<EOF
Require $library.
Declare ML Module "llvtp-rocq-export.plugin".
LLVTP Export "$library" "export.ndjson".
EOF
rocq() {
    env -i HOME="$work" PATH=/usr/bin:/bin "$prefix/bin/rocq" compile -q -Q . "" "$@"
}
(cd "$work" && rocq "$library.v" && rocq -I "$exporter/src" -I "$exporter" llvtp_run.v)
cp "$work/export.ndjson" "$1"

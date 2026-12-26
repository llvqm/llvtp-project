#!/bin/bash
# Usage: rocq_exporter.sh
#
# Builds the plugin in rocq/ that exports what Rocq's kernel has, for the Rocq in
# $ROCQ_PREFIX. The result is in target/rocq-exporter, which is where the tests and
# rocq_export.sh look for it. Nothing is installed into Rocq.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
prefix=$(cd "${ROCQ_PREFIX:-$HOME/.opam/llvtp-rocq-9.3.1}" && pwd -P)
version=$("$prefix/bin/rocq" --print-version)
if [[ ${version%% *} != 9.3.1 ]]; then
    echo "Rocq 9.3.1 required, found ${version%% *}" >&2
    exit 1
fi
build="$root/target/rocq-exporter"
mkdir -p "$build/src"
cp -p "$root"/rocq/_CoqProject "$root"/rocq/META.* "$build"
# Recompile the OCaml plugin even if a different switch built an older copy.
cp "$root"/rocq/src/* "$build/src"
cd "$build"
export PATH="$prefix/bin:$PATH"
# Its warnings are about documentation and installation, which are not used.
rocq makefile -f _CoqProject -o Makefile 2>makefile.log || {
    cat makefile.log >&2
    exit 1
}
make --silent

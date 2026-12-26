#!/bin/bash
# Install the CI toolchains below a fresh directory. No user switch is selected.
# The cache only needs the installed switch and the Agda prefix.
set -euo pipefail
mkdir -p "$1"
root=$(cd "$1" && pwd -P)
export OPAMROOT="$root/opam"
unset OPAMSWITCH OPAM_SWITCH_PREFIX
agda="$root/agda-2.9.0"
switch=llvtp-rocq-9.3.1
if [[ -e "$OPAMROOT" || -e "$agda" ]]; then
    echo "Choose a fresh directory for the CI toolchains" >&2
    exit 1
fi
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
cd "$work"
case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)
        agda_platform=linux
        agda_sha=a9f9b19dc911b363e97f7f7938ae642d02e814f71d2e1eec5428825f1aede786
        opam_platform=x86_64-linux
        opam_sha=b533d393a6967150d6ef41cb3d71e147e93ecbabeb59e921aa412c0ae79ebe3d
        ;;
    Darwin-arm64)
        agda_platform=macOS-arm64
        agda_sha=7865f46ce9eba13b2620405a59b2316ce38ec3b14a50a860546f45173a82d343
        opam_platform=arm64-macos
        opam_sha=3e7f67bda3ba0bf72f597917b17dc337ed5a1bd48224df8b747bb35ce05c569e
        ;;
    *) echo "There is no CI toolchain for this system" >&2; exit 1 ;;
esac

curl -fsSL --retry 3 -o agda.tar.xz \
    "https://github.com/agda/agda/releases/download/v2.9.0/Agda-v2.9.0-$agda_platform.tar.xz"
echo "$agda_sha  agda.tar.xz" | shasum -a 256 -c -
# Without an existing data directory Agda falls back to the user profile.
mkdir -p "$agda/bin" "$agda/share"
tar -xJf agda.tar.xz -C "$agda/bin" agda
HOME="$work" AGDA_DIR="$work" Agda_datadir="$agda/share" "$agda/bin/agda" --setup
test -f "$agda/share/2.9.0/lib/prim/Agda/Primitive.agda"

curl -fsSL --retry 3 -o opam \
    "https://github.com/ocaml/opam/releases/download/2.6.1/opam-2.6.1-$opam_platform"
echo "$opam_sha  opam" | shasum -a 256 -c -
chmod +x opam
# GitHub's Ubuntu runners restrict creation of user namespaces.
if [[ "$opam_platform" == x86_64-linux && ${GITHUB_ACTIONS:-} == true ]]; then
    ./opam init --bare --no-setup --yes --disable-sandboxing
else
    ./opam init --bare --no-setup --yes
fi
./opam switch create "$switch" ocaml-base-compiler.5.5.2 --no-switch --yes --jobs="${OPAMJOBS:-3}"
./opam install --switch="$switch" rocq-core.9.3.1 --yes --jobs="${OPAMJOBS:-3}"

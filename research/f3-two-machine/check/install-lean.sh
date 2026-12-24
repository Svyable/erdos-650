#!/usr/bin/env bash
# Install the pinned Lean release from GitHub releases (no elan network fetch).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); source "$here/pins.env"
dest=${1:?usage: install-lean.sh DEST}
mkdir -p "$dest"; cd "$dest"
curl -sSfL -o lean.tar.zst "https://github.com/leanprover/lean4/releases/download/v$LEAN_VERSION/lean-$LEAN_VERSION-linux.tar.zst"
sha256sum lean.tar.zst | tee lean.tar.zst.sha256
tar -I zstd -xf lean.tar.zst && rm lean.tar.zst
"$dest/lean-$LEAN_VERSION-linux/bin/lean" --version

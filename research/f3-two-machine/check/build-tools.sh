#!/usr/bin/env bash
# Build lean4export, comparator (with the from-export patch) and nanoda at pinned revisions.
# Needs network (git clones); run before the network is cut. PATH must hold the pinned lean/lake.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); source "$here/pins.env"
dest=${1:?usage: build-tools.sh DEST [lean4export|comparator|nanoda]...}; shift
mkdir -p "$dest"; cd "$dest"
want=${*:-lean4export comparator nanoda}
fetch() { git init -q "$1"; git -C "$1" fetch -q --depth 1 "$2" "$3"; git -C "$1" checkout -q FETCH_HEAD; }
for t in $want; do case $t in
  lean4export)
    fetch lean4export https://github.com/leanprover/lean4export "$LEAN4EXPORT_REV"
    (cd lean4export && echo "leanprover/lean4:v$LEAN_VERSION" > lean-toolchain && lake build) ;;
  comparator)
    fetch comparator https://github.com/leanprover/comparator "$COMPARATOR_REV"
    (cd comparator && git apply "$here/comparator-from-export.patch" && rm -f lake-manifest.json && lake build comparator) ;;
  nanoda)
    fetch nanoda_lib https://github.com/ammkrn/nanoda_lib "$NANODA_REV"
    (cd nanoda_lib && cargo build --release --locked 2>/dev/null || cargo build --release) ;;
esac; done

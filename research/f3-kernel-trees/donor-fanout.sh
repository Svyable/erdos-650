#!/usr/bin/env bash
# donor-fanout.sh prepare|piece|verify-piece|final TOOLS BASE WORK RAW [SHARDS [INDEX]]
set -euo pipefail
mode=$1 tools=$2 base=$3 work=$4 raw=$5
here=$(cd "$(dirname "$0")" && pwd)
math=$(realpath "${F3_MATHLIB:?set F3_MATHLIB}")
tools=$(realpath "$tools")
raw=$(realpath "$raw")
base=$(realpath "$base")
donor=$(basename "$raw" .json)
donor="P${donor#p_}"
test "$(git -C "$tools" rev-parse HEAD)" = 38aeaf9355d4470dd1636985a615dfddc5d1318a
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd "$base" && sha256sum --strict --quiet -c SHA256SUMS-olean.txt)
plan() { python3 -I "$here/donor-fanout.py" "$1" "$work" "$donor" "$raw" "${@:2}"; }

case "$mode" in
  prepare)
    test ! -e "$work"
    python3 -I "$here/split-limits.py" "$tools/research/f3-kernel-trees/split.py"
    # Abort only after prerequisite compilation succeeded. Use a guarded one-off
    # copy at the original location so its relative source lookup is unchanged.
    original="$tools/research/f3-kernel-trees/check.sh"
    check="$tools/research/f3-kernel-trees/check-fanout-prepare.sh"
    python3 -I - "$original" "$check" <<'PY'
from pathlib import Path
import sys
p, out = map(Path, sys.argv[1:])
src = p.read_text()
at = '  for p in $profiles; do grep -E \'/(Q[0-9]+|Root)$\' "$p/modules.txt"; done |'
if src.count(at) != 1:
    raise SystemExit("checkpoint anchor missing or ambiguous")
out.write_text(src.replace(at, '  echo "F3_PREPARE_COMPLETE"\n  exit 0\n' + at))
PY
    F3_MATHLIB="$math" F3_BASE="$base" F3_WORK="$work" F3_JOBS=4 TABLE_ROWS=24 \
      F3_FAMILY_ROWS=128 F3_FAMILY_SHADOW=1 CH=350 G=4 \
      bash "$check" "$raw" 2>&1 | tee "$work.prepare.log"
    grep -Fx F3_PREPARE_COMPLETE "$work.prepare.log"
    test -s "$work/$donor/Subs.olean"
    (cd "$work" && sha256sum --strict --quiet -c "$base/SHA256SUMS-olean.txt")
    plan plan
    exit 0
    ;;
  piece|verify-piece|final) ;;
  *) exit 2 ;;
esac

work=$(realpath "$work")
shards=$(realpath -m "$6")
if [ "$mode" = verify-piece ]; then
  plan verify-piece --batch "$7" --shards "$shards"
  exit 0
fi
if [ "$mode" = final ]; then
  plan join --shards "$shards"
fi
cd "$work"
export LEAN_PATH="$work:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean "$math"/../*/.lake/build/lib/lean; do
  if [ -d "$l" ]; then export LEAN_PATH="$LEAN_PATH:$l"; fi
done
compile() {
  local m=$1
  if ! elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then
    cat "$m.log" >&2; exit 1
  fi
  echo "ok $m"
}
export -f compile
if [ "$mode" = piece ]; then
  plan list --batch "$7" | xargs -r -P 2 -n 1 bash -c 'compile "$1"' _
  plan pack --batch "$7" --shards "$shards"
else
  compile "$donor/Root"
  compile "$donor/All"
  python3 -I "$tools/research/f3-kernel-trees/audit.py" "$work" \
    "$donor.closed" KernelTree.dfs_sound KernelTree.profile_sound \
    KernelTree.search_le_left KernelTree.search_le_right KernelTree.famOK_of_append \
    KernelTree.famsOK_of_slices KernelTree.familyShard_offset_control \
    KernelTree.liveCover_of_supermask KernelTree.familyShadow_superset_control \
    KernelTree.familyShadow_missing_vertex_control KernelTree.familyShadow_same_size_control
  sha256sum --strict --quiet -c "$base/SHA256SUMS-olean.txt"
  tar -C "$work" -I 'zstd -T0 -3' -cf "$shards/$donor.tar.zst" "$donor"
fi

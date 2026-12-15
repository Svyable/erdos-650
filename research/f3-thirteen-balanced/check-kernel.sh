#!/usr/bin/env bash
# Run after check-model.sh has prepared the pinned core objects.
set -euo pipefail

w=${1:?provide the check-model object directory}
src=${2:?provide the research source directory}
pin=leanprover/lean4:v4.33.1
python3 "$src/generate-kernel.py" "$w"
cp "$src"/{RankChunks,BalancedWindow}.lean "$w"/
cd "$w"
compile() {
  local module=$1
  if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$module.lean"; then
    return 1
  fi
  if ! elan run "$pin" lean -DwarningAsError=true -o "$module.olean" "$module.lean" >"$module.log" 2>&1; then
    cat "$module.log" >&2
    return 1
  fi
  cat "$module.log"
  printf '%s EXIT=0\n' "$module"
}
compile RankChunks
while IFS= read -r module; do
  compile "$module"
done < rank-modules.txt
compile RankDecision
compile BalancedWindow

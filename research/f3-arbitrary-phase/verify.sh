#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' Base.lean Cuts.lean Lower.lean Upper.lean Residual.lean Solution.lean; then exit 1; fi
cp Base.lean Cuts.lean Lower.lean Upper.lean Residual.lean Solution.lean "$work/"
export LEAN_PATH="$work"
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$dep"
done
export PATH="$(lean --print-prefix)/bin:$PATH"
cd "$work"
for mod in Base Cuts Lower Upper Residual Solution; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
done
grep -F "'Phase.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
leanchecker --fresh -v Solution

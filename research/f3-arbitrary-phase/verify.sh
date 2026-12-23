#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
if [[ ! -d .lake/packages/mathlib ]]; then
  lake exe cache get $(awk '/^public import/{print $3}' Solution.lean)
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' Challenge.lean Solution.lean; then exit 1; fi
cp Challenge.lean Solution.lean "$work/"
export LEAN_PATH="$work"
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$dep"
done
export PATH="$(lean --print-prefix)/bin:$PATH"
cd "$work"
for mod in Challenge Solution; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  grep -F "'Phase.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]" "$mod.log"
  grep -F "'Phase.rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]" "$mod.log"
  grep -F "'Phase.eighty_two' depends on axioms: [propext, Classical.choice, Quot.sound]" "$mod.log"
done
grep -F "'Phase.exact_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
leanchecker --fresh -v Solution

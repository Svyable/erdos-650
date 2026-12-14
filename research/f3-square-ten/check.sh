#!/usr/bin/env bash
# Run from the pinned mathlib environment, or use the companion workflow.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version | grep -F 'version 4.36.0'
bin="$(lean --print-prefix)/bin"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
python3 - <<'PY'
from pathlib import Path
src = Path("../f3-triangles/F3Nine.lean").read_text()
expected = src[src.index("namespace Erdos650Three"):src.index("theorem hall_all_small")]
stmt = Path("Statement.lean").read_text()
if stmt[stmt.index("namespace Erdos650Three"):].strip() != (expected + "end Erdos650Three").strip():
    raise SystemExit("Statement drift against F3Nine")
PY
cp ../f3-twelve-extrema/Extremal.lean ../f3-twelve-actual/Regular.lean *.lean "$w"
cd "$w"
export LEAN_PATH="$w:${LEAN_PATH:-}"
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe)\b' *.lean; then exit 1; fi
mods=(Extremal Regular Sweep Statement Matching PathCount Projection Optimize Bands Power)
names=(Erdos650Twelve.Sweep.{sweep,geometry_ten,regular_ten,window_ten}
  Erdos650Twelve.nat_square_ten Erdos650Three.{neighborhood_ten,padded,good_ten,f3_square_ten}
  ThreeCuts.{twins,paths,projection,optimize}
  Erdos650Twelve.{band_projection,regular_projection,window_projection}
  Erdos650Three.{neighborhood_power,power_deficit,good_power,f3_power,f3_both,million})
for m in "${mods[@]}"; do
  lean -j2 -s65536 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee -a log
done
for n in "${names[@]}"; do
  grep -Fqx "'$n' depends on axioms: [propext, Classical.choice, Quot.sound]" log
done
"$bin/leanexport" "${mods[@]}" -- "${names[@]}" > terms.jsonl
"$bin/leanchecker" --from-export terms.jsonl
"$bin/lean4lean" --import terms.jsonl

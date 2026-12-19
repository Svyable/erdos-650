#!/usr/bin/env bash
# Tight Hall cut benchmark on one fixed holdout slice; never touches production trees.
# Slice: P14_4_10_0 with (1,5,6,5,6,10) selected and every compatible block live (95).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kt="$here/../f3-kernel-trees"
w=${W:-$(mktemp -d)}; mkdir -p "$w"; w=$(cd "$w" && pwd)
PY=${PY:-"python3 -I"}
LEAN=${F3_LEAN:-"elan run leanprover/lean4:v4.33.1 lean"}
python3 -O "$kt/tight-hall-control.py"
cp "$kt/TreeDefs.lean" "$w/"
cd "$w"
export LEAN_PATH="$w"
t0=$(date +%s%N); $LEAN -DwarningAsError=true -o TreeDefs.olean TreeDefs.lean
echo "TreeDefs $(( ($(date +%s%N)-t0)/1000000 )) ms"
slice=1,5,6,5,6,10
printf '%-10s %-6s %7s %7s %8s %8s %9s %8s %10s %9s\n' config tight nodes branch primalLP dualLP tokens gen_s replay_ms table_ms > table.txt
for cfg in plain frozen; do
  if [ $cfg = frozen ]; then flags="F3_FREEZE_COLOUR=1 F3_KEY_COVER=1"; else flags=""; fi
  for tight in 0 1; do
    tag=${cfg}_t$tight
    out="$w/p_14_4_10_0_$tag.json"
    env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 $flags F3_TIGHT_HALL=$tight F3_SLICE=$slice \
      $PY "$here/gen_bench.py" 14 4 10 0 "$out" | tail -1
    CH=${CH:-1000} G=${G:-8} TABLE_ROWS=${TABLE_ROWS:-24} python3 -I "$here/slice_lean.py" "$w" "$out"
    if grep -rEn '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' --include='*.lean' "P14_4_10_0_$tag"; then
      echo "forbidden token" >&2; exit 1; fi
    setup=0; total=0
    while read -r m; do
      case "$m" in */Root|*/All) continue;; esac
      t0=$(date +%s%N)
      $LEAN -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; echo "FAILED $m" >&2; exit 1; }
      ms=$(( ($(date +%s%N)-t0)/1000000 )); echo "ok $m ${ms} ms"
      case "$m" in */Subs|*/Q[0-9]*) total=$((total+ms));; *) setup=$((setup+ms));; esac
    done < "P14_4_10_0_$tag/modules.txt"
    python3 - "$out" "$cfg" "$tight" "$total" "$setup" >> table.txt <<'PY'
import json, sys
d = json.load(open(sys.argv[1])); s = d['stats']
print('%-10s %-6s %7d %7d %8d %8d %9d %8.2f %10s %9s' % (sys.argv[2], sys.argv[3], s.get('nodes', 0), s.get('branch', 0),
      s.get('primal_lp', 0), s.get('dual_lp', 0), len(d['toks']), d['seconds'], sys.argv[4], sys.argv[5]))
PY
  done
done
cat table.txt

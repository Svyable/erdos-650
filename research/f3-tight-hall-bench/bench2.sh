#!/usr/bin/env bash
# Stacked tight-Hall cuts on fixed 16-label-rung slices; never touches production trees.
# Each slice is P15_4_10_0 with one block selected and every compatible block live.
# Configs share F3_KEY_COVER=1 so a cut's include child closes by token 7.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kt="$here/../f3-kernel-trees"
w=${W:-$(mktemp -d)}; mkdir -p "$w"; w=$(cd "$w" && pwd)
PY=${PY:-"python3 -I"}
LEAN=${F3_LEAN:-"elan run leanprover/lean4:v4.33.1 lean"}
PROFILE=${PROFILE:-"15 4 10 0"}
SLICES=${SLICES:-"1,5,9,5,9,10 2,8,10,2,8,10"}
tag0=P$(echo $PROFILE | tr ' ' _)
cp "$kt/TreeDefs.lean" "$w/"
cd "$w"
export LEAN_PATH="$w"
$LEAN -DwarningAsError=true -o TreeDefs.olean TreeDefs.lean > /dev/null
printf '%-14s %-6s %7s %7s %8s %7s %7s %9s %8s %10s %8s %9s\n' slice config nodes branch primalLP tight second tokens gen_s replay_ms base_ms table_ms > table.txt
idx=0
for sl in $SLICES; do
  idx=$((idx+1))
  for cfg in prod base cut1 cut2 both; do
    case $cfg in
      prod) flags="";;
      base) flags="F3_KEY_COVER=1";;
      cut1) flags="F3_KEY_COVER=1 F3_TIGHT_HALL=1";;
      cut2) flags="F3_KEY_COVER=1 F3_SECOND_HALL=1";;
      both) flags="F3_KEY_COVER=1 F3_TIGHT_HALL=1 F3_SECOND_HALL=1";;
    esac
    tag=s${idx}_$cfg
    out="$w/p_$(echo $PROFILE | tr ' ' _)_$tag.json"
    mod="${tag0}_$tag"
    env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 F3_NODE_CAP=${F3_NODE_CAP:-400000} $flags F3_SLICE=$sl \
      $PY "$here/gen_bench.py" $PROFILE "$out" | tail -1 | cut -c1-300 || true
    if [ ! -f "$out" ]; then printf '%-14s %-6s node cap reached\n' "$sl" "$cfg" >> table.txt; continue; fi
    CH=${CH:-1000} G=${G:-8} TABLE_ROWS=${TABLE_ROWS:-24} python3 -I "$here/slice_lean.py" "$w" "$out" > /dev/null
    if grep -rEn '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' --include='*.lean' "$mod"; then
      echo "forbidden token" >&2; exit 1; fi
    setup=0; total=0; base=0
    while read -r m; do
      case "$m" in */Root|*/All) continue;; esac
      t0=$(date +%s%N)
      $LEAN -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; echo "FAILED $m" >&2; exit 1; }
      ms=$(( ($(date +%s%N)-t0)/1000000 ))
      case "$m" in */Subs|*/Q[0-9]*) total=$((total+ms));; */Base) base=$ms;; *) setup=$((setup+ms));; esac
    done < "$mod/modules.txt"
    python3 - "$out" "$sl" "$cfg" "$total" "$base" "$setup" >> table.txt <<'PY'
import json, sys
d = json.load(open(sys.argv[1])); s = d['stats']
print('%-14s %-6s %7d %7d %8d %7d %7d %9d %8.2f %10s %8s %9s' % (sys.argv[2], sys.argv[3], s.get('nodes', 0), s.get('branch', 0),
      s.get('primal_lp', 0), s.get('tight_branch', 0), s.get('second_branch', 0), len(d['toks']), d['seconds'], sys.argv[4], sys.argv[5], sys.argv[6]))
PY
    cat table.txt | tail -1
  done
done
cat table.txt

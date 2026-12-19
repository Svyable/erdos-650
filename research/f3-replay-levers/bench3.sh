#!/usr/bin/env bash
# Replay-time levers on one fixed, already-closed 16-label tree (P15_3_9_0 from replay/).
# Measures wall time and peak memory of the piece replay under different shard sizes,
# file groupings and job counts, and under a timing-only checker variant.
# Never touches production replays or unfinished trees.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kt="$here/../f3-kernel-trees"
w=${W:-$(mktemp -d)}; mkdir -p "$w"; w=$(cd "$w" && pwd)
LEAN=${F3_LEAN:-"elan run leanprover/lean4:v4.33.1 lean"}
TREE=${TREE:-p_15_3_9_0}
name=P${TREE#p_}
cp "$kt/TreeDefs.lean" "$here/TreeDefsFast.lean" "$w/"
cd "$w"
export LEAN_PATH="$w"
gzip -dc "$kt/replay/$TREE.json.gz" > "$w/$TREE.json"
$LEAN -DwarningAsError=true -o TreeDefs.olean TreeDefs.lean > /dev/null
$LEAN -DwarningAsError=true -o TreeDefsFast.olean TreeDefsFast.lean > /dev/null
TIMEBIN=/usr/bin/time; [ -x "$TIMEBIN" ] || TIMEBIN=""

compile_one() {  # module path; prints "module seconds maxrss_kb"
  local m=$1
  if [ -n "$TIMEBIN" ]; then
    $TIMEBIN -f "%e %M" -o "$m.time" $LEAN -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 \
      || { cat "$m.log"; echo "FAILED $m" >&2; return 1; }
    echo "$m $(cat "$m.time")"
  else
    local t0=$(date +%s%N)
    $LEAN -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; echo "FAILED $m" >&2; return 1; }
    echo "$m $(( ($(date +%s%N)-t0)/1000000 ))e-3 0"
  fi
}
export -f compile_one; export LEAN TIMEBIN

split_tree() {  # CH G -> writes modules into $name/
  CH=$1 G=$2 TABLE_ROWS=24 F3_FAMILY_SHADOW=1 python3 -I "$kt/split.py" "$w" "$w/$TREE.json"
}

forbid() {
  if grep -rEn '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' --include='*.lean' "$@"; then
    echo "forbidden token" >&2; exit 1; fi
}

# Shared prefix: table, Base, Subs at the production shard size.
split_tree 350 4
forbid "$name" TreeDefsFast.lean
: > setup.txt
grep -E '/TableData$' "$name/modules.txt" | while read -r m; do compile_one "$m" >> setup.txt; done
mapfile -t rows < <(grep -E '/TableRows[0-9]+$' "$name/modules.txt")
for j in 2 4; do
  t0=$(date +%s%N)
  printf '%s\n' "${rows[@]}" | xargs -P "$j" -I{} bash -c 'compile_one "$@"' _ {} > "rows_$j.txt"
  wall=$(( ($(date +%s%N)-t0)/1000000 ))
  awk -v j="$j" -v w="$wall" '{s+=$2; if ($3>r) r=$3} END {printf "table rows jobs=%d files=%d wall=%.1fs cpu_sum=%.1fs peak=%d MB\n", j, NR, w/1000, s, r/1024}' "rows_$j.txt" | tee -a setup_summary.txt
done
compile_one "$name/Base" >> setup.txt
awk '{printf "  %s %.1f s %d MB\n", $1, $2, $3/1024}' setup.txt | tee -a setup_summary.txt

# Startup cost: an empty module that imports Subs.
run_q() {  # label jobs files...
  local label=$1 jobs=$2; shift 2
  local t0=$(date +%s%N)
  printf '%s\n' "$@" | xargs -P "$jobs" -I{} bash -c 'compile_one "$@"' _ {} > "q_$label.txt"
  local wall=$(( ($(date +%s%N)-t0)/1000000 ))
  awk -v l="$label" -v j="$jobs" -v w="$wall" '{s+=$2; if ($3>r) r=$3} END {printf "%-22s jobs=%d files=%4d wall=%7.1fs cpu_sum=%7.1fs peak=%5d MB\n", l, j, NR, w/1000, s, r/1024}' "q_$label.txt" | tee -a results.txt
}

config() {  # label CH G jobs
  local label=$1 ch=$2 g=$3 jobs=$4
  rm -f "$name"/Q*.lean "$name"/Q*.olean
  split_tree "$ch" "$g" > /dev/null
  forbid "$name"
  if ! cmp -s "$name/Subs.lean" subs_compiled.lean; then
    compile_one "$name/Subs" > /dev/null; cp "$name/Subs.lean" subs_compiled.lean
  fi
  mapfile -t qs < <(grep -E '/Q[0-9]+$' "$name/modules.txt")
  run_q "$label" "$jobs" "${qs[@]}"
}

: > results.txt
compile_one "$name/Subs" > /dev/null; cp "$name/Subs.lean" subs_compiled.lean
printf 'import %s.Subs\n' "$name" > Empty.lean
compile_one Empty | awk '{printf "startup (import Subs): %.2f s, %d MB\n", $2, $3/1024}' | tee -a results.txt

# Run 50426215723 measured CH/G (no effect, 579-606 s wall) and jobs=4 (583 -> 400 s).
config prod_CH350_G4 350 4 2
config CH350_G1 350 1 2

# Timing-only checker variant on the production pieces.
config prod_rerun_CH350_G4 350 4 2   # noise check; restores the CH=350 G=4 Q files
python3 -I - "$w" "$name" <<'PY'
import os, re, sys
w, name = sys.argv[1], sys.argv[2]
base = open(f'{w}/{name}/Base.lean').read()
fams = re.search(r'def fams : List \(List Nat\) := \[(.*)\]\n', base).group(1)
masks = [sum(1 << int(i) for i in c.split(',') if i) for c in re.findall(r'\[([0-9,]*)\]', fams)]
def braun(ix):
    if not ix: return '.nil'
    return f'(.node {braun(ix[1::2])} m{ix[0]} {braun(ix[2::2])})'
out = [f'import {name}.Subs\nimport TreeDefsFast\nset_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n']
out += [f'def m{j} : Nat := {m}' for j, m in enumerate(masks)]
out += [f'def ft : MT := {braun(list(range(len(masks))))}',
        f'theorem ft_ok : (List.range nf).all (fun j => decide (ft.get j = some (adjOf F W j))) = true := by decide +kernel',
        f'end {name}\n']
open(f'{w}/{name}/FastFams.lean', 'w').write('\n'.join(out))
for fn in sorted(os.listdir(f'{w}/{name}')):
    if re.fullmatch(r'Q\d+\.lean', fn):
        s = open(f'{w}/{name}/{fn}').read()
        s = s.replace(f'import {name}.Subs', f'import {name}.FastFams')
        s = s.replace('pieceOK p vs vt A W F nf subs', 'pieceOKF p vs vt ft nf subs')
        open(f'{w}/{name}/F{fn}', 'w').write(s)
PY
forbid "$name"
compile_one "$name/FastFams" | awk '{printf "fast family table: %.1f s, %d MB\n", $2, $3/1024}' | tee -a results.txt
mapfile -t fq < <(ls "$name"/FQ*.lean | sed 's/\.lean$//' | sort -V)
run_q fast_CH350_G4 2 "${fq[@]}"
run_q fast_CH350_G4_jobs4 4 "${fq[@]}"

# Per-piece costs from the G=1 run, against what each piece holds.
CH=350 python3 -I "$here/piece_costs.py" "$w/$TREE.json" "$w/q_CH350_G1.txt" | tee -a results.txt
echo; echo "== results =="; cat setup_summary.txt results.txt

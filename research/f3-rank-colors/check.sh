#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
: "${F3_RANK_MATHLIB_ROOT:?Use a checkout with the pinned Mathlib source and cache}"
pin=leanprover/lean4:v4.36.0
mathpin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
ml="$F3_RANK_MATHLIB_ROOT"
if [[ -d "$ml/.lake/packages/mathlib" ]]; then ml="$ml/.lake/packages/mathlib"; fi
test "$(git -C "$ml" rev-parse HEAD)" = "$mathpin"
test "$(cat "$F3_RANK_MATHLIB_ROOT/lean-toolchain")" = "$pin"
printf 'Source HEAD: %s\nMathlib: %s\n' "$(git rev-parse HEAD)" "$mathpin"
elan run "$pin" lean --version
LP=$(cd "$F3_RANK_MATHLIB_ROOT" && elan run "$pin" lake env printenv LEAN_PATH)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
export LEAN_PATH="$w:$LP"
for entry in \
  'DistinctGap:research/f3-ten-gap/DistinctGap.lean' \
  'F3Nine:research/f3-triangles/F3Nine.lean' \
  'Endpoint:research/f3-ten-endpoint/Endpoint.lean' \
  'F3TenEndpoint:research/f3-ten-endpoint/F3Ten.lean' \
  'RankColors:research/f3-rank-colors/RankColors.lean' \
  'GridBridge:research/f3-rank-colors/GridBridge.lean' \
  'ActualBridge:research/f3-rank-colors/ActualBridge.lean'; do
  name=${entry%%:*}
  src=${entry#*:}
  if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then exit 1; fi
  elan run "$pin" lean -DwarningAsError=true -o "$w/$name.olean" "$src" | tee "$w/$name.log"
done
python3 - "$w" <<'PY'
import re,sys
from pathlib import Path
w=Path(sys.argv[1]);allowed={'propext','Classical.choice','Quot.sound'}
expected={
 'RankColors': {'empty_shape_patterns','dimension_certificate','dimension_cases','mem_pick','row_cross','col_cross','crossOK_of_realizes','ranked_nine_impossible','gen_complete','patterns344','patterns434','patterns443','patternA_impossible','patternB_impossible'},
 'GridBridge': {'coord_strict','coord_surj','coord_inj','color_spec','point_inj','point_surj','gridColor_some','pick_grid_length','grid_eight_capacity','ap_eleven_eight','regular_twelve_gate','sharp_grid_eight'},
 'ActualBridge': {'actual_good_le_eight','actual_aligned_good_le_six','actual_twelve_pair_wall43'}}
for p in w.glob('*.log'):
    s=p.read_text()
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    if 'sorryAx' in s or not rows:
        raise SystemExit(f'bad audit {p}')
    for name,row in rows:
        if not {x.strip() for x in row.split(',') if x.strip()}<=allowed:
            raise SystemExit(f'bad axiom {name}: {row}')
    if p.stem in expected and {name for name,_ in rows}!={'Erdos650RankColors.'+x for x in expected[p.stem]}:
        raise SystemExit(f'audit mismatch {p}')
    print(p.stem,len(rows),'STANDARD_ONLY')
PY
python3 research/f3-rank-colors/replay.py >"$w/replay"
python3 -O research/f3-rank-colors/replay.py >"$w/replay-opt"
diff -u "$w/replay" "$w/replay-opt"
cat "$w/replay"
echo RANK_COLOR_EXIT=0

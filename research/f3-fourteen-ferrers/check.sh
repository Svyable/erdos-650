#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
m=$(cd "${F3_MATHLIB:?set F3_MATHLIB to pinned Mathlib checkout with cache}" && pwd)
test "$(git -C "$m" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
pin=leanprover/lean4:v4.33.1
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
src=research/f3-fourteen-ferrers
cp research/f3-twelve-extrema/Extremal.lean research/f3-twelve-actual/Regular.lean \
  research/f3-thirteen-aligned/DeficitReflection.lean research/f3-twelve-complete/StrictCut.lean \
  "$src"/*.lean "$w"/
cd "$w"
export LEAN_PATH="$w:$m/.lake/build/lib/lean"
if [[ -n "${F3_EXTRA_LEAN_PATH:-}" ]]; then export LEAN_PATH="$LEAN_PATH:$F3_EXTRA_LEAN_PATH"; fi
for l in "$m"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$l"; done
lean() {
  if [[ -n "${F3_LEAN:-}" ]]; then "$F3_LEAN" "$@"; else elan run "$pin" lean "$@"; fi
}
lean --version | grep -F 'version 4.33.1'
for f in Extremal Regular DeficitReflection StrictCut Ferrers ProfileFourteen AlignedFourteen DenseFive AlignedFerrers PacketAdapter; do

  if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$f.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" 2>&1 | tee "$f.log"
done
python3 - <<'PY'
import pathlib,re
wanted={
'Ferrers':{'suffixRank_of_right_edge','suffixRank_mem','suffixRank_injOn','suffix_ferrers_capacity',
           'prefix_ferrers_capacity','ferrersCount_eq_sum'},
'ProfileFourteen':{'profile14_certificate','profile14_of_geometry','regular_profile14_of_window'},
'AlignedFourteen':{'aligned_profiles14','aligned_profile14_of_window'},
'AlignedFerrers':{'cutSlots_bounds','minLeft_successor','predOvershoot','strictSuffixRank','strict_ferrers','aligned_fourteen_residual'},
'DenseFive':{'badSearch_false','core_subset','core_forces_equal_left_gaps','dense_packet_false'},
'PacketAdapter':{'packet_translation','packet_compatible','packet_ap','packet_left_gap_inj',
                 'mem_genRow','geometry_535_false','regular_profile14Eight_of_window'}}

allowed={'propext','Classical.choice','Quot.sound'}
for mod,names in wanted.items():
    s=pathlib.Path(mod+'.log').read_text()
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    if len(rows)!=len(names) or {a.split('.')[-1] for a,_ in rows}!=names:
        raise SystemExit(('axiom audit entries',mod,rows))
    for name,ax in rows:
        if not {a.strip() for a in ax.split(',') if a.strip()}<=allowed:
            raise SystemExit(('nonstandard axiom',name,ax))
    print(mod,len(rows),'STANDARD_ONLY')
PY
python3 "$root/$src/replay.py" > normal
python3 -O "$root/$src/replay.py" > optimized
diff -u normal optimized
cat normal
echo FOURTEEN_FERRERS_EXIT=0

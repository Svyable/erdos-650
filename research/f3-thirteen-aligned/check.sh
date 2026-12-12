#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
math=$(cd "${F3_MATHLIB:?set F3_MATHLIB to pinned Mathlib checkout with cache}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git hash-object research/f3-twelve-extrema/Extremal.lean)" = 1f546b9e66a5b94ed17481e04ce0dda01657d147
test "$(git hash-object research/f3-twelve-actual/Regular.lean)" = 08a597e5db24f7fc0a7309227dad8ec5adb53e8c
test "$(git hash-object research/f3-triangles/F3Nine.lean)" = 8ae20a0b88ba7bc355e1476348bf401e2e2db5e9
pin=$(cat research/f3-twelve-complete/lean-toolchain)
test "$pin" = leanprover/lean4:v4.33.1
echo "Source HEAD: $(git rev-parse HEAD)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp research/f3-twelve-extrema/Extremal.lean research/f3-twelve-actual/Regular.lean research/f3-twelve-complete/{Imports,StrictCut,AllWindows,F3Twelve}.lean research/f3-thirteen-aligned/*.lean "$tmp/"
sed 's/^import Mathlib\.Tactic$/import Imports/' research/f3-triangles/F3Nine.lean > "$tmp/F3Nine.lean"
cd "$tmp"
export LEAN_PATH="$tmp:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$l"; done
elan run "$pin" lean --version
if grep -En '\b(sorry|admit|native_decide|axiom|constant|unsafe)\b' -- *.lean; then exit 1; fi
for m in Imports F3Nine Extremal Regular StrictCut AllWindows F3Twelve Saturation Reflection AlignedThirteen DeficitReflection RegularResidual F3Thirteen; do
  echo "Checking $m"
  elan run "$pin" lean -DwarningAsError=true -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
done
python3 - <<'PY'
import pathlib,re
allowed={'propext','Classical.choice','Quot.sound'}
parent=dict(Imports=0,F3Nine=9,Extremal=17,Regular=8,StrictCut=5,AllWindows=4,F3Twelve=4)
expected={
'Saturation': {'full_of_card','erased_valid','ordinary_shape','no_small_anchor','cell_classify'},
'Reflection': {'predecessor_of_good_right','reflected_middle_subset','good_right_capacity','two_full_capacity'},
'AlignedThirteen': {'aligned_profiles','aligned_thirteen'},
'DeficitReflection': {'row_capacity','suffix_of_right_edge','suffix_eligible_card','suffix_cut_capacity','mem_negCoords','mem_revEdges','negCoords_card','revEdges_card','reverse_geometry','prefix_cut_capacity','regular_profile_certificate','regular_thirteen_profiles'},
'RegularResidual': {'regular_thirteen_exact_card','thirteen_obstruction_profile','thirteen_windows_iff_residual'},
'F3Thirteen': {'all_windows_thirteen_of_residual','nat_windows_thirteen_of_residual','hall_all_thirteen_of_residual','f3_eq_of_le_thirteen_of_residual','f3_thirteen_of_residual'}}
for mod in [*parent,*expected]:
    s=pathlib.Path(mod+'.log').read_text()
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    if 'sorryAx' in s: raise SystemExit(('admission',mod))
    for name,row in rows:
        if not {x.strip() for x in row.split(',') if x.strip()}<=allowed:
            raise SystemExit(('unexpected axiom',name,row))
    if mod in parent and len(rows)!=parent[mod]: raise SystemExit(('parent audit count',mod,len(rows)))
    if mod in expected and (len(rows)!=len(expected[mod]) or {name.split('.')[-1] for name,_ in rows}!=expected[mod]):
        raise SystemExit(('audit mismatch',mod,rows))
    print(mod,len(rows),'STANDARD_ONLY')
print('PASS',sum(map(len,expected.values())),'new and',sum(parent.values()),'parent audits')
PY
python3 "$root/research/f3-thirteen-aligned/replay.py" > normal
python3 -O "$root/research/f3-thirteen-aligned/replay.py" > optimized
diff -u normal optimized
cat normal
echo THIRTEEN_ALIGNED_EXIT=0

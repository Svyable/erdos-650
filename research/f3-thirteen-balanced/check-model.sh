#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
math=$(cd "${F3_MATHLIB:?use pinned Mathlib checkout with cache}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git hash-object research/f3-twelve-extrema/Extremal.lean)" = 1f546b9e66a5b94ed17481e04ce0dda01657d147
test "$(git hash-object research/f3-twelve-actual/Regular.lean)" = 08a597e5db24f7fc0a7309227dad8ec5adb53e8c
pin=leanprover/lean4:v4.33.1
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
export LEAN_PATH="$w:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$l"; done
echo "Source HEAD: $(git rev-parse HEAD)"
elan run "$pin" lean --version
for entry in 'Extremal:research/f3-twelve-extrema/Extremal.lean' 'Regular:research/f3-twelve-actual/Regular.lean' 'RankCertificate:research/f3-thirteen-balanced/RankCertificate.lean' 'RankSearch:research/f3-thirteen-balanced/RankSearch.lean' 'RankModel:research/f3-thirteen-balanced/RankModel.lean' 'RankClosure:research/f3-thirteen-balanced/RankClosure.lean'; do
  m=${entry%%:*}; f=${entry#*:}
  if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$f"; then exit 1; fi
  elan run "$pin" lean -DwarningAsError=true -o "$w/$m.olean" "$f" | tee "$w/$m.log"
done
if [[ "${F3_BALANCED_CLOSE:-0}" = 1 ]]; then
  bash research/f3-thirteen-balanced/check-kernel.sh "$w" "$root/research/f3-thirteen-balanced"
fi
python3 - "$w" <<'PY'
from pathlib import Path
import sys,re
w=Path(sys.argv[1])
expected={'Extremal':17,'Regular':8,'RankCertificate':9,'RankSearch':3,'RankModel':14,'RankClosure':2}
if (w/'BalancedWindow.log').exists():
    expected.update(RankChunks=2, RankDecision=1, BalancedWindow=1)
allowed={'propext','Classical.choice','Quot.sound'}
names={'coord_strict','coord_mem','coord_surj','coord_inj','coord_lt','union_surj','good_unique','chosen_good','chosen_of_good','row_good','good_row','left_has_triple','right_has_triple','row_in_gen'}
for m,n in expected.items():
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",(w/(m+'.log')).read_text())
    if len(rows)!=n or (m=='RankModel' and {x.split('.')[-1] for x,_ in rows}!=names):
        raise SystemExit(('audit count',m,rows))
    for a,s in rows:
        if not {x.strip() for x in s.split(',') if x.strip()}<=allowed:raise SystemExit(('bad axiom',a,s))
    print(m,len(rows),'STANDARD_ONLY')
PY
echo BALANCED_MODEL_EXIT=0

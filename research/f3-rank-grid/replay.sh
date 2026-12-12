#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
: "${F3_ELEVEN_MATHLIB:?Set pinned Mathlib checkout}"
test "$(git -C "$F3_ELEVEN_MATHLIB" rev-parse HEAD)" = 065356127b1dc0016f66b7283ce0ce2c4055aa55
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$root/research/f3-ten-gap/DistinctGap.lean" "$d/"
cp "$root/research/f3-triangles/F3Nine.lean" "$d/"
cp "$root/research/f3-ten-endpoint/Endpoint.lean" "$d/"
cp "$root/research/f3-ten-endpoint/F3Ten.lean" "$d/F3TenEndpoint.lean"
cp "$root/research/f3-crossed-row/"{CrossedRow,ActualBridge}.lean "$d/"
cp "$root/research/f3-rank-grid/"*.lean "$d/"
cd "$F3_ELEVEN_MATHLIB"
lake env lean --version | grep '4.35.0-rc2'
lake env bash -c '
set -euo pipefail
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in DistinctGap F3Nine Endpoint F3TenEndpoint CrossedRow ActualBridge RankGrid RankGridAdapter RankGridApex RankGridSharp; do
  if grep -En "\\b(sorry|admit|native_decide)\\b|^[[:space:]]*(axiom|constant)[[:space:]]" "$m.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
done
' bash "$d"
python3 - "$d" <<'PY'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1])
expected={'RankGrid':13,'RankGridAdapter':6,'RankGridApex':3,'RankGridSharp':1}
for f in p.glob('*.log'):
    reports=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",f.read_text())
    if f.stem in expected and len(reports)!=expected[f.stem]: raise SystemExit((f, len(reports)))
    for name,ax in reports:
        if not {x.strip() for x in ax.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}: raise SystemExit((name,ax))
print('PASS 23 new named reports')
PY
echo RANK_GRID_EXIT=0

#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
math=$(cd "${F3_MATHLIB:?set F3_MATHLIB to pinned Mathlib checkout with cache}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
pin=leanprover/lean4:v4.33.1
echo "Source HEAD: $(git rev-parse HEAD)"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cp research/f3-twelve-extrema/Extremal.lean \
   research/f3-twelve-actual/Regular.lean \
   research/f3-twelve-complete/{Imports,StrictCut,AllWindows,F3Twelve}.lean \
   research/f3-thirteen-aligned/{Saturation,Reflection,AlignedThirteen,DeficitReflection,RegularResidual,F3Thirteen}.lean \
   research/f3-thirteen-balanced/{RankCertificate,RankSearch,RankModel,RankClosure,RankChunks,BalancedWindow}.lean \
   research/f3-thirteen-unbalanced/{UnbalancedRankModel,MiddleSixModel,Frontier,RegularReflectionCertificates}.lean \
   research/f3-middle-six-dominance/Dominance.lean \
   research/f3-thirteen-closure/{ClosureSearch,ClosureWindow}.lean \
   "$w/"
sed 's/^import Mathlib\.Tactic$/import Imports/' \
  research/f3-triangles/F3Nine.lean > "$w/F3Nine.lean"
python3 research/f3-thirteen-closure/generate.py \
  --witnesses research/f3-thirteen-unbalanced/witnesses.json \
  --certificates-lean research/f3-thirteen-unbalanced/RegularReflectionCertificates.lean \
  --out "$w"
python3 research/f3-thirteen-balanced/generate-kernel.py "$w"
cd "$w"
export LEAN_PATH="$w:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$l"
done
elan run "$pin" lean --version
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' \
    ClosureSearch.lean ClosureWindow.lean CertData.lean RowData.lean \
    CertDispatch.lean SearchDecision.lean LayerData.lean Chunk*.lean; then
  echo "forbidden token in closure sources" >&2
  exit 1
fi
compile() {
  local m=$1
  echo "Checking $m"
  elan run "$pin" lean -DwarningAsError=true -o "$m.olean" "$m.lean" \
    > "$m.log" 2>&1 || { cat "$m.log" >&2; return 1; }
  cat "$m.log"
}
export -f compile
export pin
for m in Imports F3Nine Extremal Regular StrictCut AllWindows F3Twelve \
    Saturation Reflection AlignedThirteen DeficitReflection RegularResidual \
    F3Thirteen RankCertificate RankSearch RankModel RankClosure RankChunks \
    UnbalancedRankModel MiddleSixModel Frontier Dominance RegularReflectionCertificates \
    ClosureSearch CertData RowData LayerData; do
  compile "$m"
done
# Kernel chunks in parallel; each is an independent decide +kernel equality.
jobs=${F3_JOBS:-2}
{ cat rank-modules.txt; cat chunk-modules.txt; } | \
  xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
for m in RankDecision BalancedWindow SearchDecision CertDispatch ClosureWindow; do
  compile "$m"
done
python3 - <<'PY'
import pathlib, re, sys
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
required = {
    'f3_thirteen', 'f3_eq_of_le_thirteen', 'regularResidual_proved',
    'excl354', 'excl363', 'excl453',
    'middle_six_geometry_impossible', 'checkSteps354',
    'certHit354_impossible', 'balanced_thirteen_window',
    'false_of_checkSteps', 'advance_soundD',
}
seen = set()
for log in pathlib.Path('.').glob('*.log'):
    s = log.read_text()
    if 'sorryAx' in s:
        sys.exit(('sorryAx in', str(log)))
    for name, axioms in re.findall(
            r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s):
        seen.add(name.split('.')[-1])
        bad = {x.strip() for x in axioms.split(',') if x.strip()} - allowed
        if bad:
            sys.exit(('unexpected axioms', name, bad))
missing = required - seen
if missing:
    sys.exit(('missing axiom audits', sorted(missing)))
print('AXIOM_AUDIT_PASS', len(seen), 'audited declarations')
PY
python3 "$root/research/f3-thirteen-closure/replay.py" > replay-normal.txt
python3 -O "$root/research/f3-thirteen-closure/replay.py" > replay-optimized.txt
diff -u replay-normal.txt replay-optimized.txt
cat replay-normal.txt
echo THIRTEEN_CLOSURE_EXIT=0

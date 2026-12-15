#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
pin=leanprover/lean4:v4.33.1
test "$(cat research/f3-twelve-complete/lean-toolchain)" = "$pin"
echo "Source HEAD: $(git rev-parse HEAD)"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
export LEAN_PATH="$w"
elan run "$pin" lean --version
for m in RankCertificate RankSearch; do
  src=research/f3-thirteen-balanced/$m.lean
  if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then exit 1; fi
  elan run "$pin" lean -DwarningAsError=true -o "$w/$m.olean" "$src" | tee "$w/$m.log"
done
python3 - "$w" <<'PY'
from pathlib import Path
import sys,re
p=Path(sys.argv[1])
expected={'RankCertificate':{'mem_pick','genRow_complete','cert1_impossible','cert2_impossible','cert3_impossible','cert4_impossible','cert5_impossible','realizes_subset','containsCert_impossible'},'RankSearch':{'compatible_of_realizes','count_append','search_complete'}}
allow={'propext','Classical.choice','Quot.sound'}
for m,names in expected.items():
    log=(p/(m+'.log')).read_text()
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    if len(rows)!=len(names) or {a.split('.')[-1] for a,_ in rows}!=names:
        raise SystemExit(('audit mismatch',m,rows))
    for a,s in rows:
        if not {x.strip() for x in s.split(',') if x.strip()}<=allow:
            raise SystemExit(('bad axiom',a,s))
    print(m,len(rows),'STANDARD_ONLY')
print('12 standard-only audits')
PY
python3 research/f3-thirteen-balanced/replay.py > "$w/normal"
python3 -O research/f3-thirteen-balanced/replay.py > "$w/optimized"
diff -u "$w/normal" "$w/optimized"
cat "$w/normal"
echo BALANCED_CORE_EXIT=0

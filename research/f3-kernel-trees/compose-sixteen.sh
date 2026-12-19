#!/usr/bin/env bash
# usage: compose-sixteen.sh WORK
#
# WORK is one workspace: the checked 15-label ranked build (Closure,
# RankedRank14, RankedRung, PacketMirror, ...) plus P15_L_H_s/ donor
# directories whose .All modules were compiled against the same checker
# oleans. This script trusts nothing in WORK except Lean:
#   1. it lists the donors whose .All olean exists and prints every
#      reflection orbit still without one (exit 3 if any);
#   2. it emits RankedRank15 with ranked-coverage.py and compiles it;
#   3. it deletes each donor import in turn and requires Lean to fail;
#   4. it runs check-final.sh with F3_REQUIRE_FINAL=1, which builds
#      KernelClosure.first_failure, removes each of its imports in turn,
#      and audits the axioms.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
w=$(cd "${1:?usage: compose-sixteen.sh WORK}" && pwd)
math=$(cd "${F3_MATHLIB:?set F3_MATHLIB to the pinned Mathlib checkout with cache}" && pwd)
LEAN=${F3_LEAN:-"elan run leanprover/lean4:v4.33.1 lean"}
export LEAN_PATH="$w:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean "$math"/../*/.lake/build/lib/lean; do
  if [ -d "$l" ]; then export LEAN_PATH="$LEAN_PATH:$l"; fi
done
cd "$w"
for m in Closure RankedRung PacketMirror; do
  [ -s "$m.olean" ] || { echo "missing checked input: $m.olean" >&2; exit 2; }
done
built=()
for d in P15_*/; do
  p=${d%/}
  if [ -s "$p/All.olean" ]; then built+=("$p"); fi
done
echo "Checked 16-label donor modules (${#built[@]}): ${built[*]:-none}"
missing=$(python3 -I "$here/ranked-coverage.py" 15 --remaining "${built[@]}")
if [ -n "$missing" ]; then
  echo "BLOCKED: these reflection orbits have no checked donor (either name on a line suffices):"
  printf '%s\n' "$missing" | sed 's/^/  /'
  exit 3
fi
python3 -I "$here/ranked-coverage.py" 15 "$w" "${built[@]}"
if grep -En '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' RankedRank15.lean; then
  echo "forbidden token" >&2; exit 1
fi
t0=$(date +%s)
$LEAN -DwarningAsError=true -o RankedRank15.olean RankedRank15.lean > RankedRank15.log 2>&1 \
  || { cat RankedRank15.log >&2; rm -f RankedRank15.olean; echo "FAILED RankedRank15" >&2; exit 1; }
echo "ok RankedRank15 $(( $(date +%s) - t0 ))s"
# Every donor import is load-bearing: without it some instance has no proof.
mapfile -t imports < <(awk '$1 == "import" && $2 ~ /^P15_.*\.All$/ {print $2}' RankedRank15.lean)
[ "${#imports[@]}" -gt 0 ] || { echo "no donor imports in RankedRank15" >&2; exit 1; }
for imp in "${imports[@]}"; do
  neg="NegRankedRank15_${imp%.All}"
  grep -vxF "import $imp" RankedRank15.lean > "$neg.lean"
  if $LEAN -DwarningAsError=true "$neg.lean" > "$neg.expected-failure.txt" 2>&1; then
    rm -f "$neg.lean"
    echo "negative control FAILED: RankedRank15 builds without import $imp" >&2
    exit 1
  fi
  rm -f "$neg.lean"
  echo "negative control: RankedRank15 fails without import $imp"
done
python3 -I "$here/audit.py" "$w" KernelRankedRank15.closes_rank
F3_REQUIRE_FINAL=1 F3_LEAN="$LEAN" "$here/check-final.sh" "$w"

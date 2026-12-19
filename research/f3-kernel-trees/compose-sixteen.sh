#!/usr/bin/env bash
# usage: compose-sixteen.sh WORK [all|prove|neg]
# Both stages consume the same checked donor artifacts. Run positive first.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/negative-control.sh"
w=$(cd "${1:?usage: compose-sixteen.sh WORK [all|prove|neg]}" && pwd)
mode=${2:-all}
case "$mode" in all|prove|neg) ;; *) exit 2 ;; esac
math=$(cd "${F3_MATHLIB:?set F3_MATHLIB to the pinned Mathlib checkout with cache}" && pwd)
LEAN=${F3_LEAN:-"elan run leanprover/lean4:v4.33.1 lean"}
read -r -a lean_flags <<< "${F3_LEAN_FLAGS:-}"
export LEAN_PATH="$w:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean "$math"/../*/.lake/build/lib/lean; do
  if [ -d "$l" ]; then export LEAN_PATH="$LEAN_PATH:$l"; fi
done
cd "$w"
if [[ "$mode" != neg ]]; then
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
  $LEAN "${lean_flags[@]}" -DwarningAsError=true -o RankedRank15.olean RankedRank15.lean > RankedRank15.log 2>&1 \
    || { cat RankedRank15.log >&2; rm -f RankedRank15.olean; echo "FAILED RankedRank15" >&2; exit 1; }
  echo "ok RankedRank15 $(( $(date +%s) - t0 ))s"
  python3 -I "$here/audit.py" "$w" KernelRankedRank15.closes_rank
  F3_REQUIRE_FINAL=1 "$here/check-final.sh" "$w" prove
fi
if [[ "$mode" != prove ]]; then
  test -s RankedRank15.lean && test -s RankedRank15.olean && test -s FirstFailure.olean || exit 1
  mapfile -t imports < <(awk '$1 == "import" && $2 ~ /^P15_[0-9]+_[0-9]+_[01]\.All$/ {print $2}' RankedRank15.lean)
  [[ "${#imports[@]}" == 26 ]] || { echo "expected 26 donor imports" >&2; exit 1; }
  lane=${F3_NEG_LANE:-all}
  [[ "$lane" =~ ^(all|[01])$ ]] || exit 2
  for i in "${!imports[@]}"; do
    if [[ "$lane" != all ]] && (( i % 2 != lane )); then continue; fi
    imp=${imports[$i]}
    profile=${imp%.All}
    neg="NegRankedRank15_$profile"
    grep -vxF "import $imp" RankedRank15.lean > "$neg.lean"
    expect_lean_rejection "$neg.lean" "$neg.expected-failure.txt" "$profile.closed" $LEAN "${lean_flags[@]}"
    rm -f "$neg.lean"
  done
  if [[ "$lane" != 1 ]]; then F3_REQUIRE_FINAL=1 "$here/check-final.sh" "$w" neg; fi
fi

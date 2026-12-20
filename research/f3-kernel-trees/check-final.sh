#!/usr/bin/env bash
# usage: check-final.sh WORK
# WORK is a finished check.sh workspace holding Closure.olean (F3_RANKED=14).
# 1. Compiles FirstFailureSkeleton (first failure at 17 from the 15-mark
#    rung as a hypothesis) warning-fatal and audits it.
# 2. Negative controls: dropping any import of the skeleton, or of
#    FirstFailure, must make Lean fail.
# 3. If RankedRank15.olean is present, compiles FirstFailure and audits
#    KernelClosure.first_failure. Otherwise reports BLOCKED; with
#    F3_REQUIRE_FINAL=1 that is an error.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
w=$(cd "$1" && pwd)
pin=leanprover/lean4:v4.33.1
LEAN=${F3_LEAN:-"elan run $pin lean"}
math=${F3_MATHLIB:?set F3_MATHLIB to the pinned Mathlib checkout}
export LEAN_PATH="$w:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean "$math"/../*/.lake/build/lib/lean; do
  if [ -d "$l" ]; then export LEAN_PATH="$LEAN_PATH:$l"; fi
done
for f in Closure RankedRung; do
  [ -s "$w/$f.olean" ] || { echo "missing $w/$f.olean" >&2; exit 2; }
done
statement='theorem first_failure : IsLeast {m : ℕ | f3 m < m} 17 :='
grep -qxF "$statement" "$here/FirstFailure.lean" || { echo "final statement changed" >&2; exit 1; }
cp "$here/FirstFailureSkeleton.lean" "$here/FirstFailure.lean" "$w/"
cd "$w"
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' \
    FirstFailureSkeleton.lean FirstFailure.lean; then
  echo "forbidden token" >&2; exit 1
fi
build() { $LEAN -DwarningAsError=true -o "$1.olean" "$1.lean" > "$1.log" 2>&1 || { cat "$1.log" >&2; return 1; }; }
neg() {  # neg MODULE: every import line must be required
  local m=$1 line i=0
  while IFS= read -r line; do
    i=$((i+1))
    tmp="Neg${i}_$m"
    grep -vxF "$line" "$m.lean" > "$tmp.lean"
    if $LEAN -DwarningAsError=true "$tmp.lean" > "$tmp.expected-failure.txt" 2>&1; then
      echo "negative control: $m compiled without '$line'" >&2; exit 1
    fi
    echo "negative control: $m fails without '$line'"
    rm -f "$tmp.lean"
  done < <(grep -E '^import ' "$m.lean")
}
build FirstFailureSkeleton
neg FirstFailureSkeleton
want="KernelClosure.ranked_covers KernelClosure.f3_exact KernelClosure.first_failure_of_rank15"
if [ -s RankedRank15.olean ]; then
  build FirstFailure
  neg FirstFailure
  want="$want KernelClosure.first_failure"
  python3 -I "$here/audit.py" "$w" $want
  echo "FINAL: KernelClosure.first_failure compiled and audited"
else
  if $LEAN -DwarningAsError=true FirstFailure.lean > FirstFailure.expected-failure.txt 2>&1; then
    echo "FirstFailure compiled without RankedRank15.olean" >&2; exit 1
  fi
  python3 -I "$here/audit.py" "$w" $want
  echo "BLOCKED: RankedRank15.olean is not in $w; first failure at 17 is proved only from the 15-mark hypothesis"
  if [ "${F3_REQUIRE_FINAL:-0}" = 1 ]; then exit 1; fi
fi

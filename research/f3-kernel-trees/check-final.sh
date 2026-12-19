#!/usr/bin/env bash
# usage: check-final.sh WORK [all|prove|neg]
# Build and audit the positive result before attempting any omitted-import controls.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/negative-control.sh"
w=$(cd "$1" && pwd)
mode=${2:-all}
case "$mode" in all|prove|neg) ;; *) exit 2 ;; esac
pin=leanprover/lean4:v4.33.1
LEAN=${F3_LEAN:-"elan run $pin lean"}
read -r -a lean_flags <<< "${F3_LEAN_FLAGS:-}"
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
if [[ "$mode" != neg ]]; then
  cp "$here/FirstFailureSkeleton.lean" "$here/FirstFailure.lean" "$w/"
else
  for m in FirstFailureSkeleton FirstFailure; do cmp "$here/$m.lean" "$w/$m.lean"; done
fi
cd "$w"
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' \
    FirstFailureSkeleton.lean FirstFailure.lean; then
  echo "forbidden token" >&2; exit 1
fi
build() { $LEAN "${lean_flags[@]}" -DwarningAsError=true -o "$1.olean" "$1.lean" > "$1.log" 2>&1 || { cat "$1.log" >&2; return 1; }; }
mutate() {
  local m=$1 imp=$2 expected=$3 tmp="Neg${1}_$4"
  grep -qxF "import $imp" "$m.lean"
  grep -vxF "import $imp" "$m.lean" > "$tmp.lean"
  expect_lean_rejection "$tmp.lean" "$tmp.expected-failure.txt" "$expected" $LEAN "${lean_flags[@]}"
  rm -f "$tmp.lean"
}
if [[ "$mode" != neg ]]; then
  build FirstFailureSkeleton
  want=(KernelClosure.ranked_covers KernelClosure.f3_exact KernelClosure.first_failure_of_rank15)
  if [ -s RankedRank15.olean ]; then
    build FirstFailure
    want+=(KernelClosure.first_failure)
  elif [[ "${F3_REQUIRE_FINAL:-0}" == 1 ]]; then
    echo "BLOCKED: RankedRank15.olean missing" >&2; exit 1
  fi
  python3 -I "$here/audit.py" "$w" "${want[@]}"
  if [ -s RankedRank15.olean ]; then
    echo "FINAL: KernelClosure.first_failure compiled and audited"
  else
    echo "BLOCKED: first failure at 17 is proved only from the 15-mark hypothesis"
  fi
fi
if [[ "$mode" != prove ]]; then
  test -s FirstFailureSkeleton.olean
  mutate FirstFailureSkeleton Closure 'KernelBridge.first_failure_of_ranked_closes|ranked_covers|Erdos650Three|KernelBridge.RankedClosesRank' 1
  if [ -s RankedRank15.olean ]; then
    test -s FirstFailure.olean
    mutate FirstFailure FirstFailureSkeleton 'first_failure_of_rank15' 1
    mutate FirstFailure RankedRank15 'KernelRankedRank15.closes_rank' 2
  else
    [[ "${F3_REQUIRE_FINAL:-0}" != 1 ]] || exit 1
    expect_lean_rejection FirstFailure.lean FirstFailure.expected-failure.txt '@missing-rank15' $LEAN "${lean_flags[@]}"
  fi
fi

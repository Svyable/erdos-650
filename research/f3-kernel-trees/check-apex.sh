#!/usr/bin/env bash
# Run after check.sh has built Coverage.olean for the same F3_NMAX.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
math=$(cd "${F3_MATHLIB:?set F3_MATHLIB to the pinned Mathlib checkout with cache}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
w=$(cd "${F3_WORK:?set F3_WORK to the completed coverage build}" && pwd)
test -f "$w/Coverage.olean"
LEAN=${F3_LEAN:-"elan run leanprover/lean4:v4.33.1 lean"}
cp "$root"/research/f3-sixteen-coverage/{PacketWindow,SixteenApex}.lean "$w/"
cp "$root"/research/f3-crt-counterexample/{PinnedDefinitions,ThreePools,ApexAdapter,GadgetCRT,FinalGadgets}.lean "$w/"
python3 -I "$here/apex.py" "$w"
cd "$w"
export LEAN_PATH="$w:$math/.lake/build/lib/lean"
for d in "$math"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$d"; done
modules=(PacketWindow PinnedDefinitions ThreePools ApexAdapter GadgetCRT FinalGadgets SixteenApex KernelApex)
for m in "${modules[@]}"; do
  if grep -En '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$m.lean"; then exit 1; fi
  $LEAN -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
done
want=(KernelApex.exact PacketSixteen.deficit_model PacketSixteen.matching_of_model_coverage
  SixteenApex.exact_of_model_coverage SixteenApex.first_failure_of_model_coverage)
if [ "${F3_NMAX:-15}" -eq 15 ]; then want+=(KernelApex.first_failure); fi
python3 -I "$here/audit.py" "$w" "${want[@]}"

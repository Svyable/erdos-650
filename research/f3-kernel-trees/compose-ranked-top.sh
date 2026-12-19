#!/usr/bin/env bash
# Compose the already replayed lower rungs and the 15-mark (16-label) rung.
# WORKDIR is one fresh, consistent replay workspace, not a set of downloaded logs.
set -euo pipefail
if [ "$#" != 1 ]; then
  echo "usage: bash compose-ranked-top.sh WORKDIR" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
w=$(cd "$1" && pwd)
math=$(cd "${F3_MATHLIB:?set F3_MATHLIB to the pinned Mathlib checkout with cache}" && pwd)
pin=0df444a360eaa60ab8c11dca51a86af692955474
if [ "$(git -C "$math" rev-parse HEAD)" != "$pin" ]; then
  echo "wrong Mathlib pin; expected $pin" >&2
  exit 2
fi
for module in Coverage RankedRank14 RankedRank15; do
  if [ ! -s "$w/$module.olean" ]; then
    echo "missing checked input: $module.olean" >&2
    exit 2
  fi
done
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$w:$math/.lake/build/lib/lean"
for lib in "$math"/.lake/packages/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then export LEAN_PATH="$LEAN_PATH:$lib"; fi
done
# Unset modes that would request ordinary rank 14 or silently select another rung.
env -u F3_RANKED -u F3_COMPOSE_RANKS \
  F3_NMAX=15 F3_COMPOSE_RANKED=1 F3_COMPOSE_RANKED_LOWER=1 \
  python3 -I "$here/closure.py" "$out"
(
  cd "$out"
  elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true \
    -o RankedTopClosure.olean Closure.lean > RankedTopClosure.log 2>&1 \
    || { cat RankedTopClosure.log >&2; exit 1; }
)
python3 -I "$here/audit.py" "$out" KernelClosure.ranked_covers \
  KernelClosure.f3_exact KernelClosure.first_failure
# Never overwrite the existing 15-label Closure.lean or its audit log.
cp "$out/Closure.lean" "$w/RankedTopClosure.lean"
cp "$out/RankedTopClosure.log" "$w/RankedTopClosure.log"

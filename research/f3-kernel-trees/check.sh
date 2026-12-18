#!/usr/bin/env bash
# Build the kernel-tree checker, its soundness proof, and the profile trees for
# the token files given as arguments (default: samples/*.json). Every profile
# module ends in `theorem closed`, and the axiom audit requires each one.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
math=$(cd "${F3_MATHLIB:?set F3_MATHLIB to the pinned Mathlib checkout with cache}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
pin=leanprover/lean4:v4.33.1
LEAN=${F3_LEAN:-"elan run $pin lean"}
w=${F3_WORK:-$(mktemp -d)}
mkdir -p "$w"
if [ -n "${F3_BASE:-}" ]; then
  # prebuilt checker modules from the fan-out's base job; -p keeps .olean newer than .lean
  cp -p "$F3_BASE"/*.lean "$F3_BASE"/*.olean "$F3_BASE"/*.log "$w/"
  touch "$w"/*.olean  # artifact downloads do not keep mtimes
else
  cp "$root"/research/f3-sixteen-coverage/{WindowBudget,PacketRanks,PacketRules,PacketClosure}.lean \
     "$here"/{TreeDefs,TreeSound}.lean "$w/"
fi
if [ -n "${F3_CLOSE:-}" ]; then
  # the bridge from profile coverage to f3 and its pinned dependencies
  cp "$root"/research/f3-sixteen-coverage/{PacketWindow,SixteenApex}.lean \
     "$root"/research/f3-crt-counterexample/{PinnedDefinitions,ThreePools,ApexAdapter,GadgetCRT,FinalGadgets}.lean \
     "$here"/KernelBridge.lean "$w/"
fi
base_only=
if [ "${1:-}" = "--base" ]; then base_only=1; set --
elif [ $# -eq 0 ]; then set -- "$here"/samples/*.json "$here"/samples/n10/*.json; fi
[ -n "$base_only" ] || CH=${CH:-1000} G=${G:-8} python3 -I "$here/split.py" "$w" "$@"
cd "$w"
export LEAN_PATH="$w:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$l"; done
if grep -rEn '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' \
    --include='*.lean' .; then
  echo "forbidden token" >&2; exit 1
fi
compile() {
  local m=$1
  [ -f "$m.olean" ] && [ "$m.olean" -nt "$m.lean" ] && return 0
  local t0=$(date +%s)
  $LEAN -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 \
    || { cat "$m.log" >&2; echo "FAILED $m" >&2; return 1; }
  echo "ok $m $(( $(date +%s) - t0 ))s"
}
export -f compile; export LEAN
for m in WindowBudget PacketRanks PacketRules PacketClosure TreeDefs TreeSound; do compile "$m"; done
jobs=${F3_JOBS:-2}
profiles=$(for f in "$@"; do b=$(basename "$f" .json); echo "P${b#p_}"; done)
if [ -n "$profiles" ]; then
  # TableData and TableRows shards first (when sharded), then Base, Subs, Q/Root pieces, and All.
  for p in $profiles; do grep -E '/TableData
    printf '%s\n' $profiles | sed "s|\$|/$stage|" | xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  done
  for p in $profiles; do grep -E '/(Q[0-9]+|Root)$' "$p/modules.txt"; done | \
    xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  printf '%s\n' $profiles | sed 's|$|/All|' | xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
fi
if [ -n "${F3_COVERAGE:-}" ]; then
  # The coverage theorem names every nontrivial profile; a missing tree is a Lean error.
  python3 -I "$here/coverage.py" "$w" $profiles
  compile Coverage
fi
closed=
if [ -n "${F3_CLOSE:-}" ]; then
  # f3 m = m for every m <= F3_NMAX + 1, from the coverage theorem
  for m in PacketWindow GadgetCRT ThreePools PinnedDefinitions ApexAdapter FinalGadgets SixteenApex KernelBridge; do
    compile "$m"
  done
  closed=$(python3 -I "$here/closure.py" "$w")
  compile Closure
fi
want="KernelTree.dfs_sound KernelTree.profile_sound KernelTree.search_le_left KernelTree.search_le_right"
for p in $profiles; do want="$want $p.closed"; done
[ -f Coverage.log ] && want="$want KernelCoverage.kernel_coverage"
want="$want $closed"
python3 -I "$here/audit.py" "$w" $want
 "$p/modules.txt" || true; done | \
    xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  for p in $profiles; do grep -E '/TableRows[0-9]+
    printf '%s\n' $profiles | sed "s|\$|/$stage|" | xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  done
  for p in $profiles; do grep -E '/(Q[0-9]+|Root)$' "$p/modules.txt"; done | \
    xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  printf '%s\n' $profiles | sed 's|$|/All|' | xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
fi
if [ -n "${F3_COVERAGE:-}" ]; then
  # The coverage theorem names every nontrivial profile; a missing tree is a Lean error.
  python3 -I "$here/coverage.py" "$w" $profiles
  compile Coverage
fi
closed=
if [ -n "${F3_CLOSE:-}" ]; then
  # f3 m = m for every m <= F3_NMAX + 1, from the coverage theorem
  for m in PacketWindow GadgetCRT ThreePools PinnedDefinitions ApexAdapter FinalGadgets SixteenApex KernelBridge; do
    compile "$m"
  done
  closed=$(python3 -I "$here/closure.py" "$w")
  compile Closure
fi
want="KernelTree.dfs_sound KernelTree.profile_sound KernelTree.search_le_left KernelTree.search_le_right"
for p in $profiles; do want="$want $p.closed"; done
[ -f Coverage.log ] && want="$want KernelCoverage.kernel_coverage"
want="$want $closed"
python3 -I "$here/audit.py" "$w" $want
 "$p/modules.txt" || true; done | \
    xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  for stage in Base Subs; do
    printf '%s\n' $profiles | sed "s|\$|/$stage|" | xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  done
  for p in $profiles; do grep -E '/(Q[0-9]+|Root)$' "$p/modules.txt"; done | \
    xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  printf '%s\n' $profiles | sed 's|$|/All|' | xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
fi
if [ -n "${F3_COVERAGE:-}" ]; then
  # The coverage theorem names every nontrivial profile; a missing tree is a Lean error.
  python3 -I "$here/coverage.py" "$w" $profiles
  compile Coverage
fi
closed=
if [ -n "${F3_CLOSE:-}" ]; then
  # f3 m = m for every m <= F3_NMAX + 1, from the coverage theorem
  for m in PacketWindow GadgetCRT ThreePools PinnedDefinitions ApexAdapter FinalGadgets SixteenApex KernelBridge; do
    compile "$m"
  done
  closed=$(python3 -I "$here/closure.py" "$w")
  compile Closure
fi
want="KernelTree.dfs_sound KernelTree.profile_sound KernelTree.search_le_left KernelTree.search_le_right"
for p in $profiles; do want="$want $p.closed"; done
[ -f Coverage.log ] && want="$want KernelCoverage.kernel_coverage"
want="$want $closed"
python3 -I "$here/audit.py" "$w" $want

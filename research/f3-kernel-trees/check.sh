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
w=$(cd "$w" && pwd)
if [ -n "${F3_BASE:-}" ]; then
  # prebuilt checker modules from the fan-out's base job; -p keeps .olean newer than .lean
  cp -p "$F3_BASE"/*.lean "$F3_BASE"/*.olean "$F3_BASE"/*.log "$w/"
  touch "$w"/*.olean  # artifact downloads do not keep mtimes
else
  cp "$root"/research/f3-sixteen-coverage/{WindowBudget,PacketRanks,PacketRules,PacketClosure}.lean \
     "$here"/{TreeDefs,TreeSound}.lean "$w/"
fi
if [ -n "${F3_MIRROR:-}" ]; then
  cp "$root"/research/f3-sixteen-coverage/PacketMirror.lean "$w/"
fi
rank_only=${F3_RANK_ONLY:-0}
family_rows=${F3_FAMILY_ROWS:-128}
[[ "$family_rows" =~ ^(0|[1-9][0-9]*)$ ]] || { echo "invalid F3_FAMILY_ROWS" >&2; exit 2; }
if [ "$rank_only" = 1 ] && { [ -z "${F3_COVERAGE:-}" ] || [ -n "${F3_CLOSE:-}" ]; }; then
  echo "rank-only builds require F3_COVERAGE and no F3_CLOSE; compose separately" >&2
  exit 2
fi
if [ "$family_rows" != 0 ]; then
  cp "$here/FamilyShards.lean" "$w/"
fi
if [ -n "${F3_CLOSE:-}" ] || [ "$rank_only" = 1 ]; then
  # the bridge from profile coverage to f3 and its pinned dependencies
  cp "$root"/research/f3-sixteen-coverage/{PacketWindow,SixteenApex}.lean \
     "$root"/research/f3-crt-counterexample/{PinnedDefinitions,ThreePools,ApexAdapter,GadgetCRT,FinalGadgets}.lean \
     "$here"/KernelBridge.lean "$w/"
  if [ "$rank_only" = 1 ]; then cp "$here/RungApex.lean" "$w/"; fi
fi
base_only=
if [ "${1:-}" = "--base" ]; then base_only=1; set --
elif [ $# -eq 0 ]; then set -- "$here"/samples/*.json "$here"/samples/n10/*.json; fi
[ -n "$base_only" ] || CH=${CH:-1000} G=${G:-8} python3 -I "$here/split.py" "$w" "$@"
if [ "$family_rows" != 0 ]; then
  for f in "$@"; do
    b=$(basename "$f" .json)
    profile="$w/P${b#p_}"
    if grep -q '/TableData$' "$profile/modules.txt"; then
      python3 -I "$here/family-split.py" "$profile" --rows "$family_rows"
    fi
  done
fi
cd "$w"
export LEAN_PATH="$w:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean "$math"/../*/.lake/build/lib/lean; do
  if [ -d "$l" ]; then export LEAN_PATH="$LEAN_PATH:$l"; fi
done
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
if [ "$family_rows" != 0 ]; then compile FamilyShards; fi
jobs=${F3_JOBS:-2}
profiles=$(for f in "$@"; do b=$(basename "$f" .json); echo "P${b#p_}"; done)
if [ -n "$profiles" ]; then
  # TableData and TableRows shards first (when sharded), then Base, Subs, Q/Root pieces, and All.
  for p in $profiles; do grep -E '/TableData$' "$p/modules.txt" || true; done | \
    xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  for p in $profiles; do grep -E '/TableRows[0-9]+$' "$p/modules.txt" || true; done | \
    xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  for pattern in '/FamilyData$' '/FamRows[0-9]+$'; do
    for p in $profiles; do grep -E "$pattern" "$p/modules.txt" || true; done | \
      xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  done
  for stage in Base Subs; do
    printf '%s\n' $profiles | sed "s|\$|/$stage|" | xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  done
  for p in $profiles; do grep -E '/(Q[0-9]+|Root)$' "$p/modules.txt"; done | \
    xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  printf '%s\n' $profiles | sed 's|$|/All|' | xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
fi
if [ -n "${F3_CLOSE:-}" ] || [ "$rank_only" = 1 ]; then
  for m in PacketWindow GadgetCRT ThreePools PinnedDefinitions ApexAdapter FinalGadgets SixteenApex KernelBridge; do
    compile "$m"
  done
  if [ "$rank_only" = 1 ]; then compile RungApex; fi
fi
coverage_audits=
if [ -n "${F3_COVERAGE:-}" ]; then
  if [ -n "${F3_MIRROR:-}" ]; then compile PacketMirror; fi
  # The coverage theorem names every nontrivial profile; a missing tree is a Lean error.
  python3 -I "$here/coverage.py" "$w" $profiles
  if [ "$rank_only" = 1 ]; then
    rank=${F3_NMAX:-15}
    compile "Rank$rank"
    coverage_audits="KernelRank$rank.kernel_coverage KernelRank$rank.closes_rank"
  else
    compile Coverage
    coverage_audits=KernelCoverage.kernel_coverage
  fi
fi
closed=
if [ -n "${F3_CLOSE:-}" ]; then
  # f3 m = m for every m <= F3_NMAX + 1, from the coverage theorem
  closed=$(python3 -I "$here/closure.py" "$w")
  compile Closure
fi
want="KernelTree.dfs_sound KernelTree.profile_sound KernelTree.search_le_left KernelTree.search_le_right"
if [ "$family_rows" != 0 ]; then
  want="$want KernelTree.famOK_of_append KernelTree.famsOK_of_slices KernelTree.familyShard_offset_control"
fi
for p in $profiles; do want="$want $p.closed"; done
want="$want $coverage_audits $closed"
python3 -I "$here/audit.py" "$w" $want

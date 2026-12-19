#!/usr/bin/env bash
# Build the kernel-tree checker, its soundness proof, and the profile trees for
# the token files given as arguments (default: samples/*.json). Every profile
# module ends in `theorem closed`, and the axiom audit requires each one.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/negative-control.sh"
root=$(git -C "$here" rev-parse --show-toplevel)
math=$(cd "${F3_MATHLIB:?set F3_MATHLIB to the pinned Mathlib checkout with cache}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
pin=leanprover/lean4:v4.33.1
LEAN=${F3_LEAN:-"elan run $pin lean"}
read -r -a lean_flags <<< "${F3_LEAN_FLAGS:-}"
[[ "${F3_DATA_ONLY:-0}" =~ ^[01]$ ]] || { echo "F3_DATA_ONLY must be 0 or 1" >&2; exit 2; }
w=${F3_WORK:-$(mktemp -d)}
mkdir -p "$w"
w=$(cd "$w" && pwd)
base_only=
if [ "${1:-}" = "--base" ]; then base_only=1; set --
elif [ $# -eq 0 ]; then set -- "$here"/samples/*.json "$here"/samples/n10/*.json; fi
# A single-profile retry may reuse outputs from an unchanged local workdir.
# The proof, input, build parameters, and staged source files are checked
# before skipping any preparation. This is not a cross-runner artifact cache.
resume=${F3_RESUME:-0}
cached=0
if [ "$resume" = 1 ]; then
  if [ -z "${F3_WORK:-}" ] || [ -z "${F3_BASE:-}" ] || [ "$#" != 1 ] ||
     [ -n "$base_only${F3_COVERAGE:-}${F3_CLOSE:-}${F3_MIRROR:-}" ] ||
     [ "${F3_RANK_ONLY:-0}" != 0 ]; then
    echo "F3_RESUME requires one direct profile, F3_WORK, and F3_BASE" >&2
    exit 2
  fi
  fingerprint=$({
    printf '%s\n' "$math" "$(git -C "$math" rev-parse HEAD)" "$LEAN" "${F3_LEAN_FLAGS:-}" "${F3_DATA_ONLY:-0}" "$($LEAN --version)" \
      "${CH:-1000}" "${G:-8}" "${TABLE_ROWS:-24}" "${F3_FAMILY_ROWS:-128}"
    sha256sum -- "$1" "$here"/{check.sh,split.py,family-split.py,audit.py,FamilyShards.lean,negative-control.sh} \
      "$F3_BASE"/*.lean "$F3_BASE"/*.olean
  } | sha256sum | cut -d' ' -f1)
  if [ -f "$w/.resume-key" ]; then
    if [ "$(cat "$w/.resume-key")" != "$fingerprint" ] ||
       ! (cd "$w" && sha256sum --quiet --check .resume-sources); then
      echo "Replay inputs or staged sources changed; use a fresh F3_WORK" >&2
      exit 2
    fi
    cached=1
    echo "Reusing unchanged single-profile preparation"
  elif [ -n "$(find "$w" -mindepth 1 -maxdepth 1 -print -quit)" ]; then
    echo "Cannot initialize resume in a nonempty F3_WORK" >&2
    exit 2
  fi
fi
if [ "$cached" = 0 ]; then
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
  if [ -n "${F3_CLOSE:-}${F3_RANKED:-}" ] || [ "$rank_only" = 1 ]; then
    # the bridge from profile coverage to f3 and its pinned dependencies
    cp "$root"/research/f3-sixteen-coverage/{PacketWindow,SixteenApex}.lean \
       "$root"/research/f3-crt-counterexample/{PinnedDefinitions,ThreePools,ApexAdapter,GadgetCRT,FinalGadgets}.lean \
       "$here"/KernelBridge.lean "$w/"
    if [ "$rank_only" = 1 ]; then cp "$here/RungApex.lean" "$w/"; fi
  fi
  if [ -n "${F3_RANKED:-}" ]; then
    # ranked dispatcher for one mark count: strict and loose reflections at the Ranked level
    cp "$root"/research/f3-sixteen-coverage/{PacketMirror,StrictReflect}.lean \
       "$here"/{RungApex,RankedRung}.lean "$w/"
  fi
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
  if [ "$resume" = 1 ]; then
    (cd "$w" && find . -type f \( -name '*.lean' -o -name modules.txt \) -print0 |
      sort -z | xargs -0 -r sha256sum > .resume-sources)
    printf '%s\n' "$fingerprint" > "$w/.resume-key"
  fi
fi
family_rows=${F3_FAMILY_ROWS:-128}
rank_only=${F3_RANK_ONLY:-0}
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
  [ -s "$m.olean" ] && [ "$m.olean" -nt "$m.lean" ] && return 0
  local t0=$(date +%s)
  local output="$m.partial.olean" side
  local -a flags
  read -r -a flags <<< "${F3_LEAN_FLAGS:-}"
  rm -f -- "$output" "$output.private" "$output.server"
  $LEAN "${flags[@]}" -DwarningAsError=true -o "$output" "$m.lean" > "$m.log" 2>&1 \
    || { rm -f -- "$output" "$output.private" "$output.server"; cat "$m.log" >&2; echo "FAILED $m" >&2; return 1; }
  test -s "$output" || { echo "Lean wrote no olean for $m" >&2; return 1; }
  for side in private server; do
    if [ -f "$output.$side" ]; then mv -f -- "$output.$side" "$m.olean.$side"
    else rm -f -- "$m.olean.$side"; fi
  done
  mv -f -- "$output" "$m.olean"
  echo "ok $m $(( $(date +%s) - t0 ))s"
}
export -f compile; export LEAN F3_LEAN_FLAGS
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
  for stage in Base SubsData Subs; do
    for p in $profiles; do grep -E "/$stage\$" "$p/modules.txt" || true; done | \
      xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  done
  for p in $profiles; do grep -E '/(Q[0-9]+|Root)$' "$p/modules.txt"; done | \
    xargs -r -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
  printf '%s\n' $profiles | sed 's|$|/All|' | xargs -P "$jobs" -I{} bash -c 'compile "$@"' _ {}
fi
if [ -n "${F3_CLOSE:-}${F3_RANKED:-}" ] || [ "$rank_only" = 1 ]; then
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
if [ -n "${F3_RANKED:-}" ]; then
  # F3_RANKED=N builds RankedRank<N> from the N-mark trees given (direct or reflected donors).
  [[ "$F3_RANKED" =~ ^([2-9]|1[0-5])$ ]] || { echo "invalid F3_RANKED" >&2; exit 2; }
  for m in PacketMirror StrictReflect RungApex RankedRung; do compile "$m"; done
  python3 -I "$here/ranked-coverage.py" "$F3_RANKED" "$w" $profiles
  compile "RankedRank$F3_RANKED"
  # Negative control: dropping one donor import must make the dispatcher fail.
  drop=$(grep -m1 -E '^import P[0-9_]+\.All$' "RankedRank$F3_RANKED.lean" || true)
  if [ -n "$drop" ]; then
    grep -vxF "$drop" "RankedRank$F3_RANKED.lean" > "NegRankedRank$F3_RANKED.lean"
    if $LEAN "${lean_flags[@]}" -DwarningAsError=true "NegRankedRank$F3_RANKED.lean" > "NegRankedRank$F3_RANKED.log" 2>&1; then
      echo "negative control compiled without '$drop'" >&2; exit 1
    fi
    echo "negative control: RankedRank$F3_RANKED fails without '$drop'"
    # keep the failing log out of the audit's *.log scan (it names sorryAx by design)
    mv -f "NegRankedRank$F3_RANKED.log" "NegRankedRank$F3_RANKED.expected-failure.txt"
    rm -f "NegRankedRank$F3_RANKED.lean"
  fi
  coverage_audits="$coverage_audits KernelRankedRank$F3_RANKED.closes_rank"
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

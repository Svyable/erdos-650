#!/usr/bin/env bash
# Run one checkpoint. GitHub exports RECOVERED for the following upload step.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
runner=$1 checkpoint=$2
[[ $runner =~ ^([0-9]|1[01])$ && $checkpoint =~ ^[0-2]$ ]]
index=$((runner + 12 * checkpoint))
name="q-batch-$index"
out="$RUNNER_TEMP/$name"
args=(tools "$RUNNER_TEMP/base" "$RUNNER_TEMP/work" "$RUNNER_TEMP/input/p_15_4_11_0.json" "$out" "$index")
echo "CHECKPOINT_NAME=$name" >> "$GITHUB_ENV"
if (( GITHUB_RUN_ATTEMPT > 1 )); then
  count=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID/artifacts?name=$name" \
    --jq '[.artifacts[] | select(.expired == false)] | length')
  case "$count" in
    0) ;;
    1)
      gh run download "$GITHUB_RUN_ID" --repo "$GITHUB_REPOSITORY" --name "$name" --dir "$out"
      bash "$here/donor-fanout.sh" verify-piece "${args[@]}"
      echo "RECOVERED=true" >> "$GITHUB_ENV"
      exit 0 ;;
    *) echo "Ambiguous checkpoint artifact: $name" >&2; exit 1 ;;
  esac
fi
bash "$here/donor-fanout.sh" piece "${args[@]}"
echo "RECOVERED=false" >> "$GITHUB_ENV"

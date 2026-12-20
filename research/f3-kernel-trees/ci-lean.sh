#!/usr/bin/env bash
# CI helper: install the pinned Lean toolchain and fetch the Mathlib oleans
# that the checker, bridge and kernel-tree modules import. Run from the repo
# root with the pinned Mathlib checked out at ./mathlib-pinned.
set -euo pipefail
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$RUNNER_TEMP/elan-init.sh"
sh "$RUNNER_TEMP/elan-init.sh" -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.33.1
mapfile -t deps < <(awk '/^(public )?import Mathlib\./ {print $NF}' research/f3-sixteen-coverage/*.lean \
  research/f3-crt-counterexample/{PinnedDefinitions,ThreePools,ApexAdapter,GadgetCRT,FinalGadgets}.lean \
  research/f3-kernel-trees/*.lean | sort -u)
cd mathlib-pinned
lake exe cache get "${deps[@]}"

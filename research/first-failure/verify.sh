#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for file in Core Edges Coverage Slots; do
  lean -j1 -s32768 -o "$file.olean" "$file.lean"
done
if [[ ${1:-} == --mathlib ]]; then
  for file in Hall Aligned Certificates Window; do
    lean -j1 -s32768 -o "$file.olean" "$file.lean"
  done
fi

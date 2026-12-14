#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for file in Hall Edges Coverage Aligned Certificates; do
  lean -j1 -s32768 -o "$file.olean" "$file.lean"
done

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
cp ../f3-twelve-extrema/Extremal.lean Extremal.lean
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0-rc2
lake update
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 065356127b1dc0016f66b7283ce0ce2c4055aa55
lake exe cache get
lake build

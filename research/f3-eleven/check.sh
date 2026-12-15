#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD | tee head-sha.txt
lean --version
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
python3 ../f3-two-cut/check_definitions.py
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant|unsafe)[[:space:]]' -- *.lean ../f3-two-cut/*.lean; then
  exit 1
fi
lake build 2>&1 | tee build.log
lake env lean -DwarningAsError=true Audit.lean | tee audit.log
python3 audit_axioms.py audit.log
lake env leanchecker -v ElevenBridge 2>&1 | tee kernel-replay.log
node checker.js | tee replay.log
node --jitless checker.js | tee -a replay.log
printf '%s\n' F3_ELEVEN_EXIT=0

#!/usr/bin/env bash
# Replay: Lean core (fatal warnings, axiom audit) + independent Python checker.
set -euo pipefail
cd "$(dirname "$0")"

LEAN="${LEAN:-}"
if [ -z "$LEAN" ]; then
  if command -v lean >/dev/null 2>&1; then
    LEAN=lean
  elif [ -x "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" ]; then
    LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
  else
    echo "lean not found; install Lean 4.33.1 or set LEAN=/path/to/lean" >&2
    exit 1
  fi
fi
"$LEAN" --version
if grep -rnE '^[[:space:]]*(sorry|admit)([[:space:]]|$)|native_decide' Profiles1516.lean; then
  echo "sorry/admit/native_decide token found" >&2
  exit 1
fi
out="$("$LEAN" -DwarningAsError=true Profiles1516.lean)"
echo "$out"
if echo "$out" | grep -q 'sorryAx'; then
  echo "sorryAx in axiom audit" >&2
  exit 1
fi
python3 check_profiles.py
python3 -O check_profiles.py
echo "ALL_CHECKS_PASS"

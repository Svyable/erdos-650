#!/usr/bin/env bash
# Shared negative-control runner. A generic error, missing import artifact,
# resource exhaustion, a timeout or a killed process is not a proof rejection.
expect_lean_rejection() {
  local source=$1 log=$2 expected=$3 rc=0
  shift 3
  timeout --kill-after=10s "${F3_NEG_TIMEOUT:-900}" "$@" -DwarningAsError=true "$source" >"$log" 2>&1 || rc=$?
  if [[ "$rc" != 1 ]] || ! python3 -I - "$source" "$log" "$expected" <<'PY'
import re
import sys
from pathlib import Path
src, log, expected = sys.argv[1:]
data = Path(log).read_text(errors="replace")
if re.search(r"heartbeat|maximum recursion depth|out of memory|stack overflow|segmentation fault", data, re.I):
    sys.exit(1)
for line in data.splitlines():
    if not re.match(r"(?:[^\s:]+/)?"+re.escape(src)+r":\d+:\d+: error:", line):
        continue
    if expected == "@missing-rank15":
        if "RankedRank15.olean" in line and ("does not exist" in line or "not found" in line):
            sys.exit(0)
    elif re.search(r"unknown (?:identifier|constant)\b", line, re.I):
        if any(re.search(r"(?<![A-Za-z0-9_.'’])"+re.escape(x)+r"(?![A-Za-z0-9_.'’])", line)
               for x in expected.split("|")):
            sys.exit(0)
sys.exit(1)
PY
  then
    echo "INVALID negative control: $source (exit $rc, expected $expected)" >&2
    cat "$log" >&2
    return 1
  fi
  echo "negative control: $source rejected at $expected"
}

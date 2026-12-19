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
header = re.compile(r"(?:(?:[^\s:]+/)?"+re.escape(src)
                    +r"):\d+:\d+: error(?:\([A-Za-z0-9_.]+\))?:\s+")
unknown = re.compile(r"unknown (?:identifier|constant)\s+([`'])([^\s`']+)\1(?:[\s.]|$)", re.I)
for line in data.splitlines():
    found = header.match(line)
    if not found:
        continue
    message = line[found.end():]
    if expected == "@missing-rank15":
        if re.search(r"(?<![\w.])RankedRank15\.olean(?![\w.])", message) and (
            "does not exist" in message or "not found" in message
        ):
            sys.exit(0)
    else:
        name = unknown.match(message)
        if name and name[2] in expected.split("|"):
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

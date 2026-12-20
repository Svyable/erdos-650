#!/usr/bin/env python3
"""Bounded search triage. This script produces no Lean claims or CI success."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--marks", type=int, choices=range(1, 16), default=15)
parser.add_argument("--seconds", type=float, default=9)
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--all-sizes", action="store_true")
parser.add_argument("--baseline", action="store_true")
args = parser.parse_args()
if args.seconds <= 0 or args.jobs <= 0:
    parser.error("--seconds and --jobs must be positive")
here = Path(__file__).resolve().parent
env = dict(os.environ, F3_NMAX=str(args.marks), F3_MIRROR="1",
           F3_FREEZE_COLOUR="0" if args.baseline else "1",
           OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
rows = subprocess.check_output(
    [sys.executable, here / "coverage.py", "--required"], env=env, text=True
).splitlines()
profiles = [tuple(row.split()) for row in rows
            if args.all_sizes or int(row.split()[0]) == args.marks]
assert len(profiles) == len(set(profiles))

def run(profile):
    name = "P" + "_".join(profile)
    start = time.monotonic()
    try:
        proc = subprocess.run(
            [sys.executable, here / "gen.py", *profile],
            capture_output=True, env=env, text=True, timeout=args.seconds, check=False
        )
    except subprocess.TimeoutExpired as exc:
        output = exc.stdout or b""
        return name, "survivor" if b"SURVIVOR" in output else "timeout", -1, time.monotonic()-start
    count = re.search(r"'nodes': (\d+)", proc.stdout)
    status = ("survivor" if "SURVIVOR" in proc.stdout else
              "error" if proc.returncode or count is None else "generated")
    if status in ("survivor", "error"):
        print(name, proc.stdout, proc.stderr, file=sys.stderr)
    return name, status, int(count[1]) if count else -1, time.monotonic()-start

# Timeouts first for long-budget reruns, then the largest completed trees.
priority = {"survivor": 0, "error": 1, "timeout": 2, "generated": 3}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    result = list(pool.map(run, profiles))
print("profile\tstatus\tnodes\tseconds")
for name, status, count, elapsed in sorted(
    result, key=lambda row: (priority[row[1]], -row[2], row[0])
):
    print(f"{name}\t{status}\t{count}\t{elapsed:.2f}")
raise SystemExit(any(status in ("survivor", "error") for _, status, _, _ in result))

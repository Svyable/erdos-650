#!/usr/bin/env python3
"""Race the 48 hardest-profile generators under a fixed per-profile budget.

This records search outcomes, not proof outcomes. Use check.sh on any emitted
certificate before counting it as verified.
"""
import argparse
import concurrent.futures as cf
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent


def vertices(profile):
    n, L, H, s = profile
    return sum(
        1 + sum(1 + (v - u - 1 if i and j + 1 < n else 0) for v in range(u + 1, H))
        for i in range(L) for u in range(L, H - s) for j in range(H, n)
    )


def probe(profile, directory, seconds):
    name = "p_" + "_".join(map(str, profile))
    token = directory / (name + ".json")
    log = directory / (name + ".log")
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
    start = time.monotonic()
    with log.open("w") as output:
        try:
            r = subprocess.run(
                [sys.executable, "-I", str(ROOT / "gen.py"), *map(str, profile), str(token)],
                stdout=output, stderr=subprocess.STDOUT, env=env, timeout=seconds, check=False,
            )
        except subprocess.TimeoutExpired:
            token.unlink(missing_ok=True)
            state = "timeout"
        else:
            if r.returncode != 0 or not token.is_file():
                state = "error"
            elif "SURVIVOR" in log.read_text():
                state = "survivor"
            else:
                state = "generated"
            if state != "generated":
                token.unlink(missing_ok=True)
    return {"profile": profile, "vertices": vertices(profile), "status": state,
            "seconds": round(time.monotonic() - start, 3)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out", type=Path, help="new output directory")
    ap.add_argument("--seconds", type=int, default=30)
    ap.add_argument("--jobs", type=int, default=7)
    ap.add_argument("--retry-from", type=Path, metavar="RESULTS",
                    help="rerun only timed-out profiles from an earlier JSONL receipt")
    a = ap.parse_args()
    if a.seconds < 1 or a.jobs < 1:
        ap.error("--seconds and --jobs must be positive")
    required = json.loads((ROOT / "shards.json").read_text())["required"]
    profiles = sorted({tuple(p) for p in required if p[0] == 15}, key=lambda p: (vertices(p), p))
    if len(profiles) != 48:
        raise ValueError("unexpected 15-mark profile count in pinned manifest")
    if a.retry_from:
        with a.retry_from.open() as rows:
            retry = {tuple(d["profile"]) for d in map(json.loads, rows)
                     if d["status"] == "timeout"}
        if not retry or not retry.issubset(set(profiles)):
            ap.error("retry receipt has no timeouts or names profiles outside the pinned rung")
        profiles = [p for p in profiles if p in retry]
    a.out.mkdir()
    with (a.out / "results.jsonl").open("w") as output, cf.ThreadPoolExecutor(a.jobs) as pool:
        jobs = [pool.submit(probe, p, a.out.resolve(), a.seconds) for p in profiles]
        for job in cf.as_completed(jobs):
            line = json.dumps(job.result(), sort_keys=True)
            print(line, file=output, flush=True)
            print(line, flush=True)


if __name__ == "__main__":
    main()

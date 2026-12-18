#!/usr/bin/env python3
"""Kernel-check generated profiles, reusing a checked loose sibling's table."""
import argparse
import concurrent.futures as cf
import gzip
import json
import os
from pathlib import Path
from queue import SimpleQueue
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
TOKEN = re.compile(r"p_(\d+)_(\d+)_(\d+)_([01])\.json")


def run_family(family, members, directory):
    work = directory.joinpath("_".join(map(str, family)))
    work.mkdir()
    env = dict(os.environ, F3_WORK=str(work))
    # An inherited setting must not associate an unrelated parent with a profile.
    for k in ("SUFFIX_PARENT", "F3_COVERAGE"):
        env.pop(k, None)
    loose = None
    for strict, source in sorted(members.items()):
        token = source
        if source.suffix == ".gz":
            token = work / source.stem
            token.write_bytes(gzip.decompress(source.read_bytes()))
        log = directory / (token.stem + ".log")
        override = {"SUFFIX_PARENT": str(loose)} if strict and loose else {}
        start = time.monotonic()
        with log.open("w") as output:
            result = subprocess.run(
                ["bash", str(HERE / "check.sh"), str(token)],
                env=env | override, stdout=output, stderr=subprocess.STDOUT, check=False,
            )
        audit = any(line.startswith("AXIOM_AUDIT_PASS ") for line in log.read_text().splitlines())
        checked = result.returncode == 0 and audit
        if not strict and checked:
            loose = token
        yield {"profile": [*family, strict], "lean_checked": checked,
               "shared_table": bool(override), "exit": result.returncode,
               "seconds": round(time.monotonic() - start, 3)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", required=True, type=Path, help="new output directory")
    ap.add_argument("--jobs", type=int, default=2, help="concurrent sibling groups")
    ap.add_argument("tokens", nargs="+", type=Path)
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    groups = {}
    required = set(map(tuple, json.loads((HERE / "shards.json").read_text())["required"]))
    for token in args.tokens:
        match = TOKEN.fullmatch(token.name.removesuffix(".gz"))
        if not match or not token.is_file():
            ap.error(f"invalid profile token path: {token}")
        profile = tuple(map(int, match.groups()))
        with (gzip.open(token, "rt") if token.suffix == ".gz" else token.open()) as payload:
            data = json.load(payload)
        if profile not in required or tuple(data[k] for k in ("n", "L", "H", "s")) != profile:
            ap.error(f"filename and required profile do not agree: {token}")
        family, strict = profile[:3], profile[3]
        members = groups.setdefault(family, {})
        if strict in members:
            ap.error(f"duplicate profile {profile}")
        members[strict] = token.resolve()

    directory = args.out.resolve()
    directory.mkdir()
    failed = False
    events = SimpleQueue()

    def replay(grp, members):
        for row in run_family(grp, members, directory):
            events.put(row)

    with (directory / "results.jsonl").open("w") as receipt, cf.ThreadPoolExecutor(args.jobs) as pool:
        for grp, members in groups.items():
            pool.submit(replay, grp, members).add_done_callback(events.put)
        remaining = len(groups)
        while remaining:
            result = events.get()
            if isinstance(result, cf.Future):
                result.result()
                remaining -= 1
                continue
            line = json.dumps(result, sort_keys=True)
            print(line, flush=True)
            print(line, file=receipt, flush=True)
            failed |= not result["lean_checked"]
    raise SystemExit(int(failed))


if __name__ == "__main__":
    main()

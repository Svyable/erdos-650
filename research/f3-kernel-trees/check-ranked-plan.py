#!/usr/bin/env python3
"""Cross-check scheduling against the actual generated Lean dispatcher."""
from contextlib import redirect_stdout, redirect_stderr
import io
import random
import runpy
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

here = Path(__file__).resolve().parent
planner = [sys.executable, '-I', '-O', str(here / 'ranked-coverage.py')]
rng = random.Random(650)
controls = 0

main = runpy.run_path(str(here / 'ranked-coverage.py'))['main']


def run(*args):
    stdout, stderr = io.StringIO(), io.StringIO()
    with patch.object(sys, 'argv', [planner[-1], *map(str, args)]):
        with redirect_stdout(stdout), redirect_stderr(stderr):
            main()
    return SimpleNamespace(stdout=stdout.getvalue(), stderr=stderr.getvalue())


with tempfile.TemporaryDirectory() as out:
    for n in range(16):
        empty = run(n, '--remaining').stdout.splitlines()
        possible = [p for group in empty for p in group.split()]
        for built in [[], possible, *[
                rng.sample(possible, rng.randrange(len(possible) + 1))
                for _ in range(12)]]:
            planned = [line.split() for line in run(n, '--remaining', *built).stdout.splitlines()]
            response = run(n, out, *built).stdout.splitlines()
            missing = set(response[1].split()[1:]) if len(response) == 2 else set()
            flattened = [p for orbit in planned for p in orbit]
            if set(flattened) != missing or len(flattened) != len(missing):
                raise SystemExit(f'rank {n}: planner differs from dispatcher: {built}')
            chosen = [orbit[-1] for orbit in planned]   # reverse orientation
            if len(run(n, out, *built, *chosen).stdout.splitlines()) != 1:
                raise SystemExit(f'rank {n}: reverse orientation failed: {built}')
            if chosen and len(run(n, out, *built, *chosen[1:]).stdout.splitlines()) != 2:
                raise SystemExit(f'rank {n}: lost donor not detected: {built}')
            controls += 1

for invalid in ('P14_4_10_0', 'P15_13_2_0', 'P15_1_15_1'):
    attempt = subprocess.run([*planner, '15', '--remaining', invalid],
                             text=True, capture_output=True)
    if attempt.returncode != 2 or 'unknown profile(s)' not in attempt.stderr:
        raise SystemExit(f'invalid receipt accepted: {invalid}')
print(f'Ranked plan: {controls} dispatcher comparisons; 3 invalid receipts rejected')

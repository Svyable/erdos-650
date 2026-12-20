"""Check that results.jsonl answers every job in jobs.txt and every answer is unsat."""
import json
from pathlib import Path
here = Path(__file__).resolve().parent
jobs = {tuple(map(int, l.split())) for l in (here / 'jobs.txt').read_text().split('\n') if l}
seen = {}
for l in (here / 'results.jsonl').read_text().splitlines():
    d = json.loads(l)
    seen[tuple(d['profile']) + tuple(d['flags'])] = d['result']
assert set(seen) == jobs, (len(seen), len(jobs))
bad = {k: v for k, v in seen.items() if v != 'unsat'}
assert not bad, bad
print(f"{len(jobs)} cases, all unsat")

"""One case of the full open-3N first-failure sweep (external z3 receipt, not a Lean proof).

Usage: python3 sweep.py q l m r aligned e f timeout_ms
Builds the PR #51 base model from research/f3-first-failure/full_menu.py with the
coupled second-cut transport, the max-label anchor and the top three sliding spans
(research/f3-first-failure/strengthen.py), then fixes the two boundary flags
(e: a mark exactly at N, f: a mark exactly at 2N). Unlike the earlier runs it adds
no half-phase anchor, so it does not use the reflection reduction.
Requires libz3.so.4 on the library path.
"""
import sys, time, json
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'f3-first-failure'))
from full_menu import run
from strengthen import problem, boundary
q, l, m, r, A = map(int, sys.argv[1:6]); e, f = int(sys.argv[6]), int(sys.argv[7])
to = int(sys.argv[8])
prof = (q, l, m, r, A)
s = problem(prof, to, use_coupled=True, use_anchor=True, span='top', flags=None)
s = boundary(s, prof, e, f)
t = time.monotonic(); ans = run(s).strip()
print(json.dumps({'profile': prof, 'flags': [e, f], 'result': ans,
                  'sec': round(time.monotonic() - t, 1)}), flush=True)

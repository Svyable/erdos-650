"""External SMT experiments on the PR51 full-menu model (research/f3-first-failure).
A z3 'unsat' is a solver answer, NOT a kernel certificate.

Modes (applied to the unchanged PR51 base formula):
  base   : PR51 base (already contains "every mark has >= 2 owners")
  nodeg  : base with the degree-two assertions deleted (no Hall minimality at all)
  dualK  : base plus owner-dual cuts for all mark sets of size 2..K
           (every K-set of marks has >= K+1 owners: matching-criticality)
Case splits (no anchor/flags unless --top/--flags given):
  pure   : every selected label owns <= 3 marks
  long   : some selected label owns >= 4 marks
  all    : no split

usage: python3 dichotomy.py Q L M R ALIGNED MODE SPLIT TIMEOUT_MS [--flags E F] [--top]
       python3 dichotomy.py --suite   (the runs recorded in README.md, ~25 min on 4 cores)
Requires libz3.so.4 on the loader path (pip z3-solver: symlink its libz3.so).
"""
import sys, re, time, itertools
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'f3-first-failure'))
import strengthen as S
from full_menu import run

def strip_deg2(s):
    return '\n'.join(l for l in s.split('\n') if not re.match(r'\(assert \(\(_ at-least 2\) o', l))

def rows(s):
    out = {}
    for a, b, t in re.findall(r'\(declare-const o(\d+)_(\d+)_(\d+) Bool\)', s):
        out.setdefault((a, b), []).append(f'o{a}_{b}_{t}')
    return out

def force_long(s):
    return S.extend(s, ['(assert ' + S.OR([S.at(4, v) for v in rows(s).values() if len(v) >= 4]) + ')'])

def force_pure(s):
    return S.extend(s, ['(assert ' + S.atm(3, v) + ')' for v in rows(s).values()])

def build(profile, mode, split, timeout, flags=None, top=False):
    q = profile[0]
    anchor = flags is not None or top
    s = S.problem(profile, timeout, use_anchor=anchor, span='top' if top else None, flags=flags)
    if mode == 'nodeg': s = strip_deg2(s)
    elif mode.startswith('dual'): s = S.dual(s, q - 1, int(mode[4:]))
    elif mode != 'base': raise SystemExit('bad mode')
    if split == 'pure': s = force_pure(s)
    elif split == 'long': s = force_long(s)
    elif split != 'all': raise SystemExit('bad split')
    return s

def one(profile, mode, split, timeout, flags=None, top=False):
    s = build(profile, mode, split, timeout, flags, top)
    t = time.monotonic(); ans = run(s).strip()
    print(f'{profile} mode={mode} split={split} flags={flags} top={top}: {ans} {time.monotonic()-t:.1f}s', flush=True)
    return ans

SUITE = [
    ((16,4,7,4,0),'base','pure',600000,None,False),
    ((16,4,7,4,0),'base','long',600000,None,False),
    ((16,4,7,4,0),'nodeg','pure',600000,None,False),
    ((16,4,7,4,0),'nodeg','long',600000,None,False),
    ((16,4,7,4,1),'base','pure',600000,None,False),
    ((16,4,7,4,1),'base','long',600000,None,False),
    ((16,4,7,4,1),'nodeg','pure',600000,None,False),
    ((16,4,7,4,1),'nodeg','long',600000,None,False),
    ((16,4,7,4,0),'nodeg','all',300000,(0,1),True),
    ((16,4,7,4,0),'base','all',300000,(0,1),True),
    ((16,4,7,4,0),'dual4','all',300000,(0,1),True),
    ((16,4,7,4,0),'base','all',600000,(0,0),True),
    ((16,4,7,4,0),'dual4','all',600000,(0,0),True),
    ((17,6,4,6,0),'base','pure',300000,None,False),
    ((17,6,4,6,0),'base','long',300000,None,False),
    ((17,6,4,6,0),'nodeg','long',300000,None,False),
]

if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--suite']:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(4) as ex:
            [f.result() for f in [ex.submit(one, *x) for x in SUITE]]
        raise SystemExit(0)
    flags = None; top = '--top' in a
    if '--flags' in a:
        i = a.index('--flags'); flags = (int(a[i+1]), int(a[i+2]))
    q, l, m, r, A = map(int, a[0:5])
    one((q, l, m, r, A), a[5], a[6], int(a[7]), flags, top)

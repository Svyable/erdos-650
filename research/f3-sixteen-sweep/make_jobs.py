"""Write jobs.txt: every profile from full_menu.profiles(q), q = 14, 15, 16, with every
boundary flag pair for regular profiles and (1,1) for aligned ones."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'f3-first-failure'))
from full_menu import profiles
jobs = []
for q in (14, 15, 16):
    for (_, l, m, r, A) in profiles(q):
        for e, f in ([(1, 1)] if A else [(0, 0), (0, 1), (1, 0), (1, 1)]):
            jobs.append(f"{q} {l} {m} {r} {A} {e} {f}")
Path(__file__).with_name('jobs.txt').write_text('\n'.join(jobs) + '\n')
print(len(jobs))

"""Exact tight-cover control from P14_4_10_0; no production search."""
import ast
from pathlib import Path

src = Path(__file__).resolve().parent / 'gen.py'
m = ast.parse(src.read_text())
scope = {'L': 4, 'H': 10, 'n': 14}
names = {'blocks_of_key', 'ordered', 'compat'}
exec(compile(ast.Module(body=[x for x in m.body if isinstance(x, ast.FunctionDef)
    and x.name in names], type_ignores=[]), str(src), 'exec'), scope)

prefix = (1,5,6,5,6,10)
live = [b for i in range(4) for u in range(4,10)
        for b in scope['blocks_of_key'](i,u) if scope['compat'](b,prefix)]
left = {(0,4),(0,5)}
right = {(9,11),(9,12),(9,13),(7,11),(8,11),(7,12),(8,12),
         (8,13),(7,13),(6,11),(6,12),(6,13)}

def require(ok, label):
    if not ok: raise ValueError(label)

def matching(edges):
    adj = {}
    for b in edges: adj.setdefault(b[:2], set()).add(b[4:])
    assigned = {}
    def augment(k, seen):
        for r in sorted(adj[k] - seen):
            seen.add(r)
            if r not in assigned or augment(assigned[r],seen):
                assigned[r] = k
                return True
        return False
    return sum(augment(k,set()) for k in sorted(adj))

need = 14
require(len(live) == 95, 'live count')
require(len(left)+len(right)==need, 'cover size')
require(all(b[:2] in left or b[4:] in right for b in live), 'cover missed an edge')
require(matching(live)==need, 'parent is not Hall-tight')
dead = [b for b in live if b[:2] in left and b[4:] in right]
require(len(dead)==21, 'double-hit count')
for b in dead:
    child = [c for c in live if c[:2]!=b[:2] and c[4:]!=b[4:]]
    require(all(c[:2] in left-{b[:2]} or c[4:] in right-{b[4:]} for c in child),
            ('child cover missed an edge',b))
    require(matching(child)<=need-2, ('cannot reject forced edge',b))
good = [b for b in live if b not in dead and matching(
    [c for c in live if c[:2]!=b[:2] and c[4:]!=b[4:]]) == need-1]
require(bool(good), 'missing positive control')
print('95 live; need 14; matching 14; 21 double-hit edges rejected.')
print('Old include-child cap for each rejected edge: at most 12 against 13 required.')
print('A single-hit edge in a full key matching:', good[0])

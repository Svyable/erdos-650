"""Emit Lean replay modules for one slice tree (not a profile proof).

The slice starts at a stored state (P, C).  Pieces are cut exactly as split.py
cuts them, and the slice's own top state is appended as the last piece, so every
token is checked by the unchanged `pieceOK` (pieces may cite only earlier ones).
Root.lean and All.lean are written by split.main but are not compiled: a slice
is a benchmark, not a closed profile.
"""
import json, os, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / 'f3-kernel-trees'))
import split as S

def slice_split(d, V):
    toks = d['toks']; pos = [0]
    subs = []; pieces = []
    def rd():
        t = toks[pos[0]]; pos[0] += 1; return t
    def rec(P, C, top=False):
        st = (tuple(P), C)
        t = rd()
        if t == 0:
            v = rd(); assert (C >> v) & 1
            b, adj = V[v]
            a, na = rec([b] + P, C & adj)
            c, nc = rec(P, C & ~(1 << v))
            out = [0, v] + a + c; nodes = 1 + na + nc
        elif t in (1, 2):
            q = rd(); out = [t, q] + [rd() for _ in range(q)]; nodes = 1
        elif t == 3:
            m = rd(); out = [3, m] + [rd() for _ in range(2 * m)]; nodes = 1
        elif t == 4:
            out = [4] + [rd() for _ in range(3)]; m = rd(); out += [m] + [rd() for _ in range(2 * m)]; nodes = 1
        elif t == 6:
            out = [6]; nodes = 1
        elif t == 7:
            q = rd(); out = [7, q] + [rd() for _ in range(q)]; nodes = 1
        else:
            raise ValueError(t)
        if top or nodes > S.CH:
            subs.append(st); pieces.append(out)
            return [5, len(subs) - 1], 1
        return out, nodes
    sl = d['slice']
    # Lean prefixes are newest-first block lists, as in split.rec.
    P0 = [V[v][0] for v in reversed(sl['P'])]
    rec(P0, sl['C'], top=True)
    assert pos[0] == len(toks)
    return subs, pieces, [6]

if __name__ == '__main__':
    S.split = slice_split
    S.main(sys.argv[2], sys.argv[1])

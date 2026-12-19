"""Measure how much of a saved kernel tree a rank template (and its mirror) cuts.

Walks the token stream, rebuilding the packet prefix P at every node.  The first
node on a path whose P contains an order-embedded copy of a template, or of its
reflection, becomes one template leaf; every leaf below it is counted as removed.
This is a diagnostic: the Lean bridge, not this script, is what makes a cut sound.
"""
import gzip, json, sys, pathlib, collections
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / 'f3-kernel-trees'))
from split import vertices
sys.setrecursionlimit(1 << 20)

def reflect(T, m):
    return [tuple(m - 1 - b[k] for k in (5, 4, 3, 2, 1, 0)) for b in T]

def embeds(T, Pb, anchor):
    """Strictly increasing f with every block of T sent into Pb, one onto anchor."""
    m = 1 + max(max(b) for b in T)
    def ok(f):
        ks = sorted(f)
        return all(f[a] < f[b] for a, b in zip(ks, ks[1:]))
    def extend(f, blk, real):
        g = dict(f)
        for a, r in zip(blk, real):
            if g.setdefault(a, r) != r:
                return None
        inv = {}
        for a, r in g.items():
            if inv.setdefault(r, a) != a:
                return None
        return g if ok(g) else None
    def go(f, k, rest):
        if not rest:
            return True
        blk = rest[0]
        for real in Pb:
            g = extend(f, blk, real)
            if g is not None and go(g, k, rest[1:]):
                return True
        return False
    for k, blk in enumerate(T):
        f = extend({}, blk, anchor)
        if f is not None and go(f, k, T[:k] + T[k + 1:]):
            return True
    return False

def run(path, templates):
    d = json.load(gzip.open(path, 'rt') if str(path).endswith('.gz') else open(path))
    V = [b for b, _ in vertices(d)]
    toks = d['toks']; pos = [0]
    forms = [(name, var) for name, T in templates for var in {tuple(T), tuple(reflect(T, 1 + max(max(b) for b in T)))}]
    stats = collections.Counter()
    def nxt():
        t = toks[pos[0]]; pos[0] += 1; return t
    def walk(P, cut):
        """Returns leaves under this node."""
        tag = nxt()
        if tag == 0:
            v = nxt()
            Q = P + [V[v]]
            hit = None
            if cut is None:
                for name, T in forms:
                    if embeds(list(T), Q, V[v]):
                        hit = name; break
            a = walk(Q, cut or hit)
            if hit:
                stats['cut_nodes'] += 1; stats['leaves_removed'] += a; stats['hits_' + hit] += 1
            b = walk(P, cut)
            return a + b
        if tag in (1, 2):
            for _ in range(nxt()): nxt()
        elif tag == 3:
            for _ in range(2 * nxt()): nxt()
        elif tag == 4:
            for _ in range(3): nxt()
            for _ in range(2 * nxt()): nxt()
            stats['gap_leaves'] += 1
            if cut: stats['gap_leaves_under_cut'] += 1
        elif tag == 7:
            for _ in range(nxt()):
                for _ in range(nxt()): nxt()
        elif tag != 6:
            raise ValueError(tag)
        stats['leaves'] += 1
        stats['kind_%d' % tag] += 1
        return 1
    walk([], None)
    assert pos[0] == len(toks)
    return stats

if __name__ == '__main__':
    templates = json.load(open(sys.argv[1]))
    for p in sys.argv[2:]:
        s = run(p, [(t['name'], [tuple(b) for b in t['blocks']]) for t in templates])
        print(pathlib.Path(p).name, dict(sorted(s.items())), flush=True)

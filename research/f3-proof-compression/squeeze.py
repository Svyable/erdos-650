"""Squeeze equal-step leaves to templates.

A gap leaf proves den*(step_p - step_q) = 0 from block equality rows (E1-E3,
plus FA1/FA2 when strict).  We keep every block whose rows carry a nonzero
coefficient, plus the two step blocks p and q, and squeeze their marks to
0..m-1 by relative order.  Frame rows other than FA are never used by gap
leaves, so a loose template is independent of (n, L, H).
"""
import json, sys, collections

def squeeze(blocks):
    marks = sorted({k for b in blocks for k in b})
    r = {k: i for i, k in enumerate(marks)}
    return [tuple(r[k] for k in b) for b in blocks], marks

def reflect(blocks, m):
    return [tuple(m-1-b[k] for k in (5, 4, 3, 2, 1, 0)) for b in blocks]

def canon(tb, p, q, m):
    """Sort blocks; return (blocks, p, q) with p,q re-indexed; min with mirror."""
    def norm(tb, p, q):
        order = sorted(range(len(tb)), key=lambda k: tb[k])
        pos = {k: i for i, k in enumerate(order)}
        a, b = sorted((pos[p], pos[q]))
        return (tuple(tb[k] for k in order), a, b)
    x = norm(tb, p, q)
    y = norm(reflect(tb, m), p, q)
    return min(x, y), x <= y

def gap_template(rec):
    P = [tuple(b) for b in rec['P']]
    used = {rec['p'], rec['q']}
    frame = []
    for kind, d, c, eq, l in rec['rows']:
        if isinstance(kind, list) and kind[0] in ('E1', 'E2', 'E3'):
            used.add(kind[1])
        else:
            frame.append(kind if isinstance(kind, str) else tuple(kind))
    used = sorted(used)
    tb, marks = squeeze([P[k] for k in used])
    p, q = used.index(rec['p']), used.index(rec['q'])
    key, direct = canon(tb, p, q, len(marks))
    return key, tuple(sorted(frame)), len(P), len(used), len(marks), len({k for b in P for k in b})

if __name__ == '__main__':
    stats = {}
    for f in sys.argv[1:]:
        c = collections.Counter(); sup = collections.defaultdict(list)
        for line in open(f):
            rec = json.loads(line)
            if rec['kind'] != 'gap':
                continue
            key, frame, nb, ub, um, pm = gap_template(rec)
            c[(key, frame)] += 1
            sup[(key, frame)].append((nb, pm, ub, um))
        stats[f] = (c, sup)
        print(f, 'gap leaves', sum(c.values()), 'templates', len(c))
    names = list(stats)
    common = set(stats[names[0]][0]).intersection(*[set(stats[x][0]) for x in names[1:]])
    print('shared templates', len(common))
    ranked = sorted(common, key=lambda k: (-min(stats[x][0][k] for x in names), len(k[0][0])))
    for k in ranked[:12]:
        (tb, p, q), frame = k
        print(len(tb), 'blocks', max(max(b) for b in tb)+1, 'marks', 'p,q', p, q, 'frame', frame, tb,
              {x.split('_', 1)[1]: stats[x][0][k] for x in names})

#!/usr/bin/env python3
"""Integer controls for the #650 wall seam; not a coverage certificate."""
import json


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def crossing(k, wall, a):
    l = wall - (k + wall) % a
    return l, l + a


def sweep(nmax=150):
    c = dict(inputs=0, naive_rows_wrong=0, repaired_edges=0, changed_shapes=0,
             small_steps_changed_shapes=0, first_wall=0, second_wall=0)
    for n in range(1, nmax + 1):
        for a in range(1, n + 1):
            for k in range(a):
                old = [crossing(k, w, a) for w in (n, 2 * n)]
                if old[0][0] <= 0 or old[1][1] >= 3 * n:
                    continue
                c["inputs"] += 1
                new = [crossing(-k-3*n, w, a) for w in (n, 2 * n)]
                bare = [(3*n-u, 3*n-l) for l, u in reversed(old)]
                c["naive_rows_wrong"] += bare != new
                c["first_wall"] += old[0][0] == n
                c["second_wall"] += old[1][0] == 2*n
                for w, (l, u), b, e in zip((n, 2*n), reversed(old), bare, new):
                    d = a if b[1] == w else 0
                    require(e == (b[0]+d, b[1]+d), n, a, k, w)
                    if d:
                        require(0 < l-a < 3*n and (k+l-a) % a == 0, n, a, k, w)
                    c["repaired_edges"] += bool(d)
                oldgap = (old[1][0] - old[0][1]) // a
                newgap = (new[1][0] - new[0][1]) // a
                require(newgap == oldgap + (old[0][0] == n) - (old[1][0] == 2*n),
                        n, a, k)
                c["changed_shapes"] += oldgap != newgap
                c["small_steps_changed_shapes"] += oldgap != newgap and a < n
    return c


def profiles(nmax=6):
    c = dict(mark_sets=0, naive_wrong=0, corrected_wrong=0)
    for n in range(1, nmax+1):
        for mask in range(1 << (3*n-1)):
            marks = [j for j in range(1, 3*n) if (mask >> (j-1)) & 1]
            m = len(marks)
            l, h = (sum(x <= w for x in marks) for w in (n, 2*n))
            fresh = tuple(sum(3*n-x <= w for x in marks) for w in (n, 2*n))
            c["mark_sets"] += 1
            c["naive_wrong"] += fresh != (m-h, m-l)
            c["corrected_wrong"] += fresh != (m-h+(2*n in marks), m-l+(n in marks))
    require(not c["corrected_wrong"], c)
    return c


if __name__ == "__main__":
    # N=3, a=2, k=1. Reversing the old triples does not preserve the shape.
    require([crossing(1,w,2) for w in (3,6)] == [(3,5),(5,7)])
    require([crossing(-10,w,2) for w in (3,6)] == [(2,4),(6,8)])
    print(json.dumps(dict(rows=sweep(), profiles=profiles()), sort_keys=True))

"""Exact replay for the fourteen-label >=3-middle packet certificates.

Stdlib only.  The C enumerator (gen3.c) lists every packet-row leaf for
the remaining regular profiles (3,7,3), (3,6,4), (4,6,3), (4,5,4) and
the aligned (3,5,3) case (full half-open profile (4,6,3), thirteen
non-exceptional labels), subject to antichain rows, exact cut counts,
pairwise row compatibility, and the exact menu-matching condition: a
right-only triple matches a distinct earlier left-only triple either as
a two-middle menu (lf.t=rt.i, lf.j=rt.t) or as a three-middle menu
(lf.j=rt.i, extra outer terms, rectangle indeg/outdeg budgets, and the
translated missing-cell test).  Menus with >=4 middle terms are excluded
by the rectangle missing-cell budget (see README), so these are the only
possibilities.

For each leaf this script recomputes the (unique) translated-valid
matching and verifies the stored exact integer Farkas pattern, or, for
the two structured (4,5,4) survivors, the exact forced equal-gap
certificate.  No floating point is used in verification.
"""
import json
import os
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
# (l, m, r, cut total T, aligned, certificate key)
PROFILES = [
    (3, 7, 3, 14, False, "3,7,3"),
    (3, 6, 4, 14, False, "3,6,4"),
    (4, 6, 3, 14, False, "4,6,3"),
    (4, 5, 4, 14, False, "4,5,4"),
    (4, 6, 3, 13, True, "aligned3,5,3"),
]
EQ_KINDS = {0, 1, 16, 17}
STRICT_KINDS = {2, 3, 4, 5, 6, 9, 14, 15}


def require(cond, msg="certificate replay failed"):
    if not cond:
        raise ValueError(msg)


def gen_leaves(l, m, r, total, aligned):
    exe = os.environ.get("GEN3", str(HERE / "gen3"))
    out = subprocess.run(
        [exe, str(l), str(m), str(r), str(total), "100000000", "1",
         "1" if aligned else "0"],
        capture_output=True, text=True, timeout=900, check=True,
    )
    leaves = []
    for line in out.stdout.strip().splitlines():
        if not line:
            continue
        triples = []
        for part in line.split("|"):
            for tok in part.split(";"):
                if tok:
                    i, t, j = map(int, tok.split(","))
                    triples.append((i, t, j))
        leaves.append(triples)
    return leaves


def matchings(l, m, r, tr):
    """All menu matchings passing exact adjacency, rectangle budgets and
    the translated missing-cell test.  Returns (left, right, list)."""
    left = [x for x in tr if x[0] < l and x[2] < l + m]
    right = [x for x in tr if x[0] >= l and x[2] >= l + m]
    indeg, outdeg = {}, {}
    for i, t, j in tr:
        if i < l:
            indeg[t] = indeg.get(t, 0) + 1
        if j >= l + m:
            outdeg[t] = outdeg.get(t, 0) + 1
    edges_e = {(i, t) for i, t, j in tr if i < l}
    edges_f = {(t, j) for i, t, j in tr if j >= l + m}
    adj = []
    for lf in left:
        lst = []
        for ri, rt in enumerate(right):
            s2 = lf[1] == rt[0] and lf[2] == rt[1]
            s3 = lf[2] == rt[0] and lf[0] >= 1 and rt[2] <= 11
            if s2:
                lst.append(ri)
            elif s3:
                t0, t1, t2 = lf[1], lf[2], rt[1]
                if (indeg.get(t0, 0) + indeg.get(t1, 0)
                        + indeg.get(t2, 0) > 3 * l - 4):
                    continue
                if (outdeg.get(t0, 0) + outdeg.get(t1, 0)
                        + outdeg.get(t2, 0) > 3 * r - 3):
                    continue
                ok_left = any(
                    all(not (a in edges_e and b in edges_e) for a, b in
                        [((ip, t0), (lf[0], t1)), ((ip, t1), (lf[0], t2))])
                    for ip in range(lf[0])
                )
                ok_right = any(
                    all(not (a in edges_f and b in edges_f) for a, b in
                        [((t0, rt[2]), (t1, jp)), ((t1, rt[2]), (t2, jp))])
                    for jp in range(rt[2] + 1, 13)
                )
                if ok_left and ok_right:
                    lst.append(ri)
        adj.append(lst)
    res = []

    def rec(k, used, cur):
        if k == len(left):
            if len(used) == len(right):
                res.append(tuple(cur))
            return
        for ri in adj[k]:
            if ri not in used:
                used.add(ri)
                cur.append(ri)
                rec(k + 1, used, cur)
                cur.pop()
                used.remove(ri)

    if len(left) == len(right):
        rec(0, set(), [])
    return left, right, res


def constraint_keys(l, m, r, tr, left, right, matching, aligned):
    """Set of (kind,a,b,c,d) terms available for this leaf/matching.
    Kinds: 0 AP, 1 matched gap equality, 2 increment, 3 x0, 4 3N-x12,
    5 x_a-N, 6 x_a-2N, 7 N-x_a, 8 2N-x_a, 9 N, 10/11 gap<=N,
    12 extra-left, 13 extra-right, 14/15 strict gap<N (aligned),
    16 anchor x3=N, 17 anchor x9=2N.  Variables x0..x12,N."""
    keys = {(2, i, 0, 0, 0) for i in range(12)}
    keys |= {(3, 0, 0, 0, 0), (4, 0, 0, 0, 0), (5, l, 0, 0, 0),
             (6, l + m, 0, 0, 0), (7, l - 1, 0, 0, 0),
             (8, l + m - 1, 0, 0, 0), (9, 0, 0, 0, 0)}
    for i, t, j in tr:
        if i < l:
            keys.add((14 if aligned else 10, i, t, 0, 0))
        if j >= l + m:
            keys.add((15 if aligned else 11, t, j, 0, 0))
    for lf, ri in zip(left, matching):
        rt = right[ri]
        if not (lf[1] == rt[0] and lf[2] == rt[1]):
            keys.add((12, lf[0], lf[1], 0, 0))
            keys.add((13, rt[1], rt[2], 0, 0))
    for i, t, j in tr:
        keys.add((0, i, t, j, 0))
    for lf, ri in zip(left, matching):
        rt = right[ri]
        keys.add((1, lf[0], lf[1], rt[1], rt[2]))
    if aligned:
        keys.add((16, 3, 0, 0, 0))
        keys.add((17, 9, 0, 0, 0))
    return keys


def form_coeff(kind, a, b, c, d, k):
    """Coefficient of variable k (0..12 marks, 13 = N) in the form."""
    if kind == 0:    # x_a + x_c - 2 x_b
        return (k == a) + (k == c) - 2 * (k == b)
    if kind == 1:    # (x_b - x_a) - (x_d - x_c)
        return (k == b) - (k == a) - (k == d) + (k == c)
    if kind == 2:    # x_{a+1} - x_a
        return (k == a + 1) - (k == a)
    if kind == 3:    # x_0
        return 1 if k == 0 else 0
    if kind == 4:    # 3N - x_12
        return 3 * (k == 13) - (k == 12)
    if kind == 5:    # x_a - N
        return (k == a) - (k == 13)
    if kind == 6:    # x_a - 2N
        return (k == a) - 2 * (k == 13)
    if kind == 7:    # N - x_a
        return (k == 13) - (k == a)
    if kind == 8:    # 2N - x_a
        return 2 * (k == 13) - (k == a)
    if kind == 9:    # N
        return 1 if k == 13 else 0
    if kind in (10, 11, 14, 15):  # N - (x_b - x_a)
        return (k == 13) - (k == b) + (k == a)
    if kind == 12:   # 2 x_a - x_b - x_0
        return 2 * (k == a) - (k == b) - (k == 0)
    if kind == 13:   # x_12 - 2 x_b + x_a
        return (k == 12) - 2 * (k == b) + (k == a)
    if kind == 16:   # x_a - N (anchor equality)
        return (k == a) - (k == 13)
    if kind == 17:   # x_a - 2N (anchor equality)
        return (k == a) - 2 * (k == 13)
    raise ValueError(f"unknown kind {kind}")


def verify_pattern(pattern):
    """Exact Farkas pattern: integer coefficients, nonnegative on
    inequalities, zero total form, positive strict weight."""
    vec = [0] * 14
    strict_weight = 0
    for coeff, kind, a, b, c, d in pattern:
        require(isinstance(coeff, int), "non-integer coefficient")
        if kind not in EQ_KINDS:
            require(coeff >= 0, "negative inequality weight")
        if kind in STRICT_KINDS:
            strict_weight += coeff
        for k in range(14):
            vec[k] += coeff * form_coeff(kind, a, b, c, d, k)
    require(all(v == 0 for v in vec), "Farkas combination nonzero")
    require(strict_weight > 0, "no strict inequality used")


def verify_gap_eq(cert, l, tr, keys):
    (i, t), (i2, t2) = cert["gap_pair"]
    require((i, t) != (i2, t2), "gap pair not distinct")
    require(any(x[0] == i and x[1] == t for x in tr if x[0] < l),
            "first gap is not a left gap")
    require(any(x[0] == i2 and x[1] == t2 for x in tr if x[0] < l),
            "second gap is not a left gap")
    vec = [0] * 14
    for coeff, kind, a, b, c, d in cert["terms"]:
        require(kind in EQ_KINDS, "gap certificate uses inequality")
        require((kind, a, b, c, d) in keys, "gap term not in leaf")
        for k in range(14):
            vec[k] += coeff * form_coeff(kind, a, b, c, d, k)
    target = [0] * 14
    target[t] += 1
    target[i] -= 1
    target[t2] -= 1
    target[i2] += 1
    # stored terms are (den/scale) times an exact combination for target
    require(all(vec[k] * cert["scale"] == cert["den"] * target[k]
                for k in range(14)), "gap combination wrong")


def main():
    data = json.loads((HERE / "certificates.json").read_text())
    patterns = data["patterns"]
    for pattern in patterns:
        verify_pattern(pattern)
    print(f"{len(patterns)} Farkas patterns exact-verified")
    total_leaves = 0
    for l, m, r, total, aligned, key in PROFILES:
        leaves = gen_leaves(l, m, r, total, aligned)
        entry = data["profiles"][key]
        require(entry["leaves"] == len(leaves), f"{key} leaf count mismatch")
        require(len(entry["certs"]) == len(leaves),
                f"{key} certificate count mismatch")
        gap_count = 0
        for idx, tr in enumerate(leaves):
            left, right, ms = matchings(l, m, r, tr)
            require(len(ms) == 1,
                    f"{key} leaf {idx}: {len(ms)} translated matchings")
            keys = constraint_keys(l, m, r, tr, left, right, ms[0], aligned)
            cert_idx = entry["certs"][idx]
            if cert_idx >= 0:
                for coeff, kind, a, b, c, d in patterns[cert_idx]:
                    require((kind, a, b, c, d) in keys,
                            f"{key} leaf {idx}: pattern term not in leaf")
            else:
                gap_count += 1
                verify_gap_eq(data["gap_eq"][f"{key}:{idx}"], l, tr, keys)
        total_leaves += len(leaves)
        print(f"profile {key}: {len(leaves)} leaves, "
              f"{len(leaves) - gap_count} Farkas, {gap_count} forced-gap, "
              f"all exact-certified")
    # Controls.
    # Enumerator regression against PR #63: (3,5,5) has one missing
    # first-cut cell, so no >=3-middle menu; exact adjacency must
    # reproduce its 275 leaves.  (4,4,5) had 14227 leaves under the
    # loose matching; exact s<=3 adjacency plus budgets leaves 565.
    require(len(gen_leaves(3, 5, 5, 14, False)) == 275,
            "boundary regression (3,5,5)")
    require(len(gen_leaves(4, 4, 5, 14, False)) == 565,
            "regression (4,4,5)")
    # Rectangle budget boundary: >=4-middle menus force >=9 missing
    # first-cut cells or >=8 missing second-cut cells; every remaining
    # profile is below at least one bound.
    for l, m, r, total, aligned, key in PROFILES:
        require(l * m - total < 9 or m * r - total < 8,
                f"{key} does not exclude >=4-middle menus")
    # Tamper falsifier: perturbing one Farkas coefficient must fail.
    bad = [list(t) for t in patterns[0]]
    bad[0][0] += 1
    try:
        verify_pattern(bad)
    except ValueError:
        pass
    else:
        require(False, "tampered pattern was accepted")
    # Adjacency falsifier: lf.j != rt.i and not two-middle must not match.
    _, _, ms = matchings(4, 5, 4, [(3, 4, 6), (5, 7, 10)])
    require(ms == [], "loose adjacency was accepted")
    # Positive control: forced equal gap pair (0,4),(1,6) of the two
    # structured (4,5,4) survivors is equal at the displayed point, so
    # gap distinctness is load-bearing there.
    x = [9, 11, 13, 15, 22, 23, 24, 25, 31, 33, 35, 37, 39]
    require(x[4] - x[0] == x[6] - x[1] == 13, "positive gap control")
    print("controls: enumerator regression, budget boundary, tamper "
          "falsifier, adjacency falsifier, positive gap PASS")
    print(f"MIDDLE3_REPLAY_EXIT=0 leaves={total_leaves}")


if __name__ == "__main__":
    main()

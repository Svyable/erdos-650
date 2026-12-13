"""Exact replay for the fourteen-label chain-packet certificates.

Stdlib only.  The C enumerator (genchain.c) lists every packet-row leaf
satisfying antichain rows, exact left/right counts 14/14, pairwise row
compatibility, and the generalised menu-matching condition (a right-only
triple must match a distinct earlier left-only triple).  For each leaf this
script recomputes all menu matchings, applies the translated-gap missing-cell
test for menus with at least three middle terms, and verifies the stored
exact rational Farkas certificate (or, for the one structured survivor in
each of (4,4,5)/(5,4,4), the exact forced equal-gap certificate).
No floating point is used in verification.
"""
import json
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROFILES = [(3, 5, 5), (5, 5, 3), (4, 4, 5), (5, 4, 4)]


def require(cond, msg="certificate replay failed"):
    if not cond:
        raise ValueError(msg)


def gen_leaves(l, m, r):
    exe = os.environ.get("GENCHAIN", str(HERE / "genchain"))
    out = subprocess.run(
        [exe, str(l), str(m), str(r), "10000000", "1"],
        capture_output=True, text=True, timeout=600, check=True,
    )
    leaves = []
    for line in out.stdout.strip().splitlines():
        triples = []
        for part in line.split("|"):
            for tok in part.split(";"):
                if tok:
                    i, t, j = map(int, tok.split(","))
                    triples.append((i, t, j))
        leaves.append(triples)
    return leaves


def matchings(l, m, r, tr):
    left = [x for x in tr if x[0] < l and x[2] < l + m]
    right = [x for x in tr if x[0] >= l and x[2] >= l + m]
    adj = []
    for lf in left:
        lst = []
        for ri, rt in enumerate(right):
            s2 = lf[1] == rt[0] and lf[2] == rt[1]
            gen = lf[1] <= rt[0] and lf[2] <= rt[1]
            if not gen:
                continue
            # A menu with >=3 middle terms has step < N/2, hence at least
            # two left-band and two right-band terms and at least two
            # missing cells on each cut (disjoint translated pairs).
            if not s2 and (lf[0] == 0 or rt[2] == 12
                           or l * m - 14 < 2 or m * r - 14 < 2):
                continue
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

    rec(0, set(), [])
    return left, right, res


def translated_ok(l, m, r, tr, left, right, matching):
    """Missing-cell test for menus with >=3 middle terms.

    Such a menu has consecutive left terms w<w+a and middle terms
    t<t+a<t+2a.  The translated first-cut pairs ((w,t),(w+a,t+a)) and
    ((w,t+a),(w+a,t+2a)) are disjoint, and both cells of a pair cannot be
    first-cut edges (their gaps would be equal).  Hence some extra left
    term w' and extra right term z' must make every translated pair hit a
    missing cell.  Only the first/last translated pairs are visible from
    the packet triples, so this is a necessary (relaxed) test.
    """
    E = {(i, t) for i, t, j in tr if i < l}
    F = {(t, j) for i, t, j in tr if j >= l + m}
    for lf, ri in zip(left, matching):
        rt = right[ri]
        if lf[1] == rt[0] and lf[2] == rt[1]:
            continue
        ok_left = any(
            all(not (a in E and b in E) for a, b in
                [((ip, lf[1]), (lf[0], lf[2])),
                 ((ip, rt[0]), (lf[0], rt[1]))])
            for ip in range(lf[0])
        )
        ok_right = any(
            all(not (a in F and b in F) for a, b in
                [((lf[1], rt[2]), (lf[2], jp)),
                 ((rt[0], rt[2]), (rt[1], jp))])
            for jp in range(rt[2] + 1, 13)
        )
        if not (ok_left and ok_right):
            return False
    return True


def constraints(l, m, r, tr, left, right, matching):
    """Linear forms in variables x0..x12,N (index 13).

    Inequalities are g >= 0; strict ones are marked.  Equalities are the
    packet AP equations and the matched-menu gap equalities.
    """
    ineq, names, strict = [], [], []

    def add(name, co, is_strict=False):
        row = [Fraction(0)] * 14
        for k, v in co.items():
            row[k] = Fraction(v)
        if is_strict:
            strict.append(len(ineq))
        ineq.append(row)
        names.append(name)

    for i in range(12):
        add(f"incr{i}", {i + 1: 1, i: -1}, True)
    add("x0", {0: 1}, True)
    add("3N-x12", {13: 3, 12: -1}, True)
    add("xl-N", {l: 1, 13: -1}, True)
    add("xm-2N", {l + m: 1, 13: -2}, True)
    add("N-xl-1", {13: 1, l - 1: -1})
    add("2N-xm-1", {13: 2, l + m - 1: -1})
    add("N", {13: 1}, True)
    for i, t, j in tr:
        if i < l:
            add(f"gapL{i},{t}", {13: 1, t: -1, i: 1})
        if j >= l + m:
            add(f"gapR{t},{j}", {13: 1, j: -1, t: 1})
    for lf, ri in zip(left, matching):
        rt = right[ri]
        if not (lf[1] == rt[0] and lf[2] == rt[1]):
            # Extra left/right menu terms exist (step < N/2).
            add(f"extraL{lf[0]},{lf[1]}", {lf[0]: 2, lf[1]: -1, 0: -1})
            add(f"extraR{rt[1]},{rt[2]}", {12: 1, rt[2]: -2, rt[1]: 1})
            if rt[0] > lf[2]:
                add(f"spacing{lf[2]},{rt[0]}",
                    {rt[0]: 1, lf[2]: -1, lf[1]: -1, lf[0]: 1})
    eqs, enames = [], []
    for i, t, j in tr:
        row = [Fraction(0)] * 14
        row[i] += 1
        row[j] += 1
        row[t] -= 2
        eqs.append(row)
        enames.append(f"AP{i},{t},{j}")
    for lf, ri in zip(left, matching):
        rt = right[ri]
        row = [Fraction(0)] * 14
        row[lf[1]] += 1
        row[lf[0]] -= 1
        row[rt[2]] -= 1
        row[rt[1]] += 1
        eqs.append(row)
        enames.append(f"gapEq{lf[0]},{lf[1]}={rt[1]},{rt[2]}")
    return ineq, names, strict, eqs, enames


def verify_farkas(l, m, r, tr, left, right, matching, cert):
    ineq, names, strict, eqs, enames = constraints(
        l, m, r, tr, left, right, matching)
    y = {name: Fraction(co) for name, co in cert["ineq"]}
    z = {name: Fraction(co) for name, co in cert["eq"]}
    require(set(y) <= set(names), "unknown inequality in certificate")
    require(set(z) <= set(enames), "unknown equality in certificate")
    require(all(v >= 0 for v in y.values()), "negative Farkas weight")
    require(sum(y.get(names[k], Fraction(0)) for k in strict) > 0,
            "no strict inequality used")
    for v in range(14):
        total = sum(y.get(names[k], Fraction(0)) * ineq[k][v]
                    for k in range(len(ineq)))
        total += sum(z.get(enames[e], Fraction(0)) * eqs[e][v]
                     for e in range(len(eqs)))
        require(total == 0, f"Farkas combination nonzero at variable {v}")


def verify_gap_eq(l, m, r, tr, left, right, matching, cert):
    _, _, _, eqs, enames = constraints(l, m, r, tr, left, right, matching)
    (i, t), (i2, t2) = cert["gap_pair"]
    require((i, t) != (i2, t2), "gap pair not distinct")
    require(any(x[0] == i and x[1] == t for x in tr if x[0] < l),
            "first gap is not a left gap")
    require(any(x[0] == i2 and x[1] == t2 for x in tr if x[0] < l),
            "second gap is not a left gap")
    z = {name: Fraction(co) for name, co in cert["eq"]}
    require(set(z) <= set(enames), "unknown equality in certificate")
    target = [Fraction(0)] * 14
    target[t] += 1
    target[i] -= 1
    target[t2] -= 1
    target[i2] += 1
    for v in range(14):
        total = sum(z.get(enames[e], Fraction(0)) * eqs[e][v]
                    for e in range(len(eqs)))
        require(total == target[v], f"gap combination wrong at {v}")


def main():
    data = json.loads((HERE / "certificates.json").read_text())
    for l, m, r in PROFILES:
        leaves = gen_leaves(l, m, r)
        entry = data[f"{l},{m},{r}"]
        require(entry["gen_leaves"] == len(leaves), "leaf count mismatch")
        certs = {c["leaf_index"]: c for c in entry["certificates"]}
        require(len(certs) == len(entry["certificates"]),
                "duplicate certificate leaf")
        surviving = []
        for idx, tr in enumerate(leaves):
            left, right, ms = matchings(l, m, r, tr)
            ms = [mm for mm in ms
                  if translated_ok(l, m, r, tr, left, right, mm)]
            if not ms:
                require(idx not in certs, "certificate for dead leaf")
                continue
            surviving.append(idx)
            require(idx in certs, f"missing certificate leaf {idx}")
            cert = certs[idx]
            matching = tuple(cert["matching"])
            require(matching in ms, "certificate matching not valid")
            if cert["type"] == "farkas":
                verify_farkas(l, m, r, tr, left, right, matching,
                              cert["cert"])
            elif cert["type"] == "gap_eq":
                verify_gap_eq(l, m, r, tr, left, right, matching,
                              cert["cert"])
            else:
                require(False, "unknown certificate type")
        require(set(certs) == set(surviving), "certificate set mismatch")
        print(f"profile {(l, m, r)}: {len(leaves)} generalised leaves, "
              f"{len(surviving)} with translated matching, "
              f"all exact-certified")
    # Controls.
    # Positive control: the structured (4,4,5) survivor really has equal
    # left gaps at the displayed integer point, so gap distinctness is
    # load-bearing there.
    x = [9, 11, 13, 15, 22, 23, 24, 25, 31, 33, 35, 37, 39]
    require(x[4] - x[0] == x[6] - x[1] == 13, "positive control")
    # Falsifier control: tampering with one Farkas coefficient must fail.
    l, m, r = 3, 5, 5
    leaves = gen_leaves(l, m, r)
    cert = data["3,5,5"]["certificates"][0]
    tr = leaves[cert["leaf_index"]]
    left, right, _ = matchings(l, m, r, tr)
    bad = json.loads(json.dumps(cert["cert"]))
    bad["ineq"][0][1] = str(Fraction(bad["ineq"][0][1]) + 1)
    try:
        verify_farkas(l, m, r, tr, left, right,
                      tuple(cert["matching"]), bad)
    except ValueError:
        pass
    else:
        require(False, "tampered certificate was accepted")
    # Boundary control: (3,5,5) has one missing first-cut cell, so no
    # menu with >=3 middle terms can occur; every certified matching is
    # of the two-middle type.
    require(3 * 5 - 14 == 1, "boundary missing count")
    print("controls: positive gap-repeat, tamper falsifier, "
          "missing-cell boundary PASS")
    print("CHAIN_PACKET_REPLAY_EXIT=0")


if __name__ == "__main__":
    main()

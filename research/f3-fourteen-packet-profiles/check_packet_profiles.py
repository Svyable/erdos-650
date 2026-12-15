#!/usr/bin/env python3
"""Exact packet exclusion of four fourteen-label regular profiles.

Builds on the profile-independent packet translation in
research/f3-fourteen-ferrers/PacketAdapter.lean (PR #42): an actual
fourteen-label / thirteen-mark open-3N window with strip profile (l,m,r)
produces, for each middle rank t, an antichain row of rank triples
(i,t,z), i<t<z, i<l or z>=l+m, pairwise compatible across rows
(a in a lower row, b in an upper row => a.i<b.i or a.z<b.z), whose
left counts (i<l) and right counts (z>=l+m) each total 14, satisfying
x_i+x_z=2*x_t for the ordered mark values x, with all first-cut gaps
x_t-x_i (i<l) distinct and all second-cut gaps x_z-x_t (z>=l+m)
distinct.

This checker enumerates every such packet for (5,4,4), (4,4,5),
(5,5,3) and (3,5,5) and verifies, in exact integer arithmetic
(Bareiss fraction-free elimination over Q), that the progression
equations of every accepted packet force two distinct first-cut gaps
(or two distinct second-cut gaps) to be equal.  Hence no actual window
has any of these four profiles.  A mod-prime search only *finds* the
collision pair; the Bareiss check is the exact verification, and a
packet whose collision does not verify exactly is a failure.

Controls: (5,3,5) positive control (the profile closed in PR #42);
boundary falsifier at totals 8 (a packet with no forced collision must
exist) and negative controls for the exact collision test.  Explicit
checks only: safe under `python3 -O`.
"""
import itertools
import sys

PRIME = 1000003


def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def rows(l, m, r, t, total=14):
    """All antichain packet rows at middle rank t with feasible counts."""
    out = []

    def rec(i, cap, cur):
        if i == t:
            lc = sum(1 for p in cur if p[0] < l)
            rc = sum(1 for p in cur if p[2] >= l + m)
            if (lc <= l and rc <= r
                    and lc >= total - (m - 1) * l
                    and rc >= total - (m - 1) * r):
                out.append((tuple(cur), lc, rc))
            return
        rec(i + 1, cap, cur)
        for z in range(t + 1, min(cap, 13)):
            if i < l or z >= l + m:
                cur.append((i, t, z))
                rec(i + 1, z, cur)
                cur.pop()

    rec(0, 13, [])
    return out


def compat(A, B):
    """Lower row A vs upper row B (both i-ascending, z-descending)."""
    j = 0
    for b in B:
        while j < len(A) and A[j][0] < b[0]:
            j += 1
        if j < len(A) and A[j][2] >= b[2]:
            return False
    return True


def find_collision_mod(l, m, r, sel, p=PRIME):
    """Find a gap pair whose difference lies in the AP row span mod p."""
    basis = {}
    for A in sel:
        for (i, t, z) in A:
            v = [0] * 13
            v[i] = (v[i] + 1) % p
            v[z] = (v[z] + 1) % p
            v[t] = (v[t] - 2) % p
            for piv in sorted(basis):
                if v[piv]:
                    f = v[piv] * pow(basis[piv][piv], -1, p) % p
                    bv = basis[piv]
                    v = [(v[j] - f * bv[j]) % p for j in range(13)]
            nz = [j for j in range(13) if v[j]]
            if nz:
                basis[nz[0]] = v

    def in_span(v):
        v = [x % p for x in v]
        for piv in sorted(basis):
            if v[piv]:
                f = v[piv] * pow(basis[piv][piv], -1, p) % p
                bv = basis[piv]
                v = [(v[j] - f * bv[j]) % p for j in range(13)]
        return not any(v)

    left = list(dict.fromkeys((i, t) for A in sel for i, t, z in A if i < l))
    right = list(dict.fromkeys((t, z) for A in sel for i, t, z in A
                               if z >= l + m))
    for kind, pairs in (("L", left), ("R", right)):
        for a, b in itertools.combinations(pairs, 2):
            v = [0] * 13
            v[a[1]] += 1
            v[a[0]] -= 1
            v[b[1]] -= 1
            v[b[0]] += 1
            if in_span(v):
                return (kind, a, b)
    return None


def exact_collision(triples, coll):
    """Bareiss fraction-free check over Q: gap difference of `coll` is a
    rational combination of the progression equations of `triples`."""
    kind, a, b = coll
    rhs = [0] * 13
    rhs[a[1]] += 1
    rhs[a[0]] -= 1
    rhs[b[1]] -= 1
    rhs[b[0]] += 1
    n = len(triples)
    M = [[0] * (n + 1) for _ in range(13)]
    for j, (i, t, z) in enumerate(triples):
        M[i][j] += 1
        M[z][j] += 1
        M[t][j] -= 2
    for k in range(13):
        M[k][n] = rhs[k]
    row = 0
    prev = 1
    for col in range(n):
        piv = next((rr for rr in range(row, 13) if M[rr][col] != 0), None)
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        pv = M[row][col]
        for rr in range(row + 1, 13):
            f = M[rr][col]
            for j in range(col, n + 1):
                M[rr][j] = (M[rr][j] * pv - f * M[row][j]) // prev
        prev = pv
        row += 1
        if row == 13:
            break
    for rr in range(13):
        if all(M[rr][j] == 0 for j in range(n)) and M[rr][n] != 0:
            return False
    return True


def search(l, m, r, total=14, use_compat=True, stop_at_unforced=False):
    """Enumerate accepted packets; return (accepted, exact_verified,
    first_unforced_or_None)."""
    R = [rows(l, m, r, t, total) for t in range(l, l + m)]
    cm = {}
    for k in range(m):
        for kk in range(k + 1, m):
            cm[(k, kk)] = [
                sum((1 << idx) for idx, (B, bb, cc) in enumerate(R[kk])
                    if not use_compat or compat(A, B))
                for A, a, b in R[k]
            ]
    accepted = 0
    verified = 0
    unforced = None
    full = [(1 << len(R[k])) - 1 for k in range(m)]

    def rec(k, sel, lc, rc, cands):
        nonlocal accepted, verified, unforced
        if unforced is not None and stop_at_unforced:
            return
        if k == m:
            if lc == total and rc == total:
                accepted += 1
                coll = find_collision_mod(l, m, r, sel)
                triples = [p for A in sel for p in A]
                if coll is not None and exact_collision(triples, coll):
                    verified += 1
                elif unforced is None:
                    unforced = [list(A) for A in sel]
            return
        rem = m - k
        cand = cands[k]
        while cand:
            low = cand & -cand
            idx = low.bit_length() - 1
            cand -= low
            A, a, b = R[k][idx]
            if lc + a > total or rc + b > total:
                continue
            if lc + a + (rem - 1) * l < total:
                continue
            if rc + b + (rem - 1) * r < total:
                continue
            newcands = cands[:]
            for kk in range(k + 1, m):
                newcands[kk] = cands[kk] & cm[(k, kk)][idx]
            rec(k + 1, sel + [A], lc + a, rc + b, newcands)
            if unforced is not None and stop_at_unforced:
                return

    rec(0, [], 0, 0, full)
    return accepted, verified, unforced


def main():
    # Positive control: (5,3,5), closed by PR #42's dense packet.
    acc, ver, unf = search(5, 3, 5)
    print(f"(5,3,5) control: accepted={acc} exact_verified={ver}")
    require(unf is None and acc == ver and acc > 0,
            "(5,3,5) control failed")

    expected = {(5, 4, 4): 14776, (4, 4, 5): 14776,
                (5, 5, 3): 83391, (3, 5, 5): 83391}
    for prof, want in expected.items():
        acc, ver, unf = search(*prof)
        print(f"{prof}: accepted={acc} exact_verified={ver} "
              f"unforced={0 if unf is None else 1}", flush=True)
        require(acc == want, f"{prof} accepted {acc} != {want}")
        require(ver == acc and unf is None,
                f"{prof} has a packet with no exact forced collision")

    # Boundary falsifier: at totals 8 an unforced packet must exist,
    # so the checker is not vacuously reporting collisions.
    acc, ver, unf = search(5, 4, 4, total=8, stop_at_unforced=True)
    require(unf is not None, "totals=8 unexpectedly forces collision")
    print("falsifier OK: totals=8 admits an unforced packet", flush=True)
    # Negative controls for the exact collision test itself.
    require(find_collision_mod(5, 4, 4, [[], [], [], []]) is None,
            "empty packet reported a collision")
    require(not exact_collision([(0, 5, 11)], ("L", (0, 5), (1, 5))),
            "single triple reported a forced collision")
    require(exact_collision(
        [(0, 5, 11), (1, 6, 11), (0, 6, 12), (1, 7, 12)],
        ("L", (0, 5), (1, 7))),
        "(5,3,5) core collision not verified exactly")
    print("negative/positive controls OK for exact collision test")
    print("PACKET_PROFILES_PASS")


if __name__ == "__main__":
    main()

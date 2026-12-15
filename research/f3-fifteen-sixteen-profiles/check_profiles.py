"""Independent enumeration checker: Erdős 650 open-3N, 15/16 labels.

Regular deficient window: K labels, K-1 marks, strip profile (l,m,r),
l+m+r=K-1.  Necessary conditions from PR39 (general geometry):
  rectangle:  K <= l*m, K <= m*r
  extreme:    2K <= (l-1)*m + m*(r-1) + m + 1
  Ferrers:    K <= ferrers(m,r,l*m-K), K <= ferrers(m,l,r*m-K)
  ferrers(m,r,d) = sum_{j=1}^r min(m, j+d)
Aligned deficient window: K labels incl. N, at most K-1 marks, strict-strip
profile (l,m,r), l+m+r <= K-3, s=K-1 labels below N.  PR41:
  rectangle:  s <= l*m, s <= m*r
  slots:      s <= ferrers(m,r,l*m-s+1) + 2r - 1   (proved direction)
              s <= ferrers(m,l,r*m-s+1) + 2l - 1   (mirror; NOT in PR41)
Packet (PR40/42) m=3 kills are checked in packet_search.py; here only the
accepted-combination counts / forced-gap cores for the three dense profiles
are re-verified with a small independent implementation.
"""
from fractions import Fraction
import itertools

def ferr(m, r, d):
    return sum(min(m, j + d) for j in range(1, r + 1))

def check(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK FAIL: {msg}")

EXPECTED = {
    # K: (rect, ferrers_survivors, ferrers_killed)
    15: (20,
         [(2,9,3),(3,5,6),(3,6,5),(3,7,4),(3,8,3),(3,9,2),(4,4,6),(4,5,5),
          (4,6,4),(4,7,3),(5,3,6),(5,4,5),(5,5,4),(5,6,3),(6,3,5),(6,4,4),(6,5,3)],
         [(2,8,4),(2,10,2),(4,8,2)]),
    16: (25,
         [(2,9,4),(2,10,3),(3,6,6),(3,7,5),(3,8,4),(3,9,3),(3,10,2),(4,4,7),
          (4,5,6),(4,6,5),(4,7,4),(4,8,3),(4,9,2),(5,4,6),(5,5,5),(5,6,4),
          (5,7,3),(6,3,6),(6,4,5),(6,5,4),(6,6,3),(7,4,4)],
         [(2,8,5),(2,11,2),(5,8,2)]),
}
ALIGNED = {
    # K: (rect_profiles, slot_killed_proved_direction, survivors)
    15: ([(2,7,2),(2,7,3),(2,8,2),(3,5,3),(3,5,4),(3,6,3),(3,7,2),(4,4,4),(4,5,3)],
         [(2,7,2),(2,8,2)],
         [(2,7,3),(3,5,3),(3,5,4),(3,6,3),(3,7,2),(4,4,4),(4,5,3)]),
    16: ([(2,8,2),(2,8,3),(2,9,2),(3,5,3),(3,5,4),(3,5,5),(3,6,3),(3,6,4),(3,7,3),
          (3,8,2),(4,4,4),(4,4,5),(4,5,3),(4,5,4),(4,6,3),(5,3,5),(5,4,4),(5,5,3)],
         [(2,8,2),(2,9,2),(3,5,3)],
         [(2,8,3),(3,5,4),(3,5,5),(3,6,3),(3,6,4),(3,7,3),(3,8,2),(4,4,4),(4,4,5),
          (4,5,3),(4,5,4),(4,6,3),(5,3,5),(5,4,4),(5,5,3)]),
}

def regular(K):
    marks = K - 1; rect, ext, surv = [], [], []
    for l in range(marks + 1):
        for m in range(marks + 1 - l):
            r = marks - l - m
            if K <= l * m and K <= m * r:
                rect.append((l, m, r))
                if 2 * K <= (l - 1) * m + m * (r - 1) + m + 1:
                    ext.append((l, m, r))
                    if K <= ferr(m, r, l * m - K) and K <= ferr(m, l, r * m - K):
                        surv.append((l, m, r))
    return rect, ext, surv

def aligned(K):
    s = K - 1; rect, killed, surv = [], [], []
    for l in range(K):
        for m in range(K):
            for r in range(K):
                if l + m + r <= K - 3 and s <= l * m and s <= m * r:
                    rect.append((l, m, r))
                    if ferr(m, r, l * m - s + 1) + 2 * r - 1 < s:
                        killed.append((l, m, r))
                    else:
                        surv.append((l, m, r))
    return rect, killed, surv

# --- packet m=3, independent small implementation ---
def rows_for(t, l, m, r):
    T = l + m + r; out = []
    def rec(i, cap, chosen):
        if i == t:
            out.append(tuple(chosen)); return
        rec(i + 1, cap, chosen)
        for z in range(t + 1, min(cap, T)):
            if i < l or z >= l + m:
                chosen.append((i, t, z)); rec(i + 1, z, chosen); chosen.pop()
    rec(0, T, [])
    return out

def accepted(K, prof):
    l, m, r = prof
    rowsets = [[row for row in rows_for(t, l, m, r)
                if K - (m - 1) * l <= sum(i < l for i, _, _ in row) <= l
                and K - (m - 1) * r <= sum(z >= l + m for _, _, z in row) <= r]
               for t in range(l, l + m)]
    def compat(a, b):
        return all(ai < bi or az < bz for ai, _, az in a for bi, _, bz in b)
    masks = []
    for idx in range(m):
        per = []
        for a in rowsets[idx]:
            mm = []
            for j in range(idx + 1, m):
                mask = 0
                for b_idx, b in enumerate(rowsets[j]):
                    if compat(a, b): mask |= (1 << b_idx)
                mm.append(mask)
            per.append(mm)
        masks.append(per)
    out = []
    full = [(1 << len(rowsets[j])) - 1 for j in range(m)]
    def rec(idx, chosen, ls, rs, allowed):
        if idx == m:
            if ls == K and rs == K: out.append(list(chosen))
            return
        rem = m - idx - 1
        cand = allowed[idx]
        while cand:
            low = cand & (-cand); a_idx = low.bit_length() - 1; cand ^= low
            row = rowsets[idx][a_idx]
            nl = ls + sum(i < l for i, _, _ in row)
            nr = rs + sum(z >= l + m for _, _, z in row)
            if nl > K or nr > K or nl + rem * l < K or nr + rem * r < K: continue
            new_allowed = list(allowed); ok = True
            for j in range(idx + 1, m):
                new_allowed[j] = allowed[j] & masks[idx][a_idx][j - idx - 1]
                if new_allowed[j] == 0: ok = False; break
            if not ok: continue
            chosen.append(row); rec(idx + 1, chosen, nl, nr, new_allowed); chosen.pop()
    rec(0, [], 0, 0, full)
    return out

def forced_left_gap(triples, T, l):
    """Exact: some distinct left edges have gap difference in AP row space."""
    mat = [[Fraction(0)] * T for _ in triples]
    for k, (i, t, z) in enumerate(triples):
        mat[k][i] += 1; mat[k][t] -= 2; mat[k][z] += 1
    # rref
    piv = []; rr = 0
    for c in range(T):
        p = next((i for i in range(rr, len(mat)) if mat[i][c] != 0), None)
        if p is None: continue
        mat[rr], mat[p] = mat[p], mat[rr]
        pv = mat[rr][c]; mat[rr] = [v / pv for v in mat[rr]]
        for i in range(len(mat)):
            if i != rr and mat[i][c] != 0:
                f = mat[i][c]; mat[i] = [v - f * w for v, w in zip(mat[i], mat[rr])]
        piv.append(c); rr += 1
    basis = [row for row in mat if any(row)]
    def in_rs(f):
        v = f[:]
        for row, p in zip(basis, piv):
            if v[p] != 0:
                fac = v[p]; v = [a - fac * b for a, b in zip(v, row)]
        return all(a == 0 for a in v)
    left = [(i, t) for i, t, z in triples if i < l]
    for (i, t), (i2, t2) in itertools.combinations(left, 2):
        if (i, t) == (i2, t2): continue
        f = [Fraction(0)] * T; f[t] += 1; f[i] -= 1; f[t2] -= 1; f[i2] += 1
        if in_rs(f): return ((i, t), (i2, t2))
    return None

def main():
    # control: reproduce PR39 fourteen-label numbers
    rect, ext, surv = regular(14)
    check(len(rect) == 14 and len(surv) == 9, f"K14 control {len(rect)} {len(surv)}")
    arect, akilled, asurv = aligned(14)
    check(arect == [(2, 7, 2), (3, 5, 3)] and akilled == [(2, 7, 2)], "K14 aligned control")
    for K in (15, 16):
        rect, ext, surv = regular(K)
        nrect, exp_surv, exp_killed = EXPECTED[K]
        check(len(rect) == nrect, f"K{K} rect {len(rect)}")
        check(ext == rect, f"K{K} extreme kills {[p for p in rect if p not in ext]}")
        check(surv == exp_surv, f"K{K} survivors {surv}")
        check([p for p in rect if p not in surv] == exp_killed, f"K{K} killed")
        # falsifier controls: killed profiles really fail a Ferrers bound,
        # survivors really pass both (boundary: slack >= 0, some exactly 0)
        for l, m, r in exp_killed:
            check(ferr(m, r, l * m - K) < K or ferr(m, l, r * m - K) < K, f"{(l,m,r)} falsifier")
        tight = [(l, m, r) for l, m, r in surv
                 if ferr(m, r, l * m - K) == K or ferr(m, l, r * m - K) == K]
        print(f"K={K} regular: rect={len(rect)} extreme-killed=0 ferrers-killed={exp_killed} "
              f"survivors={len(surv)} ferrers-tight={tight}")
        arect, akilled, asurv = aligned(K)
        exp_rect, exp_kill, exp_surv = ALIGNED[K]
        check(arect == exp_rect, f"K{K} aligned rect {arect}")
        check(akilled == exp_kill, f"K{K} aligned killed {akilled}")
        check(asurv == exp_surv, f"K{K} aligned survivors {asurv}")
        # mirror slot bound kills no extra profile at 15/16 (checked, not assumed)
        mirror_extra = [(l, m, r) for l, m, r in asurv
                        if ferr(m, l, r * m - (K - 1) + 1) + 2 * l - 1 < K - 1]
        check(mirror_extra == [], f"K{K} mirror extra {mirror_extra}")
        print(f"K={K} aligned: rect={len(arect)} slot-killed={akilled} survivors={len(asurv)} "
              f"mirror-extra-kills=0")
    # sub-deficient regular layers (marks < K-1): survivors of same bounds
    for K, total, exp in [(15, 13, 8), (15, 12, 1), (16, 14, 11), (16, 13, 4)]:
        surv = []
        for l in range(total + 1):
            for m in range(total + 1 - l):
                r = total - l - m
                if (K <= l * m and K <= m * r and 2 * K <= (l + r - 1) * m + 1
                        and K <= ferr(m, r, l * m - K) and K <= ferr(m, l, r * m - K)):
                    surv.append((l, m, r))
        check(len(surv) == exp, f"K{K} marks{total} {surv}")
        print(f"K={K} regular marks={total}: survivors={len(surv)} {surv}")
    # packet m=3 dense profiles: every accepted packet has a forced left gap
    for K, prof, exp_acc in [(14, (5, 3, 5), 4), (15, (5, 3, 6), 4),
                             (15, (6, 3, 5), 4), (16, (6, 3, 6), 232)]:
        acc = accepted(K, prof)
        check(len(acc) == exp_acc, f"packet {prof} accepted {len(acc)}")
        l, m, r = prof
        for chosen in acc:
            triples = [tr for row in chosen for tr in row]
            check(forced_left_gap(triples, l + m + r, l) is not None,
                  f"packet {prof} unforced accepted {chosen}")
        print(f"packet K={K} {prof}: accepted={len(acc)} all forced-left-gap")
    # boundary falsifier: ferrers formula spot values from PR39/41
    check(ferr(3, 5, 1) == 14 and ferr(7, 2, 2) == 7 and ferr(5, 3, 3) == 14, "ferr spot")
    print("CHECK_PASS")

if __name__ == '__main__':
    main()

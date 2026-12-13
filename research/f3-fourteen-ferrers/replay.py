"""Independent integer replay for the fourteen-label ordered-capacity lane."""
from itertools import combinations, product


def require(cond):
    if not cond:
        raise ValueError("certificate replay failed")


def cap(m, r, deficit):
    return sum(min(m, j + deficit) for j in range(1, r + 1))


# Count the cells explicitly without using the same computation twice.
for m, r, d in product(range(16), repeat=3):
    require(cap(m, r, d) == sum(i <= j + d for i in range(1, m + 1)
                                 for j in range(1, r + 1)))

before = set()
after = set()
for l, m, r in product(range(14), repeat=3):
    if l + m + r != 13 or l*m < 14 or m*r < 14:
        continue
    if 28 > (l - 1)*m + m*(r - 1) + m + 1:
        continue
    if 14 <= (r + l*m - 14)*r and 14 <= (l + r*m - 14)*l:
        before.add((l, m, r))
    if 14 <= cap(m, r, l*m - 14) and 14 <= cap(m, l, r*m - 14):
        after.add((l, m, r))
require(len(before) == 13 and len(after) == 9)
require(before - after == {(2,7,4),(2,8,3),(3,8,2),(4,7,2)})
require(after == {(r,m,l) for l,m,r in after})


def rows(t):
    for n in range(min(t, 12-t) + 1):
        for ls, rs in product(combinations(range(t), n), combinations(range(t+1,13), n)):
            row = tuple(zip(ls, (t,)*n, reversed(rs)))
            if any(i>=5 and j<8 for i,_,j in row):
                continue
            l = sum(i<5 for i,_,_ in row)
            r = sum(j>=8 for _,_,j in row)
            if 4 <= l <= 5 and 4 <= r <= 5:
                yield row,l,r


def compatible(a,b):
    return all(i<j or z<w for i,_,z in a for j,_,w in b)


core={(0,5,11),(1,6,11),(0,6,12),(1,7,12)}
leaves = 0
for (a,al,ar),(b,bl,br),(c,cl,cr) in product(*(tuple(rows(i)) for i in (5,6,7))):
    if al+bl+cl != 14 or ar+br+cr != 14:
        continue
    if not (compatible(a,b) and compatible(a,c) and compatible(b,c)):
        continue
    leaves += 1
    require(core.issubset(a+b+c))
require(leaves==4)
print("4096 ordered rectangles; four extra exclusions; four dense-packet leaves.")

# --- Packet adapter controls (falsifiers + translation sanity) ---
# Enumerated (5,3,5) rows: 36 per middle rank.
require([len(tuple(rows(t))) for t in (5, 6, 7)] == [36, 36, 36])
# Compatibility is load-bearing: exact counts alone admit triples
# missing the forced core.
counts_only_missing = 0
compat_only_missing = 0
for (a, al, ar), (b, bl, br), (c, cl, cr) in product(
        *(tuple(rows(i)) for i in (5, 6, 7))):
    if al + bl + cl == 14 and ar + br + cr == 14 \
            and not core.issubset(a + b + c):
        counts_only_missing += 1
    if compatible(a, b) and compatible(a, c) and compatible(b, c) \
            and not core.issubset(a + b + c):
        compat_only_missing += 1
require(counts_only_missing == 271)
# Exact totals are load-bearing: compatibility alone admits triples
# missing the forced core.
require(compat_only_missing == 36)
# Translation sanity on a synthetic cut geometry (marks split 3/3/3,
# edges defined by progression closure, gaps distinct on both cuts):
# packet rows are antichains, left/right counts equal indegree/outdegree,
# rows are pairwise compatible, and every triple is a progression.
marks = [5, 15, 16, 18, 21, 26, 27, 31, 37]
markset = set(marks)
rank = {v: i for i, v in enumerate(marks)}
left, middle, right = marks[:3], marks[3:6], marks[6:]
edges_e = [(w, t) for w in left for t in middle if 2 * t - w in markset]
edges_f = [(t, z) for t in middle for z in right if 2 * t - z in markset]
require(len({t - w for w, t in edges_e}) == len(edges_e) == 6)
require(len({z - t for t, z in edges_f}) == len(edges_f) == 5)
packet_rows = []
for t in middle:
    row = tuple(sorted(
        {(rank[w], rank[t], rank[2 * t - w]) for w, tt in edges_e if tt == t}
        | {(rank[2 * t - z], rank[t], rank[z]) for tt, z in edges_f if tt == t}))
    packet_rows.append(row)
    require(all(marks[i] + marks[z] == 2 * marks[tt] for i, tt, z in row))
    require(sum(i < 3 for i, _, _ in row)
            == sum(1 for _, tt in edges_e if tt == t))
    require(sum(z >= 6 for _, _, z in row)
            == sum(1 for tt, _ in edges_f if tt == t))
    require(all(a[0] < b[0] and b[2] < a[2]
                for a, b in zip(row, row[1:])))
require(all(compatible(packet_rows[i], packet_rows[j])
            for i in range(3) for j in range(i + 1, 3)))
print("packet adapter controls: 36/36/36 rows; compat and totals "
      "load-bearing (271/36 falsifiers); synthetic translation exact.")


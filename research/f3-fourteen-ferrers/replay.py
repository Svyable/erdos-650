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

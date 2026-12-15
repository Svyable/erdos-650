"""Bounded independent controls; universal bounds are proved symbolically."""
from itertools import combinations, permutations, product

def check(h, message):
    if not h:
        raise AssertionError(message)

cases = 0
maxima = {}
for a,b,c in ((3,4,4),(4,4,3),(4,3,4)):
    mx = 0
    for aa in combinations(range(8),a):
        if aa[0] != 0: continue
        for bb in combinations(range(8),b):
            if bb[0] != 0: continue
            by_sum = {}
            for x,y in product(aa,bb):
                by_sum.setdefault(x+y,set()).add(x-y)
            for cc in combinations(by_sum,c):
                t = len(set().union(*(by_sum[s] for s in cc)))
                check(t <= 8, (aa,bb,cc,t))
                mx = max(mx,t)
                cases += 1
    check(mx == 8, (a,b,c,mx))
    maxima[a,b,c] = mx
triples = 0
for rr in combinations(range(-12,13),3):
    if 0 in rr: continue
    for ss in permutations(rr):
        if all(x+y in rr for x,y in zip(rr,ss)):
            check(any(x+y==0 for x,y in combinations(rr,2)),(rr,ss))
        triples += 1
paths = 0
for xx in combinations(range(11),3):
    for yy in combinations(range(11),3):
        zz = {2*y-x for x,y in product(xx,yy)}
        if len(zz)<=5:
            check(yy[0]-xx[0]==yy[2]-xx[1],(xx,yy,zz))
        paths += 1
P = {(0,1),(0,5),(1,0),(1,1),(1,4),(1,5),(2,0),(2,4)}
check(len(P)==len({a-b for a,b in P})==8,'eight fixture')
check({a+b for a,b in P}=={1,2,5,6},'sum fixture')
# With repeated differences the nine-cell grid on 0,1,2 has five sums.
check(len({a+b for a,b in product(range(3),repeat=2)})==5,'hypothesis control')
print(f'PASS {cases} restricted grids; maxima {maxima}; {triples} additive permutations; {paths} path cases')

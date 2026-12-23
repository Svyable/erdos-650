from itertools import combinations,product
from collections import Counter

def sets():
    return [set(c) for k in range(6) for c in combinations(range(5),k)]
cases=0
for L,R,d in product(sets(),sets(),range(-4,5)):
    A=L & {y-d for y in R}
    off={(x,y) for x,y in product(L,R) if y-x!=d}
    if len({y-x for x,y in off})!=len(off):continue
    for z in [None,*A]:
        E=off if z is None else off|{(z,z+d)}
        c=Counter(x+y for x,y in E)
        assert {k:v-1 for k,v in c.items() if v>1}==Counter(x+y+d for x,y in combinations(A,2))
        assert max(c.values(),default=0)<=2
        cases+=1
print('grid',cases)


# Exhaust every subset with distinct occupied differences, including
# multiple missing diagonals. No row or column has to be used.
sets=[s for k in range(5) for s in combinations(range(4),k)]
n=tight=0
for L,R in product(sets,repeat=2):
    grid=set(product(L,R))
    diag={}
    for x,y in grid:diag.setdefault(y-x,[None]).append((x,y))
    for choice in product(*diag.values()):
        E=set(choice)-{None}
        H=grid-E
        c=Counter(y-x for x,y in H)
        loss=len(E)-len({x+y for x,y in E})
        budget=sum(k*(k+1)//2 for k in c.values())
        assert loss<=budget<=len(H)*(len(H)+1)//2
        n+=1
        tight+=loss==budget and len(c)>1
assert (n,tight)==(16879,28)
print('arbitrary grids, mixed-diagonal equalities',n,tight)

# For h holes take both pools equal to the first h+1 powers of two.
# Keep just (1,1) on the main diagonal and every off-diagonal cell.
# The smaller exponent is the 2-adic valuation of each nonzero
# difference. Its sign and odd part determine the ordered pair.
# Binary expansion distinguishes unordered sums, including 1+1.
# Thus each unordered pair of distinct powers costs exactly one
# repetition, giving h(h+1)/2 for every h.
for h in range(1,51):
    A=[2**i for i in range(h+1)]
    E={(x,y) for x,y in product(A,A) if x!=y or x==1}
    assert len(E)==len({y-x for x,y in E})
    assert len(E)-len({x+y for x,y in E})==h*(h+1)//2
print('sharp through 50')

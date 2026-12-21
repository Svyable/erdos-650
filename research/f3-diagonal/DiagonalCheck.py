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

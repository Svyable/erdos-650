"""Independent profile arithmetic and the existing positive control."""
from itertools import combinations_with_replacement, permutations

def require(ok,msg):
    if not ok:raise ValueError(msg)
def cap(a,b,c):return sum(min(c,a+b-1-2*i) for i in range(min(a,b)))
expected={
    14:[(4,4,5)],
    15:[(4,4,6),(4,5,5)],
    16:[(3,6,6),(4,4,7),(4,5,5),(4,5,6),(5,5,5)],
}
for m in range(14,17):
    profiles=[p for p in combinations_with_replacement(range(1,m),3)
              if sum(p)<m and min(cap(*q) for q in permutations(p))>=m]
    require(profiles==expected[m],"profile drift")
    print(m,profiles)
# Positive control: the previously certified P17, not a new witness.
P={(0,3),(3,0),(0,7),(0,10),(4,3),(3,7),(7,0),(3,10),(7,3),
   (4,10),(10,0),(7,7),(10,3),(7,10),(10,7),(14,0),(14,3)}
W={w for w,v in P};V={v for w,v in P};S={w+v for w,v in P}
D={2*w+v for w,v in P}
require(len(P)==len(D)==17 and len(W)+len(V)+len(S)==16,"positive control")
require(max(W)<=14 and max(V)<=14 and max(D)<=63,"control box")
print("P17 control",len(W),len(V),len(S),len(D))

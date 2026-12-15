from functools import lru_cache
from pathlib import Path
import re,json
def need(b,msg):
    if not b: raise RuntimeError(msg)
@lru_cache(None)
def rows(t,i=0,cap=12):
    if i==t: return ((),)
    return rows(t,i+1,cap)+tuple(((i,z),)+r for z in range(t+1,cap) if i<3 or z>=9 for r in rows(t,i+1,z))
def dominates(F,G): return all(a<=b for a,b in zip(F,G))
source=Path(__file__).with_name("Dominance.lean").read_text()
layers=[]
for i in range(7):
    m=re.search(rf"def layer{i} : List State := \[(.*?)\]\n",source,re.S)
    need(m is not None,("missing layer",i))
    A=[]
    for l,r,F in re.findall(r"\((\d+), (\d+), \[([\d,]+)\]\)",m[1]):
        A.append((int(l),int(r),tuple(map(int,F.split(",")))))
    layers.append(A)
need([len(A) for A in layers]==[1,10,36,56,44,19,0],"layer sizes")
need(layers[0]==[(0,0,(0,)*12)],"initial state")
counts=[]
for t,A,B in zip(range(3,9),layers,layers[1:]):
    n=0
    for l,r,F in A:
        for Q in rows(t):
            a=l+sum(i<3 for i,z in Q); b=r+sum(z>=9 for i,z in Q)
            if not (a<=13<=a+3*(8-t) and b<=13<=b+3*(8-t)): continue
            if any(z<=F[i] for i,z in Q): continue
            n+=1
            G=tuple(max([F[j]]+[z for i,z in Q if j<=i]) for j in range(12))
            need(any(u==a and v==b and dominates(H,G) for u,v,H in B),("uncovered",t,l,r,F,Q))
    counts.append(n)
need(not layers[-1],"terminal")
need(not dominates((2,1),(1,2)) and dominates((1,1),(1,2)),"dominance direction")
print(json.dumps({"layers":[len(A) for A in layers],"checked_eligible_transitions":counts,"status":"PASS"}))

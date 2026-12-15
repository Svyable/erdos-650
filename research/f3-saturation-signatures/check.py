from itertools import combinations, product
import json

def require(p,w):
    if not p: raise RuntimeError(w)

# Set-level arithmetic oracles, not proof premises.
successor=0
for X in combinations(range(-12,13),3):
    if 0 in X or any(-x in X for x in X): continue
    require(any(all(x+y not in X for y in X) for x in X),X)
    successor+=1
# Both deleted assumptions give actual controls.
for X in ((0,1,2),(-1,1,2)):
    require(all(any(x+y in X for y in X) for x in X),X)

paths=0
for X in combinations(range(10),3):
    for Y in combinations(range(10),3):
        C={x+y for x in X for y in Y}
        if len(C)<=5:
            require(X[1]-X[0]==X[2]-X[1]==Y[1]-Y[0]==Y[2]-Y[1],(X,Y,C))
            paths+=1
require(paths>0,"minimal sums")
# Six sums suffice to break equal-step rigidity.
require(len({x+y for x in (0,1,2) for y in (0,1,3)})==6,"path boundary")

# For a fixed sum set, the optimal distinct-gap subgrid uses one pair
# for each attainable difference. Enumerate all permitted sum sets.
cases=0
best={}
for a,b,c in ((3,4,4),(4,4,3)):
    mx=0
    for A1 in combinations(range(1,7),a-1):
        A=(0,)+A1
        for B1 in combinations(range(1,7),b-1):
            B=(0,)+B1
            D={}
            for x,y in product(A,B): D.setdefault(x+y,set()).add(x-y)
            for C in combinations(D,c):
                n=len(set().union(*(D[z] for z in C)))
                require(n<=8,(A,B,C,n))
                mx=max(mx,n)
                cases+=1
    best[str((a,b,c))]=mx
# Sharp positive AP control, ordered and disjoint coordinate sets.
T=[(0,51,102),(0,55,110),(2,51,100),(2,52,102),
   (2,55,108),(2,56,110),(4,52,100),(4,56,108)]
require(len({x for x,y,z in T})+len({y for x,y,z in T})+
        len({z for x,y,z in T})==11,"size")
require(all(x<y<z and x+z==2*y for x,y,z in T),"AP")
require(len({y-x for x,y,z in T})==8,"gap")
print(json.dumps({"sumSuccessorCases":successor,"minimalPaths":paths,
                  "gridCases":cases,"maxima":best,"status":"PASS"},sort_keys=True))

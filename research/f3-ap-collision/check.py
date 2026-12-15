"""Independent collision graph and triple-output exact accounting."""
from collections import defaultdict
from itertools import combinations,product

def need(ok,*args):
    if not ok: raise AssertionError(args)

def compute(X,Y):
    g=[y-x for x,y in product(X,Y)]
    if len(set(g))!=len(g):return None
    rows=defaultdict(set)
    for x,y in product(X,Y):rows[2*y-x].add(x)
    pairs=[]
    for s in rows.values():
        need(1<=len(s)<=3,X,Y,s)
        pairs.extend((a,b) for a,b in product(s,s) if a!=b)
    E=set(pairs)
    need(len(E)==len(pairs),X,Y,"edge disjoint")
    need(E=={(a,b) for a,b in product(X,X) if a!=b
            and any(a-b==2*(u-v) for u,v in product(Y,Y))},
         X,Y,"arithmetic adjacency")
    H={z for z,s in rows.items() if len(s)==3}
    need(2*len(rows)+len(E)==6*len(X)+2*len(H),
         X,Y,rows,E,H,"exact count")
    if len(X)==3 and len(rows)<=6:
        need(len(rows)==6 and len(E)==6 and not H,X,Y,"six-output rigidity")
    return len(rows),len(E),len(H)

if __name__=="__main__":
    checked=0; saturated=0; triples=0
    for r in range(0,7):
        for X0 in combinations(range(1,12),max(r-1,0)):
            X=() if r==0 else (0,)+X0
            for a,b in combinations(range(1,8),2):
                v=compute(X,(0,a,b))
                if v is not None:
                    checked+=1
                    saturated+=len(X)==3 and v[0]==6
                    triples+=v[2]>0
    need(compute((0,6,8),(0,1,4))==(6,6,0),"triangle no triple")
    need(compute((0,4,10),(0,2,5))==(7,6,1),"triangle triple")
    need(compute((0,1,2),(0,1,2)) is None,"gap uniqueness essential")
    # Eight strict APs on eleven abstract coordinates. This verifies the
    # sharpness control independently; concurrent PRs #20/#25 prove cap 8.
    X={0,2,4};Y={10,11,14,15};Z={18,20,26,28}
    P={(0,10),(2,11),(0,14),(2,15),(2,10),(4,11),(2,14),(4,15)}
    need(len(P)==8 and len(X)+len(Y)+len(Z)==11 and
         all(x in X and y in Y and x<y<2*y-x and 2*y-x in Z for x,y in P)
         and len({y-x for x,y in P})==8,"sharp eight")
    print("PASS: full distinct-gap grids, six-output saturated, triple-bearing:",checked,saturated,triples)
    print("PASS: graph triangle/triple distinction; invalid repeated-gap and sharp eight controls")

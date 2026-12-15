#!/usr/bin/env python3
"""Exact independent replay of the arithmetic Hall critical-cut port."""
from itertools import combinations

def subsets(xs):
    return [frozenset(x) for k in range(len(xs)+1) for x in combinations(xs,k)]

def require(test,msg):
    if not test: raise ValueError(msg)

def neighbors(V,S):
    return frozenset(z for z in V if any(z%a==0 for a in S))

def main():
    instances=pairs=cores=0
    for V in subsets(tuple(range(1,9))):
        for U in subsets(tuple(range(1,6))):
            SS=subsets(tuple(sorted(U)))
            Ns={S:neighbors(V,S) for S in SS}
            ds={S:len(S)-len(Ns[S]) for S in SS}
            d=max(ds.values())
            Cs=[S for S in SS if ds[S]==d]
            A=min(Cs,key=len)
            require(all(A<=B for B in Cs),"least critical")
            if d>0:
                require(A,"positive core empty")
                cores+=1
            for A in Cs:
                for B in Cs:
                    require(ds[A&B]==d==ds[A|B],"uncrossing")
                    require(Ns[A&B]==Ns[A]&Ns[B],"common-label")
                    for z in Ns[A]&Ns[B]:
                        require(any(z%a==0 for a in A&B),"actual common divisor")
                    pairs+=1
            instances+=1
    V=frozenset({2});U=frozenset({1,2,3,4});S=frozenset({3})
    ds=lambda X:len(X)-len(neighbors(V,X))
    require(ds(S)==1 and ds(U)>ds(S),"minimal != maximum falsifier")
    # Intersections need not commute for arbitrary cuts.
    A=frozenset({1});B=frozenset({2})
    require(neighbors(V,A)&neighbors(V,B) and not neighbors(V,A&B),
            "noncritical falsifier")
    print(f"PASS: {instances} arithmetic Hall instances, {pairs} critical pairs, {cores} positive cores, both falsifiers")
if __name__=='__main__':main()

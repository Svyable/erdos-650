#!/usr/bin/env python3
"""Independent exact rank search: subset/zip enumeration, rational certificates."""
from itertools import combinations
from fractions import Fraction

CERTS = [
 ([(0,4,9),(0,5,10),(1,5,9),(1,6,10)],((0,4),(1,6))),
 ([(1,5,10),(1,6,11),(2,6,10),(2,7,11)],((1,5),(2,7))),
 ([(1,4,8),(3,4,5),(1,5,9),(3,6,9),(4,6,8)],((1,4),(1,5))),
 ([(1,5,9),(2,6,10),(3,6,9),(5,6,8),(3,7,10),(6,7,8)],((1,5),(2,6))),
 ([(1,4,8),(3,4,6),(3,6,9),(4,6,8)],((1,4),(3,6))),
]

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def row_options(t):
    for k in range(1,min(t,11-t)+1):
        for lo in combinations(range(t),k):
            l=sum(i<4 for i in lo)
            if not 1<=l<=4:
                continue
            for hi in combinations(range(t+1,12),k):
                r=sum(i>=8 for i in hi)
                if not 1<=r<=4:
                    continue
                P=tuple((i,t,j) for i,j in zip(lo,reversed(hi)))
                if all(i<4 or j>=8 for i,_,j in P):
                    yield 4-l,4-r,P

def rank(rows):
    a=[list(map(Fraction,r)) for r in rows]
    p=0
    for j in range(12):
        i=next((i for i in range(p,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[p],a[i]=a[i],a[p]
        v=a[p][j]
        a[p]=[x/v for x in a[p]]
        for i in range(p+1,len(a)):
            v=a[i][j]
            a[i]=[x-v*y for x,y in zip(a[i],a[p])]
        p+=1
    return p

def check_certificate(T,edges):
    A=[]
    for i,t,j in T:
        v=[0]*12
        v[i]+=1;v[t]-=2;v[j]+=1
        A.append(v)
    E={(i,t) for i,t,j in T if i<4}
    a,b=edges
    require(a!=b and a in E and b in E,('edge provenance',T,edges))
    v=[0]*12
    v[a[0]]-=1;v[a[1]]+=1
    v[b[0]]+=1;v[b[1]]-=1
    require(rank(A+[v])==rank(A),('forced gap',T,edges))

def main():
    for T,edges in CERTS:
        check_certificate(T,edges)
    opts=[list(row_options(t)) for t in range(4,8)]
    require([len(o) for o in opts]==[295,247,247,295],'row option counts')
    cert_sets=[set(T) for T,_ in CERTS]
    count=0;coverage=[0]*5;unique=[0]*5
    def go(i,T,de,df):
        nonlocal count
        if i==4:
            if de or df:
                return
            count+=1
            hits=[j for j,C in enumerate(cert_sets) if C<=set(T)]
            require(bool(hits),('uncovered rank pattern',T))
            for j in hits:
                coverage[j]+=1
            if len(hits)==1:
                unique[hits[0]]+=1
            return
        for d,e,P in opts[i]:
            if d>de or e>df:
                continue
            if all(a<c or b<z for a,_,b in T for c,_,z in P):
                go(i+1,T+P,de-d,df-e)
    go(0,(),3,3)
    require(count==809,('pattern count',count))
    print('row options:',[len(o) for o in opts])
    print('covered exact 13/13 patterns:',count)
    print('certificate coverage:',coverage,'exclusive coverage:',unique)
    print('five exact rational implication checks: PASS')
    print('BALANCED_RANK_REPLAY_PASS')
if __name__=='__main__':
    main()

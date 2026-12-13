"""Exact integer controls and bounded event sweep of all Lemm subfamilies.

This proves only the listed finite computations. No global exclusion.
"""
from itertools import combinations
from bisect import bisect_left,bisect_right
from math import gcd

N=1811
X=10560216278952803440879138996347219778358565593624
A=[1361,1376,1451,1466,1481,1496,1556,1571,1586,1601,1616,1676,1691,1706,1721,1796,1811]
N15=421
X15=110796530642924944117119659579566385
A15=[389,391,393,395,397,399,401,403,405,407,409,411,415,417,421]
G15={170,178,182,190,198,202,585,589,591,595,980,988,992,1000,1012}

def require(b,msg):
    if not b:raise SystemExit(msg)

def menu(a,x,n):
    return {j*a-x for j in range(x//a+1,(x+3*n-1)//a+1)}

def matching_size(A,G):
    own={}
    def aug(a,seen):
        for z in sorted(G[a]):
            if z in seen:continue
            seen.add(z)
            if z not in own or aug(own[z],seen):
                own[z]=a
                return True
        return False
    for a in A:aug(a,set())
    require(len(set(own.values()))==len(own),'duplicate owner')
    require(all(z in G[a] for z,a in own.items()),'bad matching')
    return len(own)

def controls():
    G={a:menu(a,X15,N15) for a in A15}
    require(set.union(*G.values())==G15 and len(G15)==15,'15/15 union')
    require(len(A15)==len(set(A15))==15 and max(A15)==N15,'15/15 labels')
    require(all(len(v)==3 for v in G.values()),'exact triples')
    require(matching_size(A15,G)==15,'tight matching')
    print('TIGHT15_PASS N=421 labels=15 marks=15 matching=15')
    T={a:menu(a,X,N) for a in A}
    marks=sorted(set.union(*T.values()))
    require(len(marks)==16 and matching_size(A,T)==16,'17/16')
    for a in A:
        require(matching_size([b for b in A if b!=a],T)==16,'minimal control')
    zz=[0]+marks+[3*N]
    for j in range(1,17):
        require(all(zz[i+j]-zz[i]<3*A[j-1] for i in range(18-j)),
                ('sliding span control',j))
    # Boundary-corrected reversal formula tested directly.
    for G0,n in [(G15,N15),(set(marks),N),({1,10,11,20,29},10)]:
        def prof(S):
            return (sum(z<=n for z in S),sum(n<z<=2*n for z in S),sum(2*n<z for z in S))
        l,m,r=prof(G0);e,f=int(n in G0),int(2*n in G0)
        require(prof({3*n-z for z in G0})==(r+f,m-f+e,l-e),'reflection')
    print('LEMM17_SLIDING_AND_REFLECTION_CONTROL_PASS')

def sweep(radius=100*N):
    scores={q:(10**9,None,None) for q in (14,15,16,17)}
    total=0
    for q in scores:
        for S in combinations(A,q):
            L=3*max(S)
            coords=sorted({a*j-X for a in S for j in range((X-radius)//a,(X+radius+L)//a+2)})
            events=sorted(set([-radius,radius]+[t for t in coords if -radius<=t<=radius]+
                              [t-L+1 for t in coords if -radius<=t-L+1<=radius]))
            total+=len(events)
            for t in events:
                n=bisect_left(coords,t+L)-bisect_right(coords,t)
                if n<scores[q][0]:scores[q]=(n,S,t)
        print('q',q,'min_marks',scores[q][0],'offset',scores[q][2])
    require([scores[q][0] for q in (14,15,16,17)]==[15,15,16,16],'sweep minima')
    require(total==5359657,'event total')
    print('WINDOW_EVENT_SWEEP_PASS',total)

if __name__=='__main__':
    import sys
    controls()
    if '--sweep' in sys.argv:sweep()

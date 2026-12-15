"""Exhaust all integer origins and positive scales for a fixed finite mark pool.
Absolute marks are X+z. No cutoff on the origin or scale. This is NOT an
exhaustion of all possible mark pools.
"""
from itertools import combinations
from collections import defaultdict

LEMM_X=10560216278952803440879138996347219778358565593624
LEMM=[900,1080,1110,1140,1320,1350,2696,2711,2801,2816,4072,4252,4282,4312,4492,4522]
TIGHT_X=110796530642924944117119659579566385
TIGHT=[170,178,182,190,198,202,585,589,591,595,980,988,992,1000,1012]

def require(x,msg):
    if not x:raise AssertionError(msg)

def labels(X,G):
    """a -> (previous excluded relative mark, next excluded relative mark).
    Every possible label has >=2 consecutive multiples in an open 3N
    interval, so a is a positive pair difference and both points divide.
    """
    G=sorted(G);lo,hi=G[0],G[-1];pool=set(G)
    candidates={v-u for u,v in combinations(G,2) if (X+u)%(v-u)==0}
    out={}
    for a in sorted(candidates):
        u=((X+lo+a-1)//a)*a-X
        v=((X+hi)//a)*a-X
        if v-u<a:continue
        if all(z in pool for z in range(u,v+1,a)):
            out[a]=(u-a,v+a)
    return out

def best_cover(X,G):
    G=sorted(G);lo,hi=G[0],G[-1];C=labels(X,G)
    n0=(hi-lo+4)//3 # ceil((hi-lo+2)/3)
    best=(0,None,None,[]); events=0
    for n in sorted({n0}|{max(a,n0) for a in C}):
        ev=defaultdict(list)
        for a,(P,Q) in C.items():
            if a>n:continue
            L=max(P,hi-3*n+1,1-X);R=min(Q-3*n,lo-1)
            if L<=R:ev[L].append((a,1));ev[R+1].append((a,-1))
        active=set()
        for t,changes in sorted(ev.items()):
            events+=1
            for a,d in changes:
                if d<0:active.remove(a)
                else:active.add(a)
            if len(active)>best[0]:best=(len(active),n,t,sorted(active))
    k,n,t,A=best
    if k:
        actual=set().union(*({j*a-X for j in range((X+t)//a+1,(X+t+3*n-1)//a+1)} for a in A))
        require(actual<=set(G),('unexpected mark',actual-set(G)))
        require(all(0<a<=n for a in A) and all(t<z<t+3*n for z in G),'window bound')
    return best,len(C),events

def sweep(X,pool,name):
    stats=[]
    for g in range(13,len(pool)+1):
        best=(-1,None);count=cands=events=0;bad=0
        for G in combinations(pool,g):
            b,c,e=best_cover(X,G);count+=1;cands+=c;events+=e
            if b[0]>best[0]:best=(b[0],(G,b))
            if b[0]>g:bad+=1
        stats.append(dict(pool=name,marks=g,subsets=count,best=best[0],bad=bad,candidates=cands,events=events))
        print(stats[-1]);print('best witness',best[1])
    return stats

def brute_control():
    X=10; count=0
    for g in range(2,9):
        for G in combinations(range(1,9),g):
            lo,hi=min(G),max(G);pool=set(G);best=0
            for n in range(1,hi-lo+1):
                for x in range(1,X+lo):
                    if x+3*n<=X+hi:continue
                    b=0
                    for a in range(1,n+1):
                        if all(v*a-X in pool for v in range(x//a+1,(x+3*n-1)//a+1)):b+=1
                    best=max(best,b)
            found,_,_=best_cover(X,G)
            require(found[0]==best,('brute mismatch',G,found,best))
            count+=1
    print('BRUTE_ALL_SCALE_ORIGIN_CONTROL_PASS',count)

def slide_control():
    A=[1361,1376,1451,1466,1481,1496,1556,1571,1586,1601,1616,1676,1691,1706,1721,1796,1811]
    def marks(S,x,n):
        return {j*a for a in S for j in range(x//a+1,(x+3*n-1)//a+1)}
    count=0
    for n in range(1,9):
        for k in range(1,13):
            for m in range(1,n+1):
                for S in combinations(range(1,n+1),m):
                    t=min((-(k+3*n))%a for a in S)
                    require(any((k+t+3*n)%a==0 for a in S),'endpoint hit')
                    require(marks(S,k+t,n)<=marks(S,k,n),'slide introduced mark')
                    count+=1
    t=min((-(LEMM_X+3*1811))%a for a in A)
    require(marks(A,LEMM_X+t,1811)=={LEMM_X+z for z in LEMM},'Lemm slide')
    print('ENDPOINT_SLIDE_CONTROL_PASS',count)

if __name__=='__main__':
    brute_control()
    slide_control()
    result=sweep(LEMM_X,LEMM,'Lemm')+sweep(TIGHT_X,TIGHT,'Tight15')
    require([r['best'] for r in result]==[12,13,15,17,12,13,15],('expected',result))
    require([r['bad'] for r in result]==[0,0,0,1,0,0,0],'deficient counts')
    print('ALL_SCALE_ORIGIN_FIXED_POOL_PASS')

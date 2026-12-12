#!/usr/bin/env python3
"""Independent exact integer scan of actual windows, not a proof by search."""
from itertools import combinations,product
from random import Random

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def slot(c,N,a):
    r=c%a
    if r:
        return r,a-r
    if 2*a>=N:
        return a,a
    return (2*a,a) if c%(3*a)==a else (a,2*a)

def check_window(N,k,S,counts):
    G={z for z in range(k+1,k+3*N) if any(z%a==0 for a in S)}
    A=set(S)-{N}
    c,d=k+N,k+2*N
    U={z for z in G if k<z<c}
    V={z for z in G if c<z<d}
    W={z for z in G if d<z<k+3*N}
    full=[]
    for cut,left,right in ((c,U,V),(d,V,W)):
        slots={a:slot(cut,N,a) for a in A}
        require(len(set(slots.values()))==len(A),('slot injection',N,k,S,cut))
        for a,(u,v) in slots.items():
            require(0<u<N and 0<v<N and cut-u in left and cut+v in right and
                    (cut-u)%a==0 and (cut+v)%a==0,('slot validity',N,k,S,cut,a))
        saturated=len(A)==len(left)*len(right)
        full.append(saturated)
        if saturated:
            counts['saturated cuts']+=1
            require(set(slots.values())=={(cut-u,v-cut) for u in left for v in right},('full image',N,k,S,cut))
            require(all(cut%a or N<=2*a for a in A),('small anchor',N,k,S,cut))
            for a,(u,v) in slots.items():
                require((u+v==a and a<N and cut%a!=0) or (u==v and N<=2*u),('classified cell',N,k,S,cut,a))
        counts['strict cuts']+=1
    if all(full) and V and len(W)>=2:
        counts['double saturation']+=1
        t=min(V)
        bad=2*d-t if 2*t<=2*k+3*N else 2*t-c
        for z in W-{bad}:
            w=2*t-z
            require(w in U,('predecessor',N,k,S,t,z))
            T={2*y-w for y in V-{2*c-w}}
            require(T<=W,('reflection image',N,k,S,t,z))
            require(len(V)<=len(W)+1,('capacity',N,k,S))
            if len(V)==len(W)+1:
                require(z==min(W),('equality minimum',N,k,S,z))
        require(len(W)<3 or len(V)<=len(W),('two full cuts',N,k,S))
    if N not in S or k%N:
        L={z for z in G if z<=c}
        M={z for z in G if c<z<=d}
        R={z for z in G if d<z}
        E={(x,y) for x in L for y in M if y-x in S and x%(y-x)==0}
        F={(y,z) for y in M for z in R if z-y in S and y%(z-y)==0}
        require(len(E)==len(F)==len(S),('regular cuts',N,k,S))
        D=len(L)*len(M)-len(E)
        H=len(R)*len(M)-len(F)
        for t,z in F:
            require(sum(y>=t for y in M)<=len(R)+D,('suffix bound',N,k,S,t,z))
        require(len(F)<=(len(R)+D)*len(R) and len(E)<=(len(L)+H)*len(L),('deficit bounds',N,k,S))
        counts['regular geometries']+=1
    if len(S)==13:
        require(len(G)>=13,('actual thirteen-label counterexample',N,k,S,G))
        counts['thirteen label aligned' if N in S and k%N==0 else 'thirteen label regular']+=1

def main():
    from collections import Counter
    counts=Counter()
    for N in range(2,10):
        for size in range(1,N+1):
            for S in combinations(range(1,N+1),size):
                for k in range(-N,2*N+1):
                    check_window(N,k,S,counts)
    rng=Random(65013)
    for N in range(13,41):
        for _ in range(30):
            S=tuple(sorted(rng.sample(range(1,N),12)+[N]))
            check_window(N,rng.randrange(-8,9)*N,S,counts)
            S=tuple(sorted(rng.sample(range(1,N+1),13)))
            check_window(N,rng.randrange(-4*N,5*N),S,counts)
    # Sharp necessity of saturation: N=3, k=0, label 1 divides c=3 and 2<N.
    N,k,S=3,0,{1}
    c=k+N
    G={z for z in range(k+1,k+3*N) if any(z%a==0 for a in S)}
    left={z for z in G if k<z<c}
    right={z for z in G if c<z<c+N}
    require(len(S)<len(left)*len(right) and c%1==0 and 2<N,'nonfull control')
    # Positive double-saturation with two right points.
    check_window(4,0,(2,3,4),counts)
    aligned=[(l,m,r) for l,m,r in product(range(11),repeat=3) if l+m+r<=10 and l*m>=12 and m*r>=12]
    require(aligned==[(2,6,2),(3,4,3)],aligned)
    old=[(l,m,r) for l,m,r in product(range(13),repeat=3)
         if l+m+r==12 and min(l*m,m*r)>=13 and 26<=(l-1)*m+m*(r-1)+m+1]
    new=[(l,m,r) for l,m,r in old if 13<=(r+l*m-13)*r and 13<=(l+r*m-13)*l]
    require(len(old)==6 and new==[(3,5,4),(3,6,3),(4,4,4),(4,5,3)],(old,new))
    require(counts['double saturation']>0,'nonvacuous full-cut test')
    print(dict(sorted(counts.items())))
    print('aligned saturated profiles:',aligned)
    print('regular profiles before/after:',old,new)
    print('THIRTEEN_REPLAY_PASS')

if __name__=='__main__':
    main()

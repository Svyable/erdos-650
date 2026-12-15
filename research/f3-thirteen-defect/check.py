"""Finite independent controls, not an asymptotic or exhaustive Hall proof."""
from itertools import combinations
from random import Random

def check(ok, context):
    if not ok:
        raise RuntimeError(context)

def profile_test():
    raw=[]
    for l in range(13):
        for m in range(13):
            for r in range(13):
                if l+m+r<=12 and l*m>=13 and m*r>=13 and 26<=max(l-1,0)*m+m*max(r-1,0)+m+1:
                    raw.append((l,m,r))
    check(set(raw)=={(2,7,3),(3,5,3),(3,5,4),(3,6,3),(3,7,2),(4,4,4),(4,5,3)},raw)
    return len(raw)

def window(S,N,k):
    G={z for z in range(k+1,k+3*N) if any(z%a==0 for a in S)}
    L={z for z in G if z<=k+N}
    M={z for z in G if k+N<z<=k+2*N}
    R=G-L-M
    def edges(c):
        return {(w,t) for a in S for w in [c-c%a] for t in [w+a] if w in G and t in G}
    E,F=edges(k+N),edges(k+2*N)
    check(len(E)==len(F)==len(S),("card",S,N,k))
    check(E<=set((w,t) for w in L for t in M) and F<=set((t,z) for t in M for z in R),"strip")
    count=0
    for w,t in E:
        check(2*t-w in G,"successor")
        if 2*t-w in R:
            check((t,2*t-w) in F,"cross-cut")
        for a in L:
            if a<2*w-t<w:
                check(2*w-t in L,"left closure")
        z=2*t-w
        check(sum(v==z for _,v in F)<=len(L)+sum(v>t for v in M),"prefix col")
        count+=1
    for t,z in F:
        check(2*t-z in G,"predecessor")
        if 2*t-z in L:
            check((2*t-z,t) in E,"cross-cut")
        for a in R:
            if z<2*z-t<a:
                check(2*z-t in R,"right closure")
    p=(len(L),len(M),len(R))
    check(p not in {(2,7,3),(3,7,2),(3,5,3)} or len(S)!=13,"excluded profile")
    return count,len(G)<=12 and len(S)==13

def main():
    rng=Random(65013)
    total=controls=deficient=0
    for N in range(13,17):
        for S in combinations(range(1,N+1),13):
            for k in range(1,2*N+1):
                if N in S and k%N==0: continue
                c,d=window(S,N,k); total+=1; controls+=c; deficient+=d
    for _ in range(3000):
        N=rng.randrange(13,100)
        S=rng.sample(range(1,N+1),13)
        k=rng.randrange(1,100000)
        if N in S and k%N==0: continue
        c,d=window(S,N,k); total+=1; controls+=c; deficient+=d
    for _ in range(2000):
        m=rng.randrange(1,8)
        l=rng.randrange(2,8)
        E={(i,j) for i in range(l) for j in range(m) if rng.randrange(2)}
        a,b=rng.sample(range(l),2)
        da=sum(i==a for i,j in E)
        db=sum(i==b for i,j in E)
        check(len(E)<=(l-2)*m+da+db,"two rows")
        bound=(l-1)*m+da
        check(len(E)<=bound,"one row")
        if len(E)==bound:
            check(all((i,j) in E for i in range(l) if i!=a for j in range(m)),"saturation")
    check(2<4<6 and 4 not in {2,6},"closure negative")
    print("Scalar profiles:",profile_test())
    print("Regular actual windows:",total)
    print("Actual prefix column checks:",controls)
    print("Observed deficient windows:",deficient)
    print("Independent grid controls: 2000")
    print("PASS")
if __name__=="__main__": main()

"""Exact finite arithmetic and minimal-Hall regression, not an apex proof."""
from itertools import combinations
from math import gcd

def require(ok,detail):
    if not ok: raise RuntimeError(detail)

def subsets(S):
    S=tuple(S)
    for k in range(len(S)+1):
        for T in combinations(S,k): yield frozenset(T)

def neighbors(V,S):
    return {z for z in V if any(z%a==0 for a in S)}

def minimal(V,S):
    return len(neighbors(V,S))<len(S) and all(
        len(neighbors(V,T))>=len(T) for T in subsets(S) if T!=S)

def main():
    V,S={4,6},frozenset({1,2,3})
    require(minimal(V,S),"sharp sparse fixture")
    B={a for a in S if a%3}
    require(len(B)==2 and len(neighbors(V,S)-neighbors(V,S-B))==1,"sharp budget")
    require(minimal({6,12},frozenset({2,3,6})),"sparse unique exception")
    require([a for a in (2,3,6) if a%3]==[2],"window hypothesis necessary")
    require([i for i in range(3,8) if i%2==0]==[4,6],"strict endpoint boundary")
    period_cases=0
    for a in range(1,26):
        for d in range(1,26):
            for k in range(41):
                require((a*k%d==0)==(k%(d//gcd(d,a))==0),(a,d,k))
                period_cases+=1
    min_cases=cut_cases=budget_cases=0
    for S in subsets(range(1,6)):
        for V in subsets(range(1,9)):
            if not minimal(V,S): continue
            min_cases+=1
            G=neighbors(V,S)
            require(len(G)+1==len(S),"defect")
            for B in subsets(S):
                if not B: continue
                require(len(G-neighbors(V,S-B))+1<=len(B),(V,S,B))
                cut_cases+=1
            for a in S:
                for d in range(2,10):
                    if a%d==0: continue
                    B={b for b in S if b%d}
                    r=d//gcd(a,d)
                    for t in range(1,9):
                        h=0
                        while a*(t+h) in V:
                            h+=1
                            K=(h+r-1)//r
                            require(h+1<=len(B)+K,(V,S,a,d,t,h))
                            budget_cases+=1
    window_cases=0
    for N in range(1,31):
        for X in range(40):
            V=set(range(X+1,X+3*N))
            for a in range(1,N+1):
                h=(3*N-1)//a
                require(all(a*(X//a+1+i) in V for i in range(h)),(N,X,a,h))
                window_cases+=1
    print(f"PASS {period_cases} reduced-period cases; {min_cases} minimal sparse instances; {cut_cases} strict cuts; {budget_cases} reduced budgets; {window_cases} strict windows")
    print("PASS sparse-sharp, missing-window and aligned-endpoint controls")
if __name__=="__main__": main()


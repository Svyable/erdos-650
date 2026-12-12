from itertools import combinations
from math import gcd
def check(ok, msg):
    if not ok: raise AssertionError(msg)
cases=regular=aligned=0
for N in range(1,10):
    for k in range(0,3*N+1):
        for m in range(1,min(4,N)+1):
            for S in combinations(range(1,N+1),m):
                G={z for z in range(k+1,k+3*N) if any(z%a==0 for a in S)}
                L={z for z in G if z<=k+N}
                M={z for z in G if k+N<z<=k+2*N}
                R=G-L-M
                E={(w,t) for w in L for t in M if t-w in S and w%(t-w)==0}
                F={(w,t) for w in M for t in R if t-w in S and w%(t-w)==0}
                check(len(E)==len(S) and len({t-w for w,t in E})==len(E),(N,k,S,'first'))
                check(len({t-w for w,t in F})==len(F),(N,k,S,'gap'))
                for w,t in E:
                    if N not in S or k%N:check(2*t-w in G,(N,k,S,'succ'))
                    if 2*t-w in R:check((t,2*t-w) in F,'forward')
                for t,z in F:
                    check(2*t-z in G,(N,k,S,'pred'))
                    if 2*t-z in L:check((2*t-z,t) in E,'backward')
                if N not in S or k%N:
                    regular+=1
                    check(len(F)==len(S),'second regular')
                    ell=min(L);rho=max(R)
                    check(len(E)+len(F)<=(len(L)-1)*len(M)+len(M)*(len(R)-1)+len(M)+1,'extreme')
                else:
                    aligned+=1
                    check(len(F)==len(S)-1,'aligned missing')
                cases+=1
# check the exact profile enumeration without real arithmetic
profiles=[]
for l in range(12):
    for m in range(12):
        for r in range(12):
            if l+m+r<=11 and 12<=l*m and 12<=m*r and 24<=(l-1)*m+m*(r-1)+m+1:
                profiles.append((l,m,r))
check(set(profiles)=={(2,6,3),(3,4,4),(3,6,2),(4,4,3),(3,5,3)},profiles)
print(f'PASS {cases} actual windows, {regular} regular, {aligned} aligned, five exact profiles')

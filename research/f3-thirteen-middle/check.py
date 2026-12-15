from itertools import combinations, product

def check(b, message):
    if not b:
        raise AssertionError(message)

def slot(c,N,a):
    r=c%a
    if r: return r,a-r
    if 2*a>=N: return a,a
    return (2*a,a) if c%(3*a)==a else (a,2*a)

def pair(c,N,a):
    u,v=slot(c,N,a)
    return c-u,c+v

nslots=0
for N in range(2,51):
    for c in range(-2*N,2*N+1):
        for a in range(1,N):
            u,v=slot(c,N,a)
            x,y=pair(c,N,a)
            check(0<u<N and 0<v<N and x%a==0 and y%a==0,(c,N,a,'slot'))
            check(y<=pair(c+N,N,a)[0],(c,N,a,'monotone'))
            nslots+=1
check(slot(6,6,2)==slot(12,6,2)==(2,4),'orientation boundary')
check(4+4>6,'unoriented reverse')
nsat=0; maxclean=0; witness=None; kinds=[0,0,0]
for N in range(2,10):
    for c in range(-N,2*N+1):
        for t in range(1,N):
            for T in combinations(range(1,N),t):
                P={pair(c,N,a) for a in T}; Q={pair(c+N,N,a) for a in T}
                check(len(P)==len(T)==len(Q),'inj')
                L={x for x,y in P}; M={y for x,y in P}; M2={y for y,z in Q}; R={z for y,z in Q}
                if M!=M2 or len(L)!=len(R) or P!=set(product(L,M)) or Q!=set(product(M,R)): continue
                nsat+=1
                check(all(pair(c,N,a)[1]==pair(c+N,N,a)[0] for a in T),'transport')
                bad={pair(c,N,a)[1] for a in T if 2*a<N}
                clean=M-bad
                C=sum(L)+sum(R); u=len(L)
                for y in clean:
                    neutral=C==2*u*y and all(y-N<=x for x in L) and all(z<=y+N for z in R)
                    first=C==(2*u-1)*y+c and 2*c-y in L
                    second=C==(2*u-1)*y+c+N and 2*(c+N)-y in R
                    check(neutral or first or second,(c,N,T,y,'kind'))
                    for i,b in enumerate((neutral,first,second)): kinds[i]+=b
                check(len(clean)<=2 and len(M)<=2+sum(2*a<N for a in T),(c,N,T,'capacity'))
                if len(clean)>maxclean: maxclean=len(clean); witness=(c,N,T,sorted(L),sorted(M),sorted(R))
print('PASS',nslots,'strict-slot checks;',nsat,'saturated products; row-kind counts',kinds,'max clean',maxclean,'witness',witness)
shortcases=0
for N in range(2,61):
    for c in range(-N,2*N+1):
        for a in range(1,(N+1)//2):
            if 2*a>=N or pair(c,N,a)[1]!=pair(c+N,N,a)[0]: continue
            y=pair(c,N,a)[1]; left=c%a==0; right=(c+N)%a==0
            check((left and not right and N<3*a and y==c+2*a) or
                  (not left and right and N<3*a and y==c+N-2*a) or
                  (left and right and N in (3*a,4*a)),(c,N,a,'short shape'))
            shortcases+=1
nlast=0
for N in range(2,101):
    for a in range(N//3+1,(N+1)//2):
        for b in range(N//3+1,(N+1)//2):
            if a==b or max(2*a,2*b)>=N: continue
            L={-a,-2*a,-N+b}; R={N+b,N+2*b,2*N-a}
            check(len(L)==len(R)==3,(N,a,b,'exhaust'))
            check(not (3*a in R and N-3*b in L),(N,a,b,'last aligned'))
            nlast+=1
print('PASS',shortcases,'short-shape cases;',nlast,'final aligned arithmetic controls')
refcases=0
for m in range(1,6):
    for M0 in combinations(range(6),m):
        M=set(M0)
        subs=[set(s) for j in range(m+1) for s in combinations(M0,j)]
        for v in range(1,7):
            for X,Y in product(subs,repeat=2):
                if X & {y-v for y in Y}: continue
                A={2*x for x in X}; B={2*y-v for y in Y}
                C={x for x in X if 2*x in B}; D={y for y in Y if 2*y-v in A}
                check(not C&D and len(C)==len(D)==len(A&B),(M,X,Y,v,'reflection'))
                check(2*(len(X)+len(Y))<=2*len(A|B)+len(M),(M,X,Y,v,'bound'))
                refcases+=1
check(2*len({0,2,4}&{-2,0,2})>3,'gap-hypothesis falsifier')
print('PASS',refcases,'two-row reflection tests and repeated-gap falsifier')

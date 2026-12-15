"""Independent finite controls for the actual divisible-rectangle argument."""
from itertools import combinations, product
from random import Random

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def run():
    count = menus = tight = long = 0
    rng = Random(65014)
    for n in range(1, 41):
        for k in range(0, 3*n+1):
            families = [tuple(range(1,n+1)), (n,), tuple(range(1,min(14,n)+1))]
            if n >= 14:
                families += [tuple(sorted(rng.sample(range(1,n+1),14))) for _ in range(3)]
            for s in families:
                # Actual marks remain unchanged when the exceptional label is removed.
                g = {v for v in range(k+1,k+3*n) if any(v%a==0 for a in s)}
                L = {v for v in g if v<=k+n}
                M = {v for v in g if k+n<v<=k+2*n}
                R = g-L-M
                T = tuple(a for a in s if a<n or k%n!=0)
                E = {(x,y) for x,y in product(L,M) if y-x in T and x%(y-x)==0}
                F = {(x,y) for x,y in product(M,R) if y-x in T and x%(y-x)==0}
                require(len(E)==len(F)==len(T), (n,k,s,"cut cardinality"))
                count += 1
                for a in T:
                    X = {v for v in L if v%a==0}
                    Y = {v for v in M if v%a==0}
                    Z = {v for v in R if v%a==0}
                    for A,B,I,J,K in [(X,Y,E,L,M),(Y,Z,F,M,R)]:
                        C = set(product(A,B))
                        require(len(I & C)<=len(A),(n,k,a,"divisible injection"))
                        lhs=len(I)+len(C); rhs=len(J)*len(K)+len(A)
                        require(lhs<=rhs,(n,k,a,"rectangle"))
                        if lhs==rhs:
                            require(I|C==set(product(J,K)),(n,k,a,"saturation"))
                            tight += 1
                    for t in range(1,len(Y)):
                        require(len(T)+t*t<=len(L)*len(M),(n,k,a,t,"left"))
                        require(len(T)+(t+1)*(t-1)<=len(M)*len(R),(n,k,a,t,"right"))
                        menus+=1
                        if t>=3: long+=1
                    if len(L)>=3 and len(L)*len(M)<=len(T)+4:
                        require(len(Y)<=2,(n,k,a,"propagation"))
    # Exact count obstruction, without assuming a rank profile.
    require(not any(22<=l*m and 21<=m*r for l,m,r in product(range(14),repeat=3)
                    if l+m+r<=13),"fourteen cardinal wall")
    # Strict endpoint matters at n=3a with endpoint aligned.
    a,n,k=2,6,0
    require(len([v for v in range(k+2*n+1,k+3*n) if v%a==0])==2,"strict right boundary")
    # Artificial all-cell rectangle violates the label-gap capacity.
    X={0,2}; Y={4,6}; full=set(product(X,Y))
    require(len(full)>len(X) and len({y-x for x,y in full})<len(full),"gap-injection falsifier")
    # Actual tight-cut control and falsifier to the stronger deficit-five claim.
    def boundary(n,k,s,a,expected):
        g={v for v in range(k+1,k+3*n) if any(v%b==0 for b in s)}
        l={v for v in g if v<=k+n}
        m={v for v in g if k+n<v<=k+2*n}
        require(all(b<n or k%n!=0 for b in s),"control regularity")
        require((len(l),len(m),len(l)*len(m)-len(s),sum(v%a==0 for v in m))==expected,
                ("boundary control",n,k,s))
    boundary(4,0,[2,3],2,(3,2,4,2))
    boundary(10,21,[4,6,8,10],4,(3,3,5,3))
    require(long>0 and tight>0,"nonvacuity")
    print("PASS",count,"actual windows;",menus,"menu inequalities;",long,"long-menu controls;",tight,"saturation controls")
    print("PASS cardinal wall, strict endpoint, repeated-gap falsifier")
if __name__=="__main__": run()

#!/usr/bin/env python3
"""Independent ordered-grid enumeration; no Lean-generated input."""
from itertools import combinations, product
from fractions import Fraction as F

def require(ok, data):
    if not ok:
        raise AssertionError(data)

def patterns(r,c,k):
    cells = list(product(range(r),range(c)))
    out=[]
    for chosen in combinations(cells,9):
        S=set(chosen)
        colors={}
        def go(i):
            if i==9:
                out.append(tuple((a,b,colors[a,b]) for a,b in chosen))
                return
            a,b=chosen[i]
            lo=max([v+1 for (x,y),v in colors.items() if x<=a and y<=b]+[0])
            for v in range(lo,k):
                if any(w==v and (a,y) in S and (x,b) in S for (x,y),w in colors.items()):
                    continue
                colors[a,b]=v
                go(i+1)
                del colors[a,b]
        go(0)
    return out

def rank(rows):
    a=[list(map(F,r)) for r in rows]
    pivot=0
    for j in range(len(a[0])):
        i=next((i for i in range(pivot,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[i],a[pivot]=a[pivot],a[i]
        q=a[pivot][j]
        a[pivot]=[v/q for v in a[pivot]]
        for i in range(pivot+1,len(a)):
            q=a[i][j]
            a[i]=[u-q*v for u,v in zip(a[i],a[pivot])]
        pivot+=1
        if pivot==len(a):
            break
    return pivot

def difference_vector(a,b):
    r=[0]*11
    r[a]+=1;r[4+b]-=1
    return r

def main():
    dims=[(r,c,k) for r,c,k in product(range(12),repeat=3)
          if min(r*c,r*k,c*k)>=9 and r+c+k<=11]
    require(len(dims)==10,dims)
    counts={}
    for r,c,k in dims:
        P=patterns(r,c,k)
        counts[(r,c,k)]=len(P)
        require(len(P)==(2 if (r,c,k)==(4,4,3) else 0),(r,c,k,P))
        for s in P:
            equations=[]
            for a,b,j in s:
                v=[0]*11;v[a]=1;v[4+b]=1;v[8+j]=-1
                equations.append(v)
            base=rank(equations)
            collisions=[]
            for u,v in combinations(s,2):
                t=[a-b for a,b in zip(difference_vector(*u[:2]),difference_vector(*v[:2]))]
                if rank(equations+[t])==base:
                    collisions.append((u,v))
            require(bool(collisions),s)
            print('surviving shape, forced collision:',s,collisions[0])
    X={0,1,2};Y={0,1,4,5};Z={1,2,5,6}
    P={(0,1),(0,5),(1,0),(1,1),(1,4),(1,5),(2,0),(2,4)}
    require(len(X)+len(Y)+len(Z)==11 and len(P)==8,'sharp size')
    require(all(a in X and b in Y and a+b in Z for a,b in P),'sharp sums')
    require(len({a-b for a,b in P})==8,'sharp differences')
    L={2*a for a in X};M={s+10 for s in Z};R={2*b+20 for b in Y}
    Q={(2*a,a+b+10) for a,b in P}
    require(max(L)<min(M) and max(M)<min(R),'strict thirds example')
    require(all(a in L and b in M and 2*b-a in R for a,b in Q),'sharp AP')
    require(len({b-a for a,b in Q})==8,'sharp AP gaps')
    # Deleting distinct-difference hypothesis invalidates the bound.
    full=list(product(range(3),repeat=2))
    require(len(full)==9 and len({a+b for a,b in full})==5
            and len({a-b for a,b in full})<9,'negative control')
    print('dimension counts:',counts)
    print('sharp grid and strict-third AP examples: PASS')
    print('RANK_COLOR_REPLAY_PASS')

if __name__=='__main__':
    main()

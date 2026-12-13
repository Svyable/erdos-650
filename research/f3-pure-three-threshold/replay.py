"""Independent finite replay of the pure-three rank and collision reductions."""
from itertools import product, combinations
from collections import Counter
from math import comb

def require(test, message):
    if not test:
        raise SystemExit(message)

def profiles(q):
    out=[]
    for l,m,r in product(range(q),repeat=3):
        if l>r or l+m+r>q-1 or min(l*m,m*r,l*r)<q:
            continue
        if all(2*t*q<=min(l,r)*(l*r-q)+m*t*(t+1) for t in range(q+1)):
            out.append((l,m,r))
    return out

expected={14:[(5,3,5)],15:[(5,3,6),(5,4,5)],16:[(4,4,7),(5,4,6),(5,5,5),(6,3,6)]}
for q,p in expected.items():
    require(profiles(q)==p,(q,profiles(q)))

def cap(n,m):
    return max(a*b-max(0,a+b-n)-max(0,a+b-m)
               for a,b in product(range(min(n,m)+1),repeat=2)
               if not n==m==a==b)
require((cap(4,4),cap(5,4),cap(5,5))==(6,9,12),'cross caps')

def packet_search(q,l,r,target,full_limit):
    h=l*r-q;k=min(l,r)
    types=sorted([(n,c) for n in range(2,k+1)
                  for c in range(1,min(comb(n,2),q//2)+1)],reverse=True)
    found=[];states=0;best=0
    def rec(start,left,total,ls):
        nonlocal states,best
        states+=1;best=max(best,total)
        if total>=target:
            found.append(tuple(ls))
        for idx in range(start,len(types)):
            n,c=types[idx]
            if n-1>left:continue
            if n==k and sum(a==k for a,b in ls)>=full_limit:continue
            if any(2*(c+d)>q+cap(n,m) for m,d in ls):continue
            rec(idx,left-n+1,total+c,ls+[(n,c)])
    rec(0,h,0,[])
    return best,states,found

cases=[(14,5,5,26,1),(15,5,5,21,1),(16,4,7,24,4),(16,5,5,18,1),(16,5,6,24,1)]
for q,l,r,target,limit in cases:
    best,states,found=packet_search(q,l,r,target,limit)
    if (q,l,r)==(16,5,6):
        require(found==[((4,6),(4,5),(4,5),(4,5),(3,3))],('residual',found))
    else:
        require(not found,('unexpected packet',q,l,r,found))
    print('PACKET',q,l,r,'states',states,'max',best,'target',target)

def group(rows,cols):
    diag=frozenset(zip(rows,cols))
    return diag,frozenset(product(rows,cols))-diag
G=[group(a,b) for a in combinations(range(5),4) for b in combinations(range(6),4)]
require(len(G)==75,'rank group count')
count=0;max_outside=0
for d0,c0 in G:
    cand=[(d,c) for d,c in G if not d&d0 and len(c&c0)==6]
    for (d1,c1),(d2,c2) in combinations(cand,2):
        if d1&d2:continue
        count+=1;max_outside=max(max_outside,len((c1&c2)-c0))
        require(len((c1&c2)-c0)<=3,'rank overlap')
require(count==17 and max_outside==3,('rank replay totals',count,max_outside))
print('RANK_PASS groups=75 unordered_compatible_triples=17 outside_cap=3')

# Positive boundary controls: distinct differences with 15 labels on 15
# projected marks, and the known 17-label/16-mark Lemm donor.
controls=[({3,6,8,9,11},{13,15,16,18},{4,5,7,9,10,12},15),
          ({1,7,8,9,15,16},{8,9,15,16},{-7,-1,0,1,7,8},17)]
for A,M,B,q in controls:
    edges={}
    for x,y in product(sorted(A),sorted(B)):
        if x+y in M:edges.setdefault(y-x,(x,y))
    require(len(edges)==q,('control',q,len(edges)))
    E=set(edges.values());h=len(A)*len(B)-q
    c=sum(comb(n,2) for n in Counter(x+y for x,y in E).values())
    require(2*c<=min(len(A),len(B))*h,('collision inequality',q))
    require(all(2*t*q<=2*c+len(M)*t*(t+1) for t in range(q+1)),('convexity',q))
    print('CONTROL',q,'marks',len(A)+len(M)+len(B),'collisions',c)
print('PURE_THREE_FINITE_REPLAY_PASS')

#!/usr/bin/env python3
"""Exact uniform rank certificate for the three-pool digit gadget threshold."""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from fractions import Fraction
from collections import Counter

EXPECTED={14:{(4,4,5):(1,1)},15:{(4,4,6):(2,2),(4,5,5):(66,66)},
16:{(3,6,6):(1,1),(4,4,7):(1,1),(4,5,5):(2,2),(4,5,6):(965,953),(5,5,5):(10424,10414)}}
def require(ok,msg):
    if not ok:raise ValueError(msg)
def cap(a,b,c):return sum(min(c,a+b-1-2*i) for i in range(min(a,b)))
def profiles(m):
    return [p for p in combinations_with_replacement(range(1,m),3)
            if sum(p)<m and min(cap(*q) for q in permutations(p))>=m]

def frontier(a,b,c,m):
    """Row-major NW prefix maxima, ranks 1..c (0 = no predecessor)."""
    def children(pos,front,k,used):
        j=pos%b; q=max(front[j],front[j-1] if j else 0)
        f=list(front);f[j]=q
        yield 0,(pos+1,tuple(f),k,used)
        for r in range(q+1,c+1):
            f[j]=r
            yield r,(pos+1,tuple(f),k+1,used|(1<<(r-1)))
    @lru_cache(None)
    def count(pos,front,k,used):
        if k>m or k+a*b-pos<m:return 0,0
        if pos==a*b:return (1,int(used==(1<<c)-1)) if k==m else (0,0)
        n=u=0
        for _,st in children(pos,front,k,used):
            x,y=count(*st);n+=x;u+=y
        return n,u
    start=(0,(0,)*b,0,0)
    def enumerate_full(st,word):
        if st[0]==a*b:
            yield word;return
        for r,ns in children(*st):
            if count(*ns)[1]:yield from enumerate_full(ns,word+(r,))
    return count(*start),enumerate_full(start,())

def basis_of(rows):
    basis={}
    for row in rows:
        v=list(map(Fraction,row))
        for k,r in sorted(basis.items()):
            z=v[k]
            if z:v=[x-z*y for x,y in zip(v,r)]
        p=next((i for i,x in enumerate(v) if x),None)
        if p is not None:
            z=v[p];basis[p]=[x/z for x in v]
    return sorted(basis.items())
def reduce(v,basis):
    v=list(map(Fraction,v))
    for p,r in basis:
        z=v[p]
        if z:v=[x-z*y for x,y in zip(v,r)]
    return tuple(v)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))

def check_profile(a,b,c,m):
    counts,words=frontier(a,b,c,m)
    require(counts==EXPECTED[m][(a,b,c)],'frontier count drift')
    stats=Counter();seen=set()
    def expr(p,u,v):
        i,j=divmod(p,b);r=[0]*(a+b);r[i]=u;r[a+j]=v;return tuple(r)
    for word in words:
        require(word not in seen,'duplicate rank pattern');seen.add(word)
        P=[p for p,r in enumerate(word) if r]
        require(len(P)==m and set(word)-{0}==set(range(1,c+1)),'wrong cardinality')
        for p in P:
            for q in P:
                if p!=q and p//b<=q//b and p%b<=q%b:
                    require(word[p]<word[q],'not strict on product order')
        reps={};rows=[]
        for p in P:
            r=word[p];v=expr(p,1,1)
            if r in reps:rows.append(sub(v,reps[r]))
            else:reps[r]=v
        B=basis_of(rows)
        diffs=[sub(expr((i+1)*b,1,0),expr(i*b,1,0)) for i in range(a-1)]
        diffs += [sub(expr(j+1,0,1),expr(j,0,1)) for j in range(b-1)]
        diffs += [sub(reps[r+1],reps[r]) for r in range(1,c)]
        if any(not any(reduce(v,B)) for v in diffs):stats['zero_order']+=1;continue
        for u,v in [(2,1),(1,2),(1,-1)]:
            code=[reduce(expr(p,u,v),B) for p in P]
            require(len(set(code))<len(code),f'uncertified pattern {a,b,c,m,word,u,v}')
        stats['all_codes_collide']+=1
    require(len(seen)==counts[1] and sum(stats.values())==counts[1],'incomplete proof')
    print(m,(a,b,c),counts,dict(stats),flush=True)

def main():
    for m in range(1,17):
        ps=profiles(m)
        require(ps==sorted(EXPECTED.get(m,{})),'profile completeness')
        for a,b,c in ps:check_profile(a,b,c,m)
    P={(0,3),(3,0),(0,7),(0,10),(4,3),(3,7),(7,0),(3,10),(7,3),
       (4,10),(10,0),(7,7),(10,3),(7,10),(10,7),(14,0),(14,3)}
    require(len(P)==len({2*w+v for w,v in P})==17,'control codes')
    require(len({w for w,v in P})+len({v for w,v in P})+len({w+v for w,v in P})==16,'control budget')
    print('EXACT DIGIT-GADGET THRESHOLD 17; NOT THE GENERAL f3 THRESHOLD')
if __name__=='__main__':main()

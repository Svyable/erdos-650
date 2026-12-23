"""Exact Lemm-square provenance, CRT window and Hall witness replay."""
from itertools import product
from math import gcd

BASE = [(0,1),(1,1),(1,0),(2,0),(2,-1),(3,-1),(3,-2)]
Q = [(7,8),(7,1),(1,8),(8,8),(8,1),(15,1),(1,7),(8,7),(8,0),
     (15,0),(15,-7),(9,7),(9,0),(16,0),(16,-7),(9,-1),(16,-1)]
N = 1811
X = 10560216278952803440879138996347219778358565593624
M, D, E = 1706, 15, 870
EXPECTED = {900,1080,1110,1140,1320,1350,2696,2711,2801,2816,
            4072,4252,4282,4312,4492,4522}

def require(condition, message):
    if not condition:
        raise SystemExit(message)

square = {(u+7*s,v+7*t) for (u,v),(s,t) in product(BASE, repeat=2)}
require(len(square)==49 and len({v-u for u,v in square})==49, "square distinct differences")
require(len(set(Q))==17 and set(Q)<=square, "donor subfamily")
require(len({v-u for u,v in Q})==17, "gap injectivity")
require(tuple(len({p(u,v) for u,v in Q}) for p in
              [lambda u,v:2*u,lambda u,v:u+v,lambda u,v:2*v])==(6,4,6),
        "projection sizes")
rows = {M+D*(v-u):E+2*D*u for u,v in Q}
require(len(rows)==17 and max(rows)==N and min(rows)>N//2, "label sizes")

def neighborhood(a, x=X):
    return {q*a-x for q in range(x//a+1, (x+3*N-1)//a+1)}

G=set()
for a,d in rows.items():
    require(0<d<=a and d+2*a<3*N<=d+3*a and (X+d)%a==0, ("row",a))
    require(neighborhood(a)=={d,d+a,d+2*a}, ("exact neighborhood",a))
    G.update(neighborhood(a))
require(G==EXPECTED and len(G)==16, "exact union")
require(N not in G and 2*N not in G and X%N!=0, "regular strict bands")
require(tuple(sum(i*N<z<(i+1)*N for z in G) for i in range(3))==(6,4,6), "profile")

def matching(A):
    owner={}
    def augment(a,seen):
        for b in sorted(neighborhood(a)):
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b],seen):
                owner[b]=a
                return True
        return False
    for a in sorted(A):
        augment(a,set())
    require(len(owner)==len(set(owner.values())), "distinct labels")
    require(all(b in neighborhood(a) for b,a in owner.items()), "valid matching")
    return len(owner)

A=set(rows)
require(matching(A)==16, "deficient")
for a in A:
    require(matching(A-{a})==16, ("minimality",a))
require(any(neighborhood(a,X+1)!=neighborhood(a) for a in A), "origin mutation")
require(set.union(*(neighborhood(a) for a in A))!=EXPECTED-{min(EXPECTED)}, "deleted mark")
print("LEMM_SQUARE_PASS: 49 distinct differences, selected 17 with projection sizes (6,4,6)")
print("EXACT_WINDOW_PASS: 17 labels 16 marks at N=1811")
print("MINIMAL_HALL_PASS: 17 single-label deletions")

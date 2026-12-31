"""Independent exact arithmetic replay; no scan over the huge origin."""
from itertools import product
from math import gcd

N = 49004
X = 106032386675329929738336040852730773977507993345265620828488720339148729517363984363206319023635113724415998708992393118624236012722441
P = list(product(range(3), repeat=3)) + list(product([3], range(2), range(3)))
A = {42450+i+36*j+3240*k for i,j,k in P}
expected = {19663,19664,19665,19734,19735,19736,19737,19806,19807,19808,19809,
            62187,62223,62259,65427,65463,65499,68667,68703,68739,
            104709,104710,104711,104712,111189,111190,111191,111192,
            117669,117670,117671,117672}

def require(p, msg):
    if not p:
        raise SystemExit(msg)

def neighborhood(a, x=X):
    lo = x//a + 1
    hi = (x+3*N-1)//a
    return {q*a-x for q in range(lo, hi+1)}

require(len(P)==len(A)==33 and max(A)==N and X>0, "labels")
require(all(a>N//2 for a in A), "large label split")
G = set()
for i,j,k in P:
    a = 42450+i+36*j+3240*k
    d = 19809-i-72*j
    require(neighborhood(a)=={d,d+a,d+2*a}, ("row",a))
    G.update(neighborhood(a))
require(G==expected and len(G)==32, "exact union")
require(N not in G and 2*N not in G and X%N!=0, "strict regular window")
profile = tuple(sum(t*N<z<(t+1)*N for z in G) for t in range(3))
require(profile==(11,9,12), "profile")

# Augmenting paths, independent of the cardinality proof.
def matching(labels):
    owner = {}
    def augment(a, seen):
        for b in sorted(neighborhood(a)):
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = a
                return True
        return False
    for a in sorted(labels):
        augment(a,set())
    require(len(set(owner.values()))==len(owner), "injective owner")
    require(all(b in neighborhood(a) for b,a in owner.items()), "valid edges")
    return len(owner)

require(matching(A)==32, "max matching")
for a in A:
    require(matching(A-{a})==32, ("deletion",a))
require(any(neighborhood(a,X+1)!=neighborhood(a) for a in A), "origin mutation")
require(all(any(z in neighborhood(a) for a in A) for z in G), "each mark necessary")
require(set.union(*(neighborhood(a) for a in A)) != G-{min(G)}, "omitted mark")
print("F3_33_ARITHMETIC_PASS: labels=33 marks=32 profile=(11,9,12)")
print("MINIMAL_HALL_PASS: all 33 single-label deletions have matching size 32")

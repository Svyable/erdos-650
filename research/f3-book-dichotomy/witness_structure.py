"""Exact structure of the 17-label / 16-mark witness (PR #45 data, copied from
research/f3-first-failure/replay.py).  Integer arithmetic only; no solver.

Checks: every label has exactly three multiples, one in each band
(x, x+N], (x+N, x+2N], (x+2N, x+3N); band counts (6,4,6); right band is a
translate of the left band; every mark has at least two owners; the family is
matching-critical (every 16-label deletion matches all 16 marks); and the 17
labels are 17 cells of L x R with only 4 distinct sums and 17 distinct
differences, the pure-three pattern of research/f3-pure-three-threshold.
"""
N=1811
X=10560216278952803440879138996347219778358565593624
A=[1361,1376,1451,1466,1481,1496,1556,1571,1586,1601,1616,1676,1691,1706,1721,1796,1811]

def menu(a):
    return sorted(j*a-X for j in range(X//a+1,(X+3*N-1)//a+1))

def matching(labels,M):
    own={}
    def aug(a,seen):
        for z in M[a]:
            if z in seen: continue
            seen.add(z)
            if z not in own or aug(own[z],seen):
                own[z]=a; return True
        return False
    return sum(aug(a,set()) for a in labels)

def req(b,msg):
    if not b: raise SystemExit('FAIL '+msg)

M={a:menu(a) for a in A}
marks=sorted({z for v in M.values() for z in v})
req(len(marks)==16 and len(A)==17 and max(A)==N,'size')
L=[z for z in marks if 0<z<=N]; Mid=[z for z in marks if N<z<=2*N]; R=[z for z in marks if 2*N<z<3*N]
req((len(L),len(Mid),len(R))==(6,4,6),'bands')
for a in A:
    p,q,r=M[a] if len(M[a])==3 else (None,None,None)
    req(len(M[a])==3 and p<=N<q<=2*N<r,'pure triple %d'%a)
c=R[0]-L[0]
req([z+c for z in L]==R,'R is a translate of L')
deg={z:sum(z in M[a] for a in A) for z in marks}
req(min(deg.values())>=2,'degree two')
req(matching(A,M)==16,'deficient by one')
req(all(matching([b for b in A if b!=a],M)==16 for a in A),'matching-critical')
cells=[(M[a][0],M[a][2]) for a in A]
req(len({r-p for p,r in cells})==17,'distinct differences')
req(len({p+r for p,r in cells})==4,'four sums')
print('WITNESS_STRUCTURE_PASS bands=(6,4,6) translate=%d degrees=%s sums=4 diffs=17'%(c,sorted(deg.values())))

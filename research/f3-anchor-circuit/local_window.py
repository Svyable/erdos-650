"""Reproduce and verify the complete finite matching at the Lemm-derived
window from PR47, not just its 17 selected labels.
Lemm support: arXiv:1404.3745v2, Theorem 2.1; selected witness data from
Svyable/erdos-650 PR47 at bfc8a771e4aab19f3aedba6b7496f86d72a370a4.
"""
import sys
sys.setrecursionlimit(100000)
X=10560216278952803440879138996347219778358565593624
N=1811
Q=[(7,8),(7,1),(1,8),(8,8),(8,1),(15,1),(1,7),(8,7),(8,0),
   (15,0),(15,-7),(9,7),(9,0),(16,0),(16,-7),(9,-1),(16,-1)]
S={1706+15*(v-u) for u,v in Q}
EXPECTED={900,1080,1110,1140,1320,1350,2696,2711,2801,2816,
          4072,4252,4282,4312,4492,4522}
def require(ok,msg):
    if not ok:raise ValueError(msg)
def menus(n,x):
    return {a:range(a-(x%a),3*n,a) for a in range(1,n+1)}
def match(M,exclude=(),blocked=(),restrict=None):
    excl=set(exclude);blocked=set(blocked);owner={};left={}
    def augment(a,seen):
        for p in M[a]:
            if p in blocked or p in seen:continue
            seen.add(p)
            if p not in owner or augment(owner[p],seen):
                owner[p]=a;left[a]=p
                return True
        return False
    A=set(M) if restrict is None else set(restrict)
    for a in sorted(A,key=lambda a:(len(M[a]),-a)):
        if a not in excl:augment(a,set())
    require(len(owner)==len(left) and all(owner[p]==a and p in M[a] for a,p in left.items()),'invalid matching')
    require(set(left)<=A-excl and not set(owner)&blocked,'matching scope')
    return left
def certificates():
    M=menus(N,X)
    require(len(S)==17 and max(S)==N,'label count')
    G=set().union(*(set(M[a]) for a in S))
    require(G==EXPECTED and len(G)==16,'actual neighborhood')
    out=match(M,S,G)
    require(set(out)==set(M)-S and not set(out.values())&G,'outside certificate')
    inside={}
    for d in sorted(S):
        g=match(M,exclude=[d],restrict=S)
        require(set(g)==S-{d} and set(g.values())==G,'inside deletion certificate')
        inside[d]=g
    prev=max(M[a][0]-a for a in S);nxt=min(M[a][-1]+a for a in S)
    require((prev,nxt)==(-11,5433),'plateau boundary')
    return G,out,inside
if __name__=='__main__':
    G,out,inside=certificates()
    print('EXACT ENDPOINT: 17 labels / 16 marks; 1794 outside labels match outside; all 17 deletion certificates PASS')
    print('prior/next excluded offset boundaries -11 and 5433')

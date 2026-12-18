import sys, itertools, json, os, numpy as np
from fractions import Fraction
from math import lcm, gcd
from scipy.optimize import linprog
from collections import Counter
sys.setrecursionlimit(100000)
n,L,H,al = map(int, sys.argv[1:5]); s=al
T = n if al else n+1
OUT = sys.argv[5] if len(sys.argv)>5 else None
COVER = os.environ.get('F3_PROJECTED_COVER') == '1'
CAP = int(os.environ.get('F3_PROBE_NODES', '0'))
DIRECT_DUAL = os.environ.get('F3_DIRECT_DUAL') == '1'
# ---- vertices: key-grouped, keys ordered (i,u) lexicographic? ordering by count
def blocks_of_key(i,u):
    out=[]
    for j in range(H,n):
        out.append((i,u,j,i,u,j))
        for v in range(u+1,H):
            out.append((i,u,v,u,v,j))
            if i>0 and j+1<n:
                for t in range(u+1,v): out.append((i,u,t,t,v,j))
    return out
keys=[(i,u) for i in range(L) for u in range(L,H) if not (al and u==H-1)]
keys.sort(key=lambda k:(len(blocks_of_key(*k)),k))
B=[b for k in keys for b in blocks_of_key(*k)]
V=len(B)
rkeys=sorted(set((b[4],b[5]) for b in B))
lid={k:x for x,k in enumerate(keys)}; rid={k:x for x,k in enumerate(rkeys)}
def ordered(a,b):
    return a[0]>b[0] or a[2]>b[2] or a[1]<b[1] or (a[1]==b[1] and a[0]==b[0] and a[2]==b[2])
def compat(p,q):
    if p[0]==q[0] and p[1]==q[1]: return False
    if p[4]==q[4] and p[5]==q[5]: return False
    for a in (p[0:3],p[3:6]):
        for b in (q[0:3],q[3:6]):
            if not ordered(a,b) or not ordered(b,a): return False
    return True
adj=[0]*V; kal=[0]*V; kar=[0]*V
for x in range(V):
    for y in range(x+1,V):
        if compat(B[x],B[y]):
            adj[x]|=1<<y; kal[x]|=1<<lid[(B[y][0],B[y][1])]; kar[x]|=1<<rid[(B[y][4],B[y][5])]
lmask=[0]*V; rmask=[0]*V
for x in range(V):
    for y in range(V):
        if B[x][0:2]==B[y][0:2]: lmask[x]|=1<<y
        if B[x][4:6]==B[y][4:6]: rmask[x]|=1<<y
# ---- rows: (kind, form dict, c, iseq)
NV=n+1
def frame_rows():
    R=[]
    R.append(('F0',{0:1},1,False))
    for k in range(n-1): R.append((('Finc',k),{k+1:1,k:-1},1,False))
    R.append(('F3',{n:3,n-1:-1},1,False))
    R.append(('FL1',{n:1,L-1:-1},0,False))
    R.append(('FL2',{L:1,n:-1},1,False))
    R.append(('FH1',{n:2,H-1:-1},0,False))
    R.append(('FH2',{H:1,n:-2},1,False))
    if s:
        R.append(('FA1',{L-1:1,n:-1},0,True))
        R.append(('FA2',{H-1:1,n:-2},0,True))
    return R
def add(d,k,c):
    d[k]=d.get(k,0)+c
def block_rows(p,b):
    i,u,t,ss,v,j=b
    R=[]
    def f(pairs):
        d={}
        for k,c in pairs: add(d,k,c)
        return {k:c for k,c in d.items() if c}
    R.append((('B0',p),f([(u,1),(i,-1)]),1,False))
    R.append((('B1',p),f([(n,1),(u,-1),(i,1)]),1 if s else 0,False))
    R.append((('E1',p),f([(t,1),(u,-2),(i,1)]),0,True))
    R.append((('E2',p),f([(v,1),(ss,-1),(u,-1),(i,1)]),0,True))
    R.append((('E3',p),f([(j,1),(v,-1),(u,-1),(i,1)]),0,True))
    if u<t and t==ss and ss<v:
        R.append((('X1',p),f([(i,2),(0,-1),(u,-1)]),0,False))
        R.append((('X2',p),f([(u,1),(i,-2),(i-1,1)]),0,False))
        R.append((('X3',p),f([(n-1,1),(j,-1),(u,-1),(i,1)]),0,False))
        R.append((('X4',p),f([(u,1),(i,-1),(j+1,-1),(j,1)]),0,False))
    return R
FR=frame_rows()
def rows_of(P):
    R=list(FR)
    for p,x in enumerate(P): R+=block_rows(p,B[x])
    return R
def vec(d):
    r=np.zeros(NV)
    for k,c in d.items(): r[k]+=c
    return r
def check_farkas(R,mult):
    tot=[0]*NV; c=0; m=0
    for (kind,d,cc,eq),l in zip(R,mult):
        if l==0: continue
        if not eq and l<0: return False
        for k,v in d.items(): tot[k]+=l*v
        c+=l*cc; m+=abs(l)
    return all(z==0 for z in tot) and c>0
def farkas(R):
    if not DIRECT_DUAL:
        # primal feasibility first
        Aub=[];bub=[];Aeq=[];beq=[]
        for kind,d,c,eq in R:
            if eq: Aeq.append(vec(d)); beq.append(c)
            else: Aub.append(-vec(d)); bub.append(-c)
        res=linprog(np.zeros(NV),A_ub=np.array(Aub),b_ub=np.array(bub),A_eq=np.array(Aeq) if Aeq else None,b_eq=np.array(beq) if beq else None,bounds=[(None,None)]*NV,method='highs')
        if res.status!=2: return None
    # dual: vars lam (ineq >=0), mu (eq free): sum l*form = 0, sum l*c = 1, minimize sum |l|
    m=len(R); 
    # split mu = mp - mn
    cols=[]
    for idx,(kind,d,c,eq) in enumerate(R):
        cols.append((idx,1)); 
        if eq: cols.append((idx,-1))
    A=np.zeros((NV+1,len(cols))); b=np.zeros(NV+1); b[NV]=1
    for ci,(idx,sg) in enumerate(cols):
        kind,d,c,eq=R[idx]
        for k,v in d.items(): A[k,ci]=sg*v
        A[NV,ci]=sg*c
    r=linprog(np.ones(len(cols)),A_eq=A,b_eq=b,bounds=[(0,None)]*len(cols),method='highs')
    if DIRECT_DUAL and r.status == 2: return None
    assert r.status==0, r
    mult=[Fraction(0)]*m
    for ci,(idx,sg) in enumerate(cols):
        mult[idx]+=sg*Fraction(r.x[ci]).limit_denominator(10000)
    den=1
    for f in mult: den=lcm(den,f.denominator)
    mi=[int(f*den) for f in mult]
    g=0
    for z in mi: g=gcd(g,z)
    mi=[z//g for z in mi]
    if not check_farkas(R,mi):
        raise Exception("rationalize failed")
    return mi
def gapcert(R,P):
    E=[(idx,d) for idx,(kind,d,c,eq) in enumerate(R) if eq]
    M=np.array([vec(d) for _,d in E]) if E else np.zeros((0,NV))
    r0=np.linalg.matrix_rank(M) if E else 0
    for p,q in itertools.combinations(range(len(P)),2):
        bp=B[P[p]];bq=B[P[q]]
        g={}
        add(g,bp[1],1);add(g,bp[0],-1);add(g,bq[1],-1);add(g,bq[0],1)
        gv=vec(g)
        if not gv.any(): continue
        if np.linalg.matrix_rank(np.vstack([M,gv]))==r0:
            sol,_,_,_=np.linalg.lstsq(M.T,gv,rcond=None)
            mult=[Fraction(z).limit_denominator(10000) for z in sol]
            den=1
            for f in mult: den=lcm(den,f.denominator)
            mi=[int(f*den) for f in mult]
            tot=[0]*NV
            for (idx,d),l in zip(E,mi):
                for k,v in d.items(): tot[k]+=l*v
            ok=all(tot[k]==den*gv[k] for k in range(NV))
            if not ok: raise Exception("gap rationalize failed")
            full=[0]*len(R)
            for (idx,d),l in zip(E,mi): full[idx]=l
            return (p,q,den,full)
    return None
FK={'F0':0,'F3':1,'FL1':2,'FL2':3,'FH1':4,'FH2':5,'FA1':6,'FA2':7}
BK={'B0':0,'B1':1,'E1':2,'E2':3,'E3':4,'X1':5,'X2':6,'X3':7,'X4':8}
def rid_of(kind,lp):
    if isinstance(kind,str): return FK[kind]
    if kind[0]=='Finc': return 8+kind[1]
    return 64+16*(lp-1-kind[1])+BK[kind[0]]
def zig(l): return 2*l if l>=0 else -2*l-1
st=Counter(); toks=[]; maxmult=[0]
def popc(x): return bin(x).count('1')
ends = [(lid[b[:2]], rid[b[4:6]]) for b in B]
def projected_cover(mask, ends, nl, nr, need):
    if need <= 0:
        return None
    neigh = [[] for _ in range(nl)]
    active = mask
    while active:
        bit = active & -active
        a, b = ends[bit.bit_length() - 1]
        neigh[a].append(b)
        active ^= bit
    mate = [-1] * nr
    seen = set()

    def augment(a):
        for b in neigh[a]:
            if b not in seen:
                seen.add(b)
                if mate[b] == -1 or augment(mate[b]):
                    mate[b] = a
                    return True
        return False

    matched = 0
    for a in range(nl):
        if neigh[a]:
            seen.clear()
            if augment(a):
                matched += 1
                if matched >= need:
                    return None
    # Alternate from exposed left keys, then take (L minus reached) + reached R.
    left_match = set(mate) - {-1}
    reach_l = set(range(nl)) - left_match
    reach_r = set()
    queue = list(reach_l)
    for a in queue:
        for b in neigh[a]:
            if b in reach_r or mate[b] == a:
                continue
            reach_r.add(b)
            other = mate[b]
            if other != -1 and other not in reach_l:
                reach_l.add(other)
                queue.append(other)
    return sorted(set(range(nl)) - reach_l), sorted(reach_r)


def visit(P,C,KL,KR,fresh):
    if CAP and st['nodes'] >= CAP:
        st['frontier'] += 1
        return
    st['nodes']+=1
    if len(P)+popc(KL)<T: toks.extend([1,popc(KL)]+[keys[b][0]*64+keys[b][1] for b in range(len(keys)) if KL>>b&1]); st['count']+=1; return
    if len(P)+popc(KR)<T: toks.extend([2,popc(KR)]+[rkeys[b][0]*64+rkeys[b][1] for b in range(len(rkeys)) if KR>>b&1]); st['count']+=1; return
    if COVER:
        need = T-len(P)
        cover = projected_cover(C, ends, len(keys), len(rkeys), need)
        if cover is not None:
            ls, rs = cover
            lcodes = [keys[i][0]*64+keys[i][1] for i in ls]
            rcodes = [rkeys[j][0]*64+rkeys[j][1] for j in rs]
            toks.extend([7,len(ls),*lcodes,len(rs),*rcodes]); st['cover']+=1; return
    if fresh and len(P)>=2:
        R=rows_of(P)
        f=farkas(R)
        if f is not None:
            tl=[(rid_of(R[k][0],len(P)),f[k]) for k in range(len(R)) if f[k]]; toks.extend([3,len(tl)]+[z for r,l in tl for z in (r,zig(l))])
            maxmult[0]=max(maxmult[0],max(abs(z) for z in f)); st['farkas']+=1; return
        g=gapcert(R,P)
        if g is not None:
            p,q,den,full=g
            tl=[(rid_of(R[k][0],len(P)),full[k]) for k in range(len(R)) if full[k]]; toks.extend([4,len(P)-1-p,len(P)-1-q,den,len(tl)]+[z for r,l in tl for z in (r,zig(l))])
            maxmult[0]=max(maxmult[0],den,max(abs(z) for z in full)); st['gap']+=1; return
    if C==0 and len(P)<T:
        toks.append(6); st['empty']+=1; return
    if len(P)==T or C==0:
        print("SURVIVOR",[B[c] for c in P],flush=True); st['surv']+=1; toks.append(99); return
    toks.append(0); st['branch']+=1
    v=(C&-C).bit_length()-1
    visit(P+[v], C&adj[v], KL&kal[v], KR&kar[v], True)
    C2=C&~(1<<v); KL2=KL; KR2=KR
    if C2&lmask[v]==0: KL2&=~(1<<lid[(B[v][0],B[v][1])])
    if C2&rmask[v]==0: KR2&=~(1<<rid[(B[v][4],B[v][5])])
    visit(P, C2, KL2, KR2, False)
if __name__ == '__main__':
    C, KL, KR = (1<<V)-1, (1<<len(keys))-1, (1<<len(rkeys))-1
    if 'F3_PROBE_INCLUDE' in os.environ:
        if OUT:
            raise ValueError("a probe slice is not a root certificate")
        target = int(os.environ['F3_PROBE_INCLUDE'])
        if not 0 <= target < V:
            raise ValueError("probe vertex out of range")
        # Follow exclude edges up to target, then enter its include subtree.
        for i in range(target):
            C ^= 1 << i
            if not C & lmask[i]:
                KL &= ~(1 << ends[i][0])
            if not C & rmask[i]:
                KR &= ~(1 << ends[i][1])
        visit([target], C & adj[target], KL & kal[target], KR & kar[target], True)
    else:
        visit([], C, KL, KR, False)
    print(n,L,H,al,"V",V,dict(st),"maxmult",maxmult[0],flush=True)
    if OUT and not CAP:
        with open(OUT, 'w') as outf:
            json.dump({'n':n,'L':L,'H':H,'s':al,'keys':keys,'toks':toks}, outf)

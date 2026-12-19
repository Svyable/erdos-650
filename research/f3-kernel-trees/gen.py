import os, sys, itertools, json, numpy as np
from fractions import Fraction
from math import lcm, gcd
from scipy.optimize import linprog
from collections import Counter
sys.setrecursionlimit(100000)
n,L,H,al = map(int, sys.argv[1:5]); s=al
T = n if al else n+1
OUT = sys.argv[5] if len(sys.argv)>5 else None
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
CACHE_PRIMAL = os.getenv('F3_CACHE_PRIMAL') == '1'
def fits_primal(rows, witness):
    ys, den = witness
    for _, row, c, eq in rows:
        slack = sum(ys[k]*v for k,v in row.items()) - den*c
        if (slack != 0 if eq else slack < 0):
            return False
    return True

def farkas(R, previous):
    if CACHE_PRIMAL and previous is not None and fits_primal(R, previous):
        st['primal_reuse'] += 1
        return None, previous
    st['primal_lp'] += 1
    # primal feasibility first
    Aub=[];bub=[];Aeq=[];beq=[]
    for kind,d,c,eq in R:
        if eq: Aeq.append(vec(d)); beq.append(c)
        else: Aub.append(-vec(d)); bub.append(-c)
    res=linprog(np.zeros(NV),A_ub=np.array(Aub),b_ub=np.array(bub),A_eq=np.array(Aeq) if Aeq else None,b_eq=np.array(beq) if beq else None,bounds=[(None,None)]*NV,method='highs')
    if res.status!=2:
        if CACHE_PRIMAL and res.status==0:
            f=[Fraction(float(x)).limit_denominator(4096) for x in res.x]
            den=lcm(*(x.denominator for x in f))
            witness=([int(x*den) for x in f],den)
            if fits_primal(R,witness):
                return None,witness
        return None, None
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
    return mi,None
def exact_eliminator(rows, history=True):
    """Build reusable exact reduction with the original-row proof history."""
    def accumulate(d, k, delta):
        value = d.get(k, 0) + delta
        if value:
            d[k] = value
        elif k in d:
            del d[k]
    pivots = {}
    for i, row in enumerate(rows):
        v = {k: Fraction(x) for k, x in row.items() if x}
        coeff = {i: Fraction(1)} if history else {}
        while v:
            k = min(v)
            a = v[k]
            if k not in pivots:
                pivots[k] = ({j: x/a for j, x in v.items()},
                             {j: x/a for j, x in coeff.items()})
                break
            pv, pc = pivots[k]
            for j, x in pv.items():
                accumulate(v, j, -a*x)
            for j, x in pc.items():
                accumulate(coeff, j, -a*x)
    def reduce(target, trace=False):
        v = {k: Fraction(x) for k, x in target.items() if x}
        coeff = {}
        for k in sorted(pivots):
            a = v.get(k, 0)
            if not a:
                continue
            pv, pc = pivots[k]
            for j, x in pv.items():
                accumulate(v, j, -a*x)
            if trace:
                for j, x in pc.items():
                    accumulate(coeff, j, a*x)
        return v, coeff

    return reduce


def exact_span(rows, target):
    rest, coeff = exact_eliminator(rows)(target, trace=True)
    if rest:
        return None
    return [coeff.get(i, Fraction(0)) for i in range(len(rows))]


def gapcert_project(R,P):
    """Equal steps have equal shadows in the quotient by packet equalities."""
    E = [(i, d) for i, (_, d, c, eq) in enumerate(R) if eq and c == 0]
    rows = [d for _, d in E]
    reduce = exact_eliminator(rows, history=False)
    steps = []
    fingerprints = {}
    for q, v in enumerate(P):
        i,u = B[v][:2]
        step = {u: 1, i: -1}
        steps.append(step)
        rest, _ = reduce(step)
        sig = tuple(sorted(rest.items()))
        p = fingerprints.get(sig)
        if p is None:
            fingerprints[sig] = q
            continue
        target = dict(steps[p])
        for k,x in step.items():
            add(target,k,-x)
        rest, coeff = exact_eliminator(rows)(target, trace=True)
        if rest:
            raise ArithmeticError("equal step shadows disagree on replay")
        den = lcm(*(f.denominator for f in coeff.values()))
        full = [0]*len(R)
        tot = [0]*NV
        for k,f in coeff.items():
            idx, row = E[k]
            full[idx] = int(den*f)
            for j,c in row.items():
                tot[j] += full[idx]*c
        if tot != [den*target.get(j,0) for j in range(NV)]:
            raise ArithmeticError("step shadow certificate failed reconstruction")
        return (p,q,den,full)
    return None


PROJECT_GAPS = os.getenv('F3_PROJECT_GAPS') == '1'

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
            if not ok:
                mult = exact_span([d for _, d in E], g)
                if mult is None:
                    continue
                den = lcm(*(f.denominator for f in mult))
                mi = [int(f*den) for f in mult]
                tot = [0]*NV
                for (_, d), l in zip(E, mi):
                    for k, v in d.items():
                        tot[k] += l*v
                if tot != [den*g.get(k, 0) for k in range(NV)]:
                    raise ArithmeticError("exact row-span reconstruction failed")
            full=[0]*len(R)
            for (idx,d),l in zip(E,mi): full[idx]=l
            return (p,q,den,full)
    return None
PROJECT_SIGNS = os.getenv('F3_PROJECT_SIGNS') == '1'
def signcert_project(R):
    """Drop a branch when nonnegative constraint shadows cancel with positive RHS."""
    E = [(i, d) for i, (_, d, c, eq) in enumerate(R) if eq and c == 0]
    rows = [d for _, d in E]
    reduce = exact_eliminator(rows, history=False)
    seen = {}
    for i, (_, row, c, eq) in enumerate(R):
        if eq:
            continue
        v, _ = reduce(row)
        if not v:
            if c <= 0:
                continue
            weights = {i: Fraction(1)}
        else:
            scale = abs(v[min(v)])
            sig = tuple(sorted((k, x/scale) for k,x in v.items()))
            opposed = tuple((k,-x) for k,x in sig)
            prior = seen.get(opposed)
            if prior is None or c/scale + prior[2] <= 0:
                old = seen.get(sig)
                if old is None or c/scale > old[2]:
                    seen[sig] = (i, scale, c/scale)
                continue
            j, other, _ = prior
            weights = {i: 1/scale, j: 1/other}
        target = {}
        for j,w in weights.items():
            for k,x in R[j][1].items():
                add(target,k,w*x)
        rest, eqweights = exact_eliminator(rows)(target, trace=True)
        if rest:
            raise ArithmeticError("opposite shadows disagree on replay")
        for j,w in eqweights.items():
            weights[E[j][0]] = -w
        den = lcm(*(w.denominator for w in weights.values()))
        full = [int(den*weights.get(j, 0)) for j in range(len(R))]
        if not check_farkas(R,full):
            raise ArithmeticError("opposite shadow certificate failed reconstruction")
        return full
    return None


FK={'F0':0,'F3':1,'FL1':2,'FL2':3,'FH1':4,'FH2':5,'FA1':6,'FA2':7}
BK={'B0':0,'B1':1,'E1':2,'E2':3,'E3':4,'X1':5,'X2':6,'X3':7,'X4':8}
def rid_of(kind,lp):
    if isinstance(kind,str): return FK[kind]
    if kind[0]=='Finc': return 8+kind[1]
    return 64+16*(lp-1-kind[1])+BK[kind[0]]
def zig(l): return 2*l if l>=0 else -2*l-1
st=Counter(); toks=[]; maxmult=[0]
# symmetric compatibility, the colouring order (by degree), and key masks
sadj=[0]*V
for x in range(V):
    for y in range(x):
        if compat(B[x], B[y]):
            sadj[x] |= 1 << y
            sadj[y] |= 1 << x
# Experimental export heuristic only: Lean verifies every discharged leaf.
FREEZE = os.environ.get("F3_FREEZE_COLOUR") == "1"
ORD=sorted(range(V), key=(lambda x: (B[x][0],B[x][5],B[x][1],B[x][4],B[x][2]))
           if FREEZE else (lambda x: -sadj[x].bit_count()))
ORDER_POS = {v: j for j,v in enumerate(ORD)}
LKM=[0]*len(keys); RKM=[0]*len(rkeys)
for x in range(V): LKM[lid[(B[x][0],B[x][1])]]|=1<<x; RKM[rid[(B[x][4],B[x][5])]]|=1<<x
def minimum_key_cover(rows):
    """Minimum vertex cover of a small bipartite graph (integer bit rows)."""
    owner = {}
    def augment(l, seen):
        m = rows[l]
        while m:
            bit = m & -m
            m ^= bit
            r = bit.bit_length() - 1
            if r in seen:
                continue
            seen.add(r)
            if r not in owner or augment(owner[r], seen):
                owner[r] = l
                return True
        return False

    for l, m in enumerate(rows):
        if m:
            augment(l, set())
    reached_r = 0
    matched_l = set(owner.values())
    reached_l = {l for l, m in enumerate(rows) if m and l not in matched_l}
    stack = list(reached_l)
    while stack:
        m = rows[stack.pop()] & ~reached_r
        reached_r |= m
        while m:
            bit = m & -m
            m ^= bit
            l = owner.get(bit.bit_length() - 1)
            if l is not None and l not in reached_l:
                reached_l.add(l)
                stack.append(l)
    return [l for l, m in enumerate(rows) if m and l not in reached_l], reached_r


HALL_CUT = os.environ.get("F3_KEY_COVER") == "1"
def key_cover_colour(C, KL, KR, need):
    # Skip expensive matching when the active key sets dwarf the target.
    if min(len(KL), len(KR)) > 2 * need:
        return None
    rows = [0] * len(LKM)
    for l in KL:
        live = C & LKM[l]
        rows[l] = sum(1 << r for r in KR if live & RKM[r])
    left, right = minimum_key_cover(rows)
    if len(left) + right.bit_count() >= need:
        return None
    groups = []
    for m in [LKM[l] for l in left] + [RKM[r] for r in KR if right >> r & 1]:
        m &= C
        C ^= m
        group = []
        while m:
            bit = m & -m
            m ^= bit
            group.append(bit.bit_length() - 1)
        if group:
            groups.append(group)
    if C:
        raise ArithmeticError("key cover missed a live candidate")
    return groups

def colour(C):
    """Greedy colouring of the live candidates in degree order: independent classes."""
    nb=[]; mem=[]
    if C.bit_count()*4 <= V:
        candidates = []
        bits = C
        while bits:
            b = bits & -bits
            bits ^= b
            candidates.append(b.bit_length() - 1)
        live = sorted(candidates, key=ORDER_POS.__getitem__)
    else:
        live = (v for v in ORD if C >> v & 1)
    for v in live:
        for i in range(len(nb)):
            if not nb[i]>>v&1: nb[i]|=sadj[v]; mem[i].append(v); break
        else: nb.append(sadj[v]); mem.append([v])
    return mem
COLOUR_FIRST = os.getenv("F3_COLOUR_FIRST") == "1"
COLOUR_FIRST_MAX_VERTICES = int(os.getenv("F3_COLOUR_FIRST_MAX_VERTICES", "0"))
if COLOUR_FIRST_MAX_VERTICES < 0:
    raise ValueError("F3_COLOUR_FIRST_MAX_VERTICES must be nonnegative")
CACHE_CORE = os.getenv('F3_CACHE_CORE') == '1'
cores = {}
# A checked infeasible core with one absent vertex makes that vertex impossible.
PAIR_DOMINO = os.getenv("F3_PAIR_DOMINO", "0") == "1"
UNIT_CORE = int(os.getenv("F3_UNIT_CORE", "0"))
if UNIT_CORE < 0:
    raise ValueError("F3_UNIT_CORE must be nonnegative")
TIGHT_BRANCH = os.getenv("F3_TIGHT_BRANCH") == "1"

def unit_core(P, C):
    if not P or not C:
        return None
    chosen = set(P)
    tried = set()
    for anchor in P:
        for support, witness in reversed(cores.get(anchor, ())):
            key = tuple(witness)
            if key in tried:
                continue
            tried.add(key)
            missing = support - chosen
            if len(missing) != 1:
                continue
            v = next(iter(missing))
            if not (C >> v & 1):
                continue
            branch = P + [v]
            rows = rows_of(branch)
            weights = dict(witness)
            full = [weights.get(global_kind(r[0], branch), 0) for r in rows]
            if not check_farkas(rows, full):
                raise ArithmeticError("unit-core witness did not replay")
            return v, rows, full
    return None

def global_kind(kind,P):
    if isinstance(kind,tuple) and kind[0] != 'Finc':
        return (kind[0], P[kind[1]])
    return kind

def core_probe(R,P):
    for support, witness in cores.get(P[-1], ()):
        if support <= set(P):
            weights=dict(witness)
            full=[weights.get(global_kind(r[0],P),0) for r in R]
            if check_farkas(R,full):
                return full
    return None

def core_store(R,P,f):
    witness=[(global_kind(r[0],P), l) for r,l in zip(R,f) if l]
    support={k[1] for k,l in witness if isinstance(k,tuple) and k[0]!='Finc'}
    if support:
        for v in support:
            bucket=cores.setdefault(v,[])
            if len(bucket)==24:
                bucket.pop(0)
            bucket.append((support,witness))

def pair_domino_probe(R,P):
    # Only pairs touching the newly selected block can be new at this node.
    # Recover E3_A-E1_A = x[j]-2*x[t]+x[u_A] and
    # E2_B+E3_B-E1_B = x[j]-2*x[t]+x[i_B].
    last = len(P) - 1
    for q in range(last):
        for a,b in ((q,last),(last,q)):
            A, D = B[P[a]], B[P[b]]
            if not (A[4] == A[2] == D[2] == D[3] and A[5] == D[5]):
                continue
            left, right = D[0], A[1]
            if left == right:
                continue
            d = 1 if left < right else -1
            weights = {("E1",a): d, ("E3",a): -d, ("E1",b): -d,
                       ("E2",b): d, ("E3",b): d}
            weights.update({("Finc",k): 1 for k in range(min(left,right),max(left,right))})
            witness = [weights.get(row[0], 0) for row in R]
            if not check_farkas(R,witness):
                raise ArithmeticError("pair-domino witness did not replay")
            return witness
    return None

def visit(P,C,fresh,frozen=None,previous=None):
    st['nodes']+=1
    KL=[b for b in range(len(keys)) if C&LKM[b]]; KR=[b for b in range(len(rkeys)) if C&RKM[b]]
    if len(P)+len(KL)<T: toks.extend([1,len(KL)]+[keys[b][0]*64+keys[b][1] for b in KL]); st['count']+=1; return
    if len(P)+len(KR)<T: toks.extend([2,len(KR)]+[rkeys[b][0]*64+rkeys[b][1] for b in KR]); st['count']+=1; return
    if HALL_CUT and C and len(P)<T:
        key_cls = key_cover_colour(C, KL, KR, T-len(P))
        if key_cls is not None:
            toks.extend([7,len(key_cls)]+[z for cl in key_cls for z in [len(cl)]+cl])
            st['keycover']+=1
            return
    cls = frozen
    if COLOUR_FIRST and C:
        cls = colour(C) if cls is None else cls
        compact = not COLOUR_FIRST_MAX_VERTICES or C.bit_count() <= COLOUR_FIRST_MAX_VERTICES
        if compact and len(P)+len(cls)<T:
            toks.extend([7,len(cls)]+[z for cl in cls for z in [len(cl)]+cl]); st['colour']+=1; return
    if fresh and len(P)>=2:
        R=rows_of(P)
        f=core_probe(R,P) if CACHE_CORE else None
        if f is not None:
            st['core_reuse'] += 1
        elif PAIR_DOMINO and (f := pair_domino_probe(R,P)) is not None:
            st['pair_domino'] += 1
            if CACHE_CORE:
                core_store(R,P,f)
        else:
            f=signcert_project(R) if PROJECT_SIGNS else None
            if f is not None:
                st['sign_short_circuit'] += 1
            else:
                f,previous=farkas(R,previous)
            if CACHE_CORE and f is not None:
                core_store(R,P,f)
        if f is not None:
            tl=[(rid_of(R[k][0],len(P)),f[k]) for k in range(len(R)) if f[k]]; toks.extend([3,len(tl)]+[z for r,l in tl for z in (r,zig(l))])
            maxmult[0]=max(maxmult[0],max(abs(z) for z in f)); st['farkas']+=1; return
        g=(gapcert_project if PROJECT_GAPS else gapcert)(R,P)
        if g is not None:
            p,q,den,full=g
            tl=[(rid_of(R[k][0],len(P)),full[k]) for k in range(len(R)) if full[k]]; toks.extend([4,len(P)-1-p,len(P)-1-q,den,len(tl)]+[z for r,l in tl for z in (r,zig(l))])
            maxmult[0]=max(maxmult[0],den,max(abs(z) for z in full)); st['gap']+=1; return
    if C==0:
        if len(P)<T: toks.append(6); st['empty']+=1; return
        print("SURVIVOR",[B[c] for c in P],flush=True); st['surv']+=1; toks.append(99); return
    cls=colour(C) if cls is None else cls
    if len(P)+len(cls)<T:
        toks.extend([7,len(cls)]+[z for cl in cls for z in [len(cl)]+cl]); st['colour']+=1; return
    if len(P)==T:
        print("SURVIVOR",[B[c] for c in P],flush=True); st['surv']+=1; toks.append(99); return
    if UNIT_CORE and CACHE_CORE and len(P) >= UNIT_CORE:
        unit = unit_core(P, C)
        if unit is not None:
            v, R, f = unit
            # Use only the ordinary branch and Farkas opcodes. Lean checks both.
            tl = [(rid_of(r[0], len(P) + 1), w) for r, w in zip(R, f) if w]
            toks.extend([0,v,3,len(tl)] + [z for r,w in tl for z in (r,zig(w))])
            maxmult[0] = max(maxmult[0], max(abs(z) for z in f))
            st['branch'] += 1
            st['nodes'] += 1
            st['farkas'] += 1
            st['unit_core'] += 1
            next_cls = None
            if FREEZE:
                next_cls = [[x for x in cl if x != v] for cl in cls]
                next_cls = [cl for cl in next_cls if cl]
            visit(P, C & ~(1 << v), False, next_cls, previous)
            return
    # branch on the last vertex of the last colour class: with it, then without it
    v=cls[-1][-1]
    if TIGHT_BRANCH:
        need = T - len(P)
        mandatory = ([C & LKM[l] for l in KL] if len(KL) == need else [])
        mandatory += ([C & RKM[r] for r in KR] if len(KR) == need else [])
        if mandatory:
            mask = min(mandatory, key=int.bit_count)
            v = min((x for cl in cls for x in cl if (mask >> x) & 1),
                    key=lambda x: ((C & sadj[x]).bit_count(), x))
            st['tight_branch'] += 1
    toks.extend([0,v]); st['branch']+=1
    visit(P+[v], C&sadj[v], True, previous=previous)
    if FREEZE:
        # Excluding one vertex preserves validity of this colouring.
        if v == cls[-1][-1]:
            tail = cls[-1][:-1]
            rest = cls[:-1] + ([tail] if tail else [])
        else:
            rest = [[x for x in cl if x != v] for cl in cls]
            rest = [cl for cl in rest if cl]
        visit(P, C&~(1<<v), False, rest, previous)
    else:
        visit(P, C&~(1<<v), False, previous=previous)
visit([], (1<<V)-1, False)
print(n,L,H,al,"V",V,dict(st),"maxmult",maxmult[0],flush=True)
if OUT:
    json.dump({'n':n,'L':L,'H':H,'s':al,'keys':keys,'toks':toks},open(OUT,'w'))


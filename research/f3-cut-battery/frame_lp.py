"""Anchored frame LP for a family of rank blocks: equalities (APs, block steps, strict anchors)
plus the Frame/Realizes inequalities: 0<x0, x_{n-1}<3N, x_{L-1}<=N<x_L, x_{H-1}<=2N<x_H, increasing,
0<step<=N (strict: <N), and N=1 by scale.  Fourier-Motzkin with strict flags, exact Fractions."""
import sys
from fractions import Fraction as F
def rref(rows,nv):
    rows=[r[:] for r in rows]; piv=[]; ri=0
    for c in range(nv):
        p=next((i for i in range(ri,len(rows)) if rows[i][c]!=0),None)
        if p is None: continue
        rows[ri],rows[p]=rows[p],rows[ri]
        pv=rows[ri][c]; rows[ri]=[v/pv for v in rows[ri]]
        for i in range(len(rows)):
            if i!=ri and rows[i][c]!=0:
                f=rows[i][c]; rows[i]=[a-f*b for a,b in zip(rows[i],rows[ri])]
        piv.append(c); ri+=1
    return rows[:ri],piv
def fm(ineqs,nvar):
    # ineqs: (coef list len nvar, const, strict) meaning coef.x + const > 0 (strict) or >= 0
    for v in range(nvar):
        pos=[q for q in ineqs if q[0][v]>0]; neg=[q for q in ineqs if q[0][v]<0]; zer=[q for q in ineqs if q[0][v]==0]
        new=list(zer)
        for p in pos:
            for q in neg:
                a=p[0][v]; b=-q[0][v]
                co=[b*x+a*y for x,y in zip(p[0],q[0])]; cst=b*p[1]+a*q[1]
                new.append((co,cst,p[2] or q[2]))
        ineqs=new
        if len(ineqs)>20000: return None
    for co,cst,st in ineqs:
        if st and not cst>0: return False
        if not st and not cst>=0: return False
    return True
def check(n,L,H,al,blocks):
    nv=n+1; X=n
    def vec(*pairs):
        v=[F(0)]*nv
        for k,c in pairs: v[k]+=c
        return v
    eqs=[]
    for a,b in blocks:
        for (i,t,j) in (a,b): eqs.append(vec((t,2),(i,-1),(j,-1)))
        eqs.append(vec((a[1],1),(a[0],-1),(b[2],-1),(b[1],1)))
    if al: eqs.append(vec((L-1,1),(X,-1))); eqs.append(vec((H-1,1),(X,-2)))
    eqs.append(vec((X,1)))  # placeholder for N=1 handled as constant below
    eqs.pop()
    R,piv=rref(eqs,nv)
    free=[c for c in range(nv) if c not in piv and c!=X]
    # x_c = sum_f e[c][f] x_f + e[c][X]*N ; set N=1
    def expr(c):
        if c==X: return [F(0)]*len(free), F(1)
        if c in free:
            v=[F(0)]*len(free); v[free.index(c)]=F(1); return v,F(0)
        r=R[piv.index(c)]
        if r[X]!=0 and X in piv: pass
        return [-r[f] for f in free], (-r[X] if X not in piv else None)
    if X in piv: return 'N_forced_zero'
    def lin(*terms):  # sum of coef*x_c
        co=[F(0)]*len(free); cst=F(0)
        for c,k in terms:
            e,s=expr(c); co=[a+k*b for a,b in zip(co,e)]; cst+=k*s
        return co,cst
    ineqs=[]
    def gt(*terms,strict=True):
        co,cst=lin(*terms); ineqs.append((co,cst,strict))
    gt((0,1))                       # x0 > 0
    gt((X,3),(n-1,-1))               # 3N - x_{n-1} > 0
    gt((X,1),(L-1,-1),strict=False); gt((L,1),(X,-1))
    gt((X,2),(H-1,-1),strict=False); gt((H,1),(X,-2))
    for i in range(n-1): gt((i+1,1),(i,-1))
    for a,b in blocks:
        gt((a[1],1),(a[0],-1))       # step > 0
        gt((X,1),(a[1],-1),(a[0],1),strict=bool(al))   # step <= N (strict: < N)
    r=fm(ineqs,len(free))
    return {True:'feasible',False:'INFEASIBLE',None:'too_big'}[r], len(free)
if __name__=='__main__':
    for line in open(sys.argv[1]):
        if not line.startswith('SURV'): continue
        t=line.split(); n,L,H,al=map(int,t[1:5]); aps=[tuple(map(int,s.split(','))) for s in t[6:]]
        blocks=[(aps[2*i],aps[2*i+1]) for i in range(len(aps)//2)]
        print(n,L,H,al,check(n,L,H,al,blocks))

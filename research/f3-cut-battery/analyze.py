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
for line in open(sys.argv[1]):
    if not line.startswith("SURV"): continue
    t=line.split(); n,L,H,al=map(int,t[1:5]); aps=[tuple(map(int,s.split(','))) for s in t[6:]]
    blocks=[(aps[2*i],aps[2*i+1]) for i in range(len(aps)//2)]
    nv=n+1; X=n  # x_0..x_{n-1}, X=N
    eqs=[]
    def vec(*pairs):
        v=[F(0)]*nv
        for k,c in pairs: v[k]+=c
        return v
    for a,b in blocks:
        for (i,t_,j) in (a,b): eqs.append(vec((t_,2),(i,-1),(j,-1)))
        eqs.append(vec((a[1],1),(a[0],-1),(b[2],-1),(b[1],1)))
    if al and "--noanchor" not in sys.argv: eqs.append(vec((L-1,1),(X,-1))); eqs.append(vec((H-1,1),(X,-2)))
    R,piv=rref(eqs,nv)
    free=[c for c in range(nv) if c not in piv]
    # express each x as combination of free vars
    expr={}
    for c in range(nv):
        if c in free: expr[c]={c:F(1)}
        else:
            r=R[piv.index(c)]; expr[c]={f:-r[f] for f in free if r[f]!=0}
    def sub(p,q):
        d=dict(expr[p]); 
        for k,v in expr[q].items(): d[k]=d.get(k,0)-v
        return {k:v for k,v in d.items() if v!=0}
    print('profile',n,L,H,al,'free vars',[('x%d'%f if f<n else 'N') for f in free])
    steps=[]
    for k,(a,b) in enumerate(blocks):
        s=sub(a[1],a[0]); steps.append(s)
        pts=sorted(set(a)|set(b))
        print(' row',k,'pts',pts,'step',{('x%d'%f if f<n else 'N'):str(v) for f,v in s.items()})
    print(' N =',expr[X])

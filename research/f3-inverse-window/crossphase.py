"""Strengthened external QF_LRA attacks. No kernel UNSAT claim.
Use the original full_menu.py and strengthen.py at PR59 source head
e4cfa9bc29e803046b47977f9c5208c4d93d0d3e (research/f3-first-failure).
Set BASE_DIR to that directory.
"""
import os,sys,re,time,itertools
from math import gcd
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0,os.environ.get("BASE_DIR","research/f3-first-failure"))
from strengthen import problem
from full_menu import run
CASES=[((16,4,6,5,0),0,0),((16,5,5,5,0),0,0),((16,4,7,4,0),0,0),((16,4,7,4,0),0,1),((16,4,8,3,1),1,1),((16,5,6,4,1),1,1)]
def extend(s,lines):return s.replace('(check-sat)','\n'.join(lines)+'\n(check-sat)')
def rows(s):return [(int(a),int(b)) for a,b in re.findall(r'\(declare-const p(\d+)_(\d+) Bool\)',s)]
def gap(e):return f'(- z{e[1]} z{e[0]})'
def p(e):return f'p{e[0]}_{e[1]}'
def OR(xs):return '(or '+' '.join(xs)+')' if xs else 'false'
def atleast(n,xs):return f'((_ at-least {n}) '+' '.join(xs)+')' if len(xs)>=n else 'false'
def endpoint(s,q):
    # Global reduction, not a claim that a slide preserves the band profile.
    g=q-1;terms=[]
    for i,j in rows(s):
        a=gap((i,j))
        ends=[f'(= z{i} (* {h} {a}))' for h in range(1,i+2)]
        ends += [f'(= 3 (+ z{i} (* {h} {a})))' for h in range(2,g-i+1)]
        terms.append(f'(and {p((i,j))} {OR(ends)})')
    return extend(s,['(assert '+OR(terms)+')'])
def ratio(s,bound=3):
    es=rows(s);lines=[]
    for e,f in itertools.combinations(es,2):
        if e[0]==f[0]:continue
        a,b=gap(e),gap(f);u,v=f'z{e[0]}',f'z{f[0]}'
        for P in range(1,bound+1):
            for Q in range(1,bound+1):
                if P==Q or gcd(P,Q)!=1:continue
                ks=range(-P+1,0) if e[0]<f[0] else range(1,Q)
                rhs=OR([f'(= (* {P} (- {u} {v})) (* {k} {a}))' if k>=0 else f'(= (* {P} (- {u} {v})) (* (- {-k}) {a}))' for k in ks])
                lines.append(f'(assert (=> (and {p(e)} {p(f)} (= (* {Q} {a}) (* {P} {b}))) {rhs}))')
    return extend(s,lines)
def prefix(s,q,missing=3):
    es=rows(s);own={}
    for a,b,t in re.findall(r'\(declare-const o(\d+)_(\d+)_(\d+) Bool\)',s):
        own[int(a),int(b),int(t)]=f'o{a}_{b}_{t}'
    zz=['0']+[f'z{i}' for i in range(q-1)]+['3'];lines=[]
    for i in range(q):
        for k in range(i+1,q+1):
            if (i,k)==(0,q) or k-i-1<q-missing:continue
            d=f'(- {zz[k]} {zz[i]})'
            eligible={e:f'(and {p(e)} (<= (* 3 {gap(e)}) {d}))' for e in es}
            marks=[OR([f'(and {eligible[e]} {own[e[0],e[1],t]})' for e in es if (e[0],e[1],t) in own]) for t in range(i,k-1)]
            for j in range(q-missing,q):
                lines.append(f'(assert (=> {atleast(j,list(eligible.values()))} {atleast(j,marks)}))')
    return extend(s,lines)
def job(arg):
    c,mode,to=arg;q=c[0][0]
    s=problem(c[0],to,use_coupled='c' in mode,span='top',flags=c[1:])
    if 'e' in mode:s=endpoint(s,q)
    if 'd' in mode:s=extend(s,[f'(assert (=> {p(e)} (>= (* {q-4} {gap(e)}) 3)))' for e in rows(s)])
    if 'r' in mode:s=ratio(s)
    if 'p' in mode:s=prefix(s,q)
    t=time.monotonic();a=run(s).strip()
    return c,mode,a,round(time.monotonic()-t,2)
if __name__=='__main__':
    mode=sys.argv[1] if len(sys.argv)>1 else 'erp';to=int(sys.argv[2]) if len(sys.argv)>2 else 6500
    with ProcessPoolExecutor(max_workers=5) as ex:
        for result in ex.map(job,[(c,mode,to) for c in CASES]):print(result,flush=True)

"""External exact-arithmetic SMT attacks, conditional on first-failure minimality.

Usage:
  python strengthen.py 16 5 5 5 0 --flags 0 0 --top --coupled --timeout 30000
  python strengthen.py --control
A solver UNSAT result is not an independently kernel-checked certificate.
The base formula is copied unchanged from PR #51. Requires libz3.so.4.
"""
import argparse,itertools,re,time
from full_menu import smt as base, run

def extend(s,lines):
    return s.replace('(check-sat)','\n'.join(lines)+'\n(check-sat)')

def edges(s):
    return [(int(a),int(b)) for a,b in re.findall(r'\(declare-const p(\d+)_(\d+) Bool\)',s)]

def gap(e):
    a,b=e
    return f'(- z{b} z{a})'

def p(e):
    return f'p{e[0]}_{e[1]}'

def OR(xs):
    return '(or '+' '.join(xs)+')' if xs else 'false'

def at(k,xs):
    return f'((_ at-least {k}) '+ ' '.join(xs)+')' if len(xs)>=k else 'false'

def atm(k,xs):
    return f'((_ at-most {k}) '+' '.join(xs)+')' if len(xs)>k else 'true'

def coupled(s,q,l,m,r,A):
    es=edges(s)
    if A:es.remove((l-1,l+m-1))
    fs=list(itertools.product(range(l,l+m),range(l+m,l+m+r)))
    def b(f):return f'b{f[0]}_{f[1]}'
    lines=[]
    def ass(x):lines.append('(assert '+x+')')
    for f in fs:
        lines.append(f'(declare-const {b(f)} Bool)')
        ass(f'(=> {b(f)} (<= {gap(f)} 1))')
    ass(at(q-A,[b(f) for f in fs]));ass(atm(q-A,[b(f) for f in fs]))
    for f,h in itertools.combinations(fs,2):
        if f[0]!=h[0] and f[1]!=h[1]:
            ass(f'(=> (and {b(f)} {b(h)}) (not (= {gap(f)} {gap(h)})))')
    def cond(e,f):
        if e[1]>f[0]:return None
        ks=range(1,f[0]-e[1]+1) if f[0]>e[1] else [0]
        disp=OR([f'(= (- z{f[0]} z{e[1]}) (* {k} {gap(e)}))' for k in ks])
        return f'(and (= {gap(e)} {gap(f)}) {disp})'
    for e in es:
        ass(f'(=> {p(e)} {OR([f"(and {b(f)} {cond(e,f)})" for f in fs if cond(e,f) is not None])})')
    for f in fs:
        ass(f'(=> {b(f)} {OR([f"(and {p(e)} {cond(e,f)})" for e in es if cond(e,f) is not None])})')
    return extend(s,lines)

def dual(s,g,degree=2):
    rows={}
    for a,b,t in re.findall(r'\(declare-const o(\d+)_(\d+)_(\d+) Bool\)',s):
        rows.setdefault((a,b),{})[int(t)]=f'o{a}_{b}_{t}'
    lines=[]
    for k in range(2,degree+1):
        for T in itertools.combinations(range(g),k):
            terms=[]
            for row in rows.values():
                xs=[row[t] for t in T if t in row]
                if xs:terms.append(xs[0] if len(xs)==1 else OR(xs))
            lines.append('(assert '+at(k+1,terms)+')')
    return extend(s,lines)

def anchor(s,half=False):
    terms=[]
    for a,b in edges(s):
        ph=f' (<= z{a} (/ 1 2))' if half else ''
        terms.append(f'(and p{a}_{b} (= (- z{b} z{a}) 1){ph})')
    return extend(s,['(assert '+OR(terms)+')'])

def sliding(s,q,js):
    z=['0']+[f'z{i}' for i in range(q-1)]+['3']
    es=edges(s);lines=[]
    for j in js:
        for i in range(q-j+1):
            span=f'(- {z[i+j]} {z[i]})'
            terms=[f'(and {p(e)} (<= (* 3 {gap(e)}) {span}))' for e in es]
            lines.append('(assert '+atm(j-1,terms)+')')
    return extend(s,lines)

def reverse(profile,e,f):
    q,l,m,r,A=profile
    return (q,r+f,m-f+e,l-e,A),f,e

def boundary(s,profile,e,f):
    q,l,m,r,A=profile
    return extend(s,[f'(assert ({"=" if e else "<"} z{l-1} 1))',
                     f'(assert ({"=" if f else "<"} z{l+m-1} 2))'])

def problem(profile,timeout,use_coupled=False,use_dual=False,use_anchor=True,
            span=None,flags=None):
    q,l,m,r,A=profile
    s=base(*profile,timeout)
    if use_coupled:s=coupled(s,*profile)
    if use_dual:s=dual(s,q-1,2)
    if use_anchor:s=anchor(s)
    if span is not None:s=sliding(s,q,range(q-3,q) if span=='top' else range(2,q))
    if flags is not None:
        e,f=flags
        s=boundary(s,profile,e,f)
        if not A and (profile,e,f)==reverse(profile,e,f):
            s=anchor(s,True)
    return s

def control():
    s=problem((17,6,4,6,0),12000,use_dual=True,span='all')
    marks=[900,1080,1110,1140,1320,1350,2696,2711,2801,2816,4072,4252,4282,4312,4492,4522]
    return run(extend(s,[f'(assert (= z{i} (/ {v} 1811)))' for i,v in enumerate(marks)])).strip()

def main():
    pa=argparse.ArgumentParser(__doc__)
    pa.add_argument('profile',nargs='*',type=int)
    pa.add_argument('--timeout',type=int,default=12000)
    pa.add_argument('--coupled',action='store_true')
    pa.add_argument('--dual',action='store_true')
    pa.add_argument('--no-anchor',action='store_true')
    pa.add_argument('--top',action='store_true')
    pa.add_argument('--all',action='store_true')
    pa.add_argument('--flags',nargs=2,type=int)
    pa.add_argument('--control',action='store_true')
    pa.add_argument('--emit')
    args=pa.parse_args()
    if args.control:
        ans=control();print('LEMM17_CONTROL',ans)
        if ans!='sat':raise SystemExit(1)
        return
    if len(args.profile)!=5:pa.error('expected q,l,m,r,aligned')
    profile=tuple(args.profile)
    s=problem(profile,args.timeout,args.coupled,args.dual,not args.no_anchor,
              'all' if args.all else 'top' if args.top else None,args.flags)
    if args.emit:
        from pathlib import Path
        Path(args.emit).write_text(s)
    t=time.monotonic();ans=run(s).strip()
    print(profile,ans,round(time.monotonic()-t,2))
    if ans=='sat':print(run(s+'(get-model)\n'))
if __name__=='__main__':main()

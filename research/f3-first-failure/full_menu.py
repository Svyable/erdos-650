"""Coordinate-unbounded QF_LRA search; external SMT result, not a Lean proof.

Requires Python 3 and libz3.so.4. All selected first-cut gaps own their
entire consecutive progression. The index bounds use strictly ordered marks.
For proof generation, use --proof; do not confuse a Z3 proof with a kernel receipt.
"""
import ctypes as C
import sys,itertools,time
from pathlib import Path

def smt(q,l,m,r,aligned,timeout=12000):
    g=l+m+r
    if g!=q-1 or min(l,m,r)<=0:
        raise ValueError("expected a minimal deficient q/(q-1) profile")
    def add(*s): return '(+ '+' '.join(s)+')'
    def mul(k,s): return f'(* {k} {s})' if k>=0 else f'(* (- {-k}) {s})'
    def sub(a,b):return f'(- {a} {b})'
    def eq(a,b):return f'(= {a} {b})'
    def OR(xs):return '(or '+' '.join(xs)+')' if xs else 'false'
    def AND(xs):return '(and '+' '.join(xs)+')' if xs else 'true'
    def atleast(k,xs):return f'((_ at-least {k}) '+ ' '.join(xs)+')' if len(xs)>=k else 'false'
    def atmost(k,xs):return f'((_ at-most {k}) '+ ' '.join(xs)+')' if len(xs)>k else 'true'
    z=[f'z{i}' for i in range(g)]
    S=[f'(set-option :timeout {timeout})','(set-logic QF_LRA)']
    def A(s): S.append('(assert '+s+')')
    for x in z:S.append(f'(declare-const {x} Real)')
    A(f'(> {z[0]} 0)'); A(f'(< {z[-1]} 3)')
    for a,b in zip(z,z[1:]):A(f'(< {a} {b})')
    A(f'(<= {z[l-1]} 1)'); A(f'(> {z[l]} 1)')
    A(f'(<= {z[l+m-1]} 2)'); A(f'(> {z[l+m]} 2)')
    if aligned:
        A(eq(z[l-1],'1')); A(eq(z[l+m-1],'2'))
    edges=list(itertools.product(range(l),range(l,l+m)))
    p={e:f'p{e[0]}_{e[1]}' for e in edges}
    gaps={e:sub(z[e[1]],z[e[0]]) for e in edges}
    for v in p.values():S.append(f'(declare-const {v} Bool)')
    A(atleast(q,list(p.values())));A(atmost(q,list(p.values())))
    if aligned:A(p[l-1,l+m-1])
    for e,f in itertools.combinations(edges,2):
        if e[0]==f[0] or e[1]==f[1]:continue
        A(f'(=> (and {p[e]} {p[f]}) (not {eq(gaps[e],gaps[f])}))')
    own=[[] for _ in z]
    for i,j in edges:
        e=i,j; a=gaps[e]; P=p[e]; tests=[f'(<= {a} 1)']
        if not aligned:tests.append(f'(or (< {a} 1) (not (= {z[i]} 1)))')
        owns={i:['true'],j:['true']}
        for h in range(-i-1,0):
            point=add(z[i],mul(h,a))
            candidates=[(s,eq(z[s],point)) for s in range(i+h+1)]
            tests.append(OR([f'(<= {point} 0)']+[v for _,v in candidates]))
            for s,v in candidates:owns.setdefault(s,[]).append(v)
        for h in range(2,g-j+2):
            point=add(z[i],mul(h,a))
            candidates=[(s,eq(z[s],point)) for s in range(j+h-1,g)]
            tests.append(OR([f'(>= {point} 3)']+[v for _,v in candidates]))
            for s,v in candidates:owns.setdefault(s,[]).append(v)
        A(f'(=> {P} {AND(tests)})')
        for s,vs in owns.items():
            v=f'o{i}_{j}_{s}'
            S.append(f'(declare-const {v} Bool)');A(eq(v,AND([P,OR(vs)])))
            own[s].append(v)
    for vs in own:A(atleast(2,vs))
    S.append('(check-sat)')
    return '\n'.join(S)+'\n'

def run(s):
    Z=C.CDLL('libz3.so.4')
    Z.Z3_mk_config.restype=C.c_void_p
    Z.Z3_mk_context.argtypes=[C.c_void_p];Z.Z3_mk_context.restype=C.c_void_p
    Z.Z3_del_config.argtypes=[C.c_void_p];Z.Z3_del_context.argtypes=[C.c_void_p]
    Z.Z3_eval_smtlib2_string.argtypes=[C.c_void_p,C.c_char_p];Z.Z3_eval_smtlib2_string.restype=C.c_char_p
    cfg=Z.Z3_mk_config();ctx=Z.Z3_mk_context(cfg);Z.Z3_del_config(cfg)
    ans=Z.Z3_eval_smtlib2_string(ctx,s.encode()).decode();Z.Z3_del_context(ctx)
    return ans

def profiles(q):
    f=lambda m,r,d:sum(min(m,j+d) for j in range(1,r+1))
    for l,m,r in itertools.product(range(1,q),repeat=3):
        if l+m+r==q-1 and min(l*m,m*r)>=q and 2*q<=m*(l+r-1)+1 and min(f(m,r,l*m-q),f(m,l,m*r-q))>=q:
            yield q,l,m,r,0
        # Strict-strip profile, with anchor points then reinserted.
        if l+m+r==q-3 and min(l*m,m*r)>=q-1 and min(f(m,r,l*m-q+2)+2*r-1,f(m,l,m*r-q+2)+2*l-1)>=q-1:
            yield q,l+1,m+1,r,1

def control():
    marks=[900,1080,1110,1140,1320,1350,2696,2711,2801,2816,4072,4252,4282,4312,4492,4522]
    s=smt(17,6,4,6,False,15000)
    cs=''.join(f'(assert (= z{i} (/ {v} 1811)))\n' for i,v in enumerate(marks))
    return run(s.replace('(check-sat)',cs+'(check-sat)')).strip()

if __name__=='__main__':
    if sys.argv[1:] == ['--control']:
        result=control()
        print('LEMM17_CONTROL',result)
        if result!='sat':raise SystemExit(1)
        raise SystemExit(0)
    q,l,m,r,A=map(int,sys.argv[1:6]);timeout=int(sys.argv[6]) if len(sys.argv)>6 else 12000
    s=smt(q,l,m,r,A,timeout)
    name=f'{q}-{l}{m}{r}-{A}';Path(name+'.smt2').write_text(s)
    t=time.monotonic();ans=run(s);print(name,ans.strip(),round(time.monotonic()-t,2),flush=True)
    if ans.strip()=='unsat' and '--proof' in sys.argv:
        proof=run('(set-option :produce-proofs true)\n'+s+'(get-proof)\n')
        Path(name+'.proof.txt').write_text(proof)
    if ans.strip()=='sat':
        print(run(s+'(get-model)\n'),flush=True)

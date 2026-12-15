"""Symmetrized two-cut full-menu rank encoding for first-failure q<=17.

External QF_LRA relaxation: UNSAT excludes a first-failure window in the
given profile/flags only modulo the written validity argument in README.md;
it is not a Lean certificate. SAT need not lift to an arithmetic window.
Requires libz3.so.4 for the default runner (native at-least/at-most).
Examples:
  python3 scan.py --control
  python3 scan.py 16 5 5 5 0 --flags 0 0 --timeout 90000
  python3 scan.py 15 3 9 2 0 --timeout 180000
"""
import ctypes as C, sys, itertools, time

def smt(q,l,m,r,aligned,timeout=60000,extra="",flags=None,dual_degree=2,sliding=True,anchor=True,band=True,anchor_edge=None,seed=None,tactic=None,mixed=True,pb='native'):
    g=l+m+r
    if g!=q-1 or min(l,m,r)<=0: raise ValueError('expected deficient profile l+m+r=q-1, bands positive')
    def add(*s): return '(+ '+' '.join(s)+')'
    def mul(k,s): return f'(* {k} {s})' if k>=0 else f'(* (- {-k}) {s})'
    def sub(a,b): return f'(- {a} {b})'
    def eq(a,b): return f'(= {a} {b})'
    def OR(xs): return '(or '+' '.join(xs)+')' if xs else 'false'
    def AND(xs): return '(and '+' '.join(xs)+')' if xs else 'true'
    def atleast(k,xs):
        if len(xs)<k: return 'false'
        if pb=='sum': return f'(>= (+ '+' '.join(f'(ite {x} 1 0)' for x in xs)+f') {k})'
        return f'((_ at-least {k}) '+' '.join(xs)+')'
    def atmost(k,xs):
        if len(xs)<=k: return 'true'
        if pb=='sum': return f'(<= (+ '+' '.join(f'(ite {x} 1 0)' for x in xs)+f') {k})'
        return f'((_ at-most {k}) '+' '.join(xs)+')'
    z=[f'z{i}' for i in range(g)]
    S=[f'(set-option :timeout {timeout})','(set-logic QF_LRA)']
    if extra: S.append(extra)
    if seed is not None: S.append(f'(set-option :smt.random-seed {seed})'); S.append(f'(set-option :sat.random-seed {seed})')
    def A(s): S.append('(assert '+s+')')
    for x in z: S.append(f'(declare-const {x} Real)')
    A(f'(> {z[0]} 0)'); A(f'(< {z[-1]} 3)')
    for a,b in zip(z,z[1:]): A(f'(< {a} {b})')
    A(f'(<= {z[l-1]} 1)'); A(f'(> {z[l]} 1)')
    A(f'(<= {z[l+m-1]} 2)'); A(f'(> {z[l+m]} 2)')
    if aligned:
        A(eq(z[l-1],'1')); A(eq(z[l+m-1],'2'))

    def edge_family(name, edges, anchor_aligned, count=None, regular_forbid=None):
        count=q if count is None else count
        p={e:f'{name}{e[0]}_{e[1]}' for e in edges}
        gaps={e:sub(z[e[1]],z[e[0]]) for e in edges}
        for v in p.values(): S.append(f'(declare-const {v} Bool)')
        A(atleast(count,list(p.values()))); A(atmost(count,list(p.values())))
        if aligned and anchor_aligned in p: A(p[anchor_aligned])
        for e,f in itertools.combinations(edges,2):
            if e[0]==f[0] or e[1]==f[1]: continue
            A(f'(=> (and {p[e]} {p[f]}) (not {eq(gaps[e],gaps[f])}))')
        own=[[] for _ in z]; rows={}
        for i,j in edges:
            e=(i,j); a=gaps[e]; P=p[e]; tests=[f'(<= {a} 1)']
            if not aligned and regular_forbid is not None:
                tests.append(f'(or (< {a} 1) (not (= {z[regular_forbid(i,j)]} {1 if name=="p" else 2})))')
            owns={i:['true'],j:['true']}
            # progression points z_i + h*a, h<0 and h>=2 (h=1 is z_j)
            for h in range(-i-1,0):
                point=add(z[i],mul(h,a))
                cand=[(s,eq(z[s],point)) for s in range(i+h+1)]
                tests.append(OR([f'(<= {point} 0)']+[v for _,v in cand]))
                for s,v in cand: owns.setdefault(s,[]).append(v)
            for h in range(2,g-j+2):
                point=add(z[i],mul(h,a))
                cand=[(s,eq(z[s],point)) for s in range(j+h-1,g)]
                tests.append(OR([f'(>= {point} 3)']+[v for _,v in cand]))
                for s,v in cand: owns.setdefault(s,[]).append(v)
            A(f'(=> {P} {AND(tests)})')
            menu=[]
            for s,vs in owns.items():
                v=f'o{name}{i}_{j}_{s}'
                S.append(f'(declare-const {v} Bool)')
                A(eq(v,AND([P,OR(vs)])))
                own[s].append(v); menu.append(v); rows.setdefault(e,{})[s]=v
            # each label has >=3 marks, except possibly aligned anchor edge (>=2)
            need=2 if (aligned and e==anchor_aligned) else 3
            A(f'(=> {P} {atleast(need,menu)})')
        return p,gaps,own,rows

    pedges=list(itertools.product(range(l),range(l,l+m)))
    tedges=list(itertools.product(range(l,l+m),range(l+m,g)))
    p,pgaps,pown,prows=edge_family('p',pedges,(l-1,l+m-1),regular_forbid=lambda i,j:i)
    # aligned label (marks 1,2 only) has no M->R edge: t-family has q-1 edges
    t,tgaps,town,trows=edge_family('t',tedges,None,count=q-1 if aligned else q,regular_forbid=lambda i,j:i)
    for vs in pown: A(atleast(2,vs))
    for s_,vs in enumerate(town):
        A(atleast(1 if (aligned and s_ in (l-1,l+m-1)) else 2,vs))
    # gap multiset equality: every selected p gap occurs as selected t gap and conversely
    for e in pedges:
        if aligned and e==(l-1,l+m-1): continue
        A(f'(=> {p[e]} {OR([AND([t[f],eq(pgaps[e],tgaps[f])]) for f in tedges])})')
    for f in tedges:
        A(f'(=> {t[f]} {OR([AND([p[e],eq(pgaps[e],tgaps[f])]) for e in pedges])})')
    # owner counts per mark agree between families (same labels)
    # encode via at-least/at-most thresholds k=2..q
    for s in range(g):
        shift=1 if (aligned and s in (l-1,l+m-1)) else 0
        for k in range(2,q+1):
            A(f'(=> {atleast(k,pown[s])} {atleast(k-shift,town[s])})')
            A(f'(=> {atleast(k-shift,town[s])} {atleast(k,pown[s])})')

    if flags is not None:
        e_,f_=flags
        A(f'({"=" if e_ else "<"} {z[l-1]} 1)')
        A(f'({"=" if f_ else "<"} {z[l+m-1]} 2)')
    if anchor and not aligned:
        A(OR([AND([p[e],eq(pgaps[e],'1')]) for e in pedges]))
    if anchor_edge is not None:
        i_,j_,k_=anchor_edge
        A(p[(i_,j_)]); A(eq(pgaps[(i_,j_)],'1'))
        if k_>=0:
            A(eq(z[k_],f'(+ {z[i_]} 2)')); A(t[(j_,k_)])
    if band:
        bands=[range(0,l),range(l,l+m),range(l+m,g)]
        for bi,br in enumerate(bands):
            need=q-(aligned if bi==2 else 0)
            A(atleast(need,[v for s_ in br for v in pown[s_]]))
            for e in pedges:
                if aligned and e==(l-1,l+m-1) and bi==2: continue
                xs=[prows[e][s_] for s_ in br if s_ in prows[e]]
                if xs: A(f'(=> {p[e]} {OR(xs)})')
            for e in tedges:
                xs=[trows[e][s_] for s_ in br if s_ in trows[e]]
                if xs: A(f'(=> {t[e]} {OR(xs)})')
    if dual_degree:
        for k in range(2,dual_degree+1):
            for T in itertools.combinations(range(g),k):
                terms=[]
                for e in pedges:
                    xs=[prows[e][s_] for s_ in T if s_ in prows[e]]
                    if xs: terms.append(AND([p[e],OR(xs)]))
                A(atleast(k+1,terms))

    if mixed and q<=16:
        # pure-three residual (PR48): some label has >=2 middle marks,
        # i.e. selected p-edge with z_j+gap<=2; owner sum >=3q+1
        A(OR([AND([p[e],f'(<= (- (* 2 {z[e[1]]}) {z[e[0]]}) 2)']) for e in pedges]))
        A(atleast(3*q+1,[v for vs in pown for v in vs]))
        for br in [range(0,l),range(l,l+m),range(l+m,g)]:
            need=(q+len(list(br))-1)//len(list(br))
            if need>=3:
                A(OR([atleast(need,pown[s_]) for s_ in br]))
    if sliding:
        zz=['0']+z+['3']
        for j in range(2,q):
            for i in range(q-j+1):
                span=f'(- {zz[i+j]} {zz[i]})'
                terms=[AND([p[e],f'(<= (* 3 {pgaps[e]}) {span})']) for e in pedges]
                A(atmost(j-1,terms))
    S.append(f'(check-sat-using {tactic})' if tactic else '(check-sat)')
    return '\n'.join(S)+'\n'

def run(s):
    Z=C.CDLL('libz3.so.4')
    Z.Z3_mk_config.restype=C.c_void_p
    Z.Z3_mk_context.argtypes=[C.c_void_p]; Z.Z3_mk_context.restype=C.c_void_p
    Z.Z3_del_config.argtypes=[C.c_void_p]; Z.Z3_del_context.argtypes=[C.c_void_p]
    Z.Z3_eval_smtlib2_string.argtypes=[C.c_void_p,C.c_char_p]; Z.Z3_eval_smtlib2_string.restype=C.c_char_p
    cfg=Z.Z3_mk_config(); ctx=Z.Z3_mk_context(cfg); Z.Z3_del_config(cfg)
    ans=Z.Z3_eval_smtlib2_string(ctx,s.encode()).decode(); Z.Z3_del_context(ctx)
    return ans

if __name__=='__main__':
    import argparse
    pa=argparse.ArgumentParser(); pa.add_argument('profile',nargs='*',type=int)
    pa.add_argument('--timeout',type=int,default=60000); pa.add_argument('--flags',nargs=2,type=int)
    pa.add_argument('--dual',type=int,default=2); pa.add_argument('--no-sliding',action='store_true')
    pa.add_argument('--control',action='store_true'); pa.add_argument('--anchor-edge',nargs=3,type=int); pa.add_argument('--seed',type=int); pa.add_argument('--no-band',action='store_true'); pa.add_argument('--tactic')
    args=pa.parse_args()
    if args.control:
        s=smt(17,6,4,6,0,args.timeout,dual_degree=args.dual)
        marks=[900,1080,1110,1140,1320,1350,2696,2711,2801,2816,4072,4252,4282,4312,4492,4522]
        cs=''.join(f'(assert (= z{i} (/ {v} 1811)))\n' for i,v in enumerate(marks))
        print('CONTROL17',run(s.replace('(check-sat)',cs+'(check-sat)')).strip()); sys.exit(0)
    q,l,m,r,A=args.profile; timeout=args.timeout
    s=smt(q,l,m,r,A,timeout,flags=tuple(args.flags) if args.flags else None,dual_degree=args.dual,sliding=not args.no_sliding,anchor_edge=tuple(args.anchor_edge) if args.anchor_edge else None,seed=args.seed,band=not args.no_band,tactic=args.tactic)
    t0=time.monotonic(); ans=run(s); print(q,l,m,r,A,ans.strip(),round(time.monotonic()-t0,2),flush=True)
    if ans.strip()=='sat': print(run(s+'(get-model)\n')[:4000])

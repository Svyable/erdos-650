"""Exact evaluator: plug an actual integer window into the sweep's SMT text and test every assert.
Every Boolean is set to its true meaning (p,b = the label's crossing edges; o = its definition)."""
import sys,random,itertools,re
from fractions import Fraction as F
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','f3-first-failure'))
import full_menu, strengthen
from collections import Counter

def parse(s):
    toks=re.findall(r'\(|\)|[^\s()]+',s); pos=0
    def rd():
        nonlocal pos
        t=toks[pos]; pos+=1
        if t=='(':
            L=[]
            while toks[pos]!=')': L.append(rd())
            pos+=1; return L
        return t
    out=[]
    while pos<len(toks): out.append(rd())
    return out

def ev(e,env):
    if isinstance(e,str):
        if e=='true':return True
        if e=='false':return False
        if e in env:return env[e]
        return F(e)
    h=e[0]
    if isinstance(h,list):  # (_ at-least k)
        k=int(h[2]); c=sum(bool(ev(x,env)) for x in e[1:])
        return c>=k if h[1]=='at-least' else c<=k
    a=[ev(x,env) for x in e[1:]] if h not in('and','or','=>') else None
    if h=='and':return all(ev(x,env) for x in e[1:])
    if h=='or':return any(ev(x,env) for x in e[1:])
    if h=='=>':return (not ev(e[1],env)) or ev(e[2],env)
    if h=='not':return not a[0]
    if h=='=':return a[0]==a[1]
    if h=='<=':return a[0]<=a[1]
    if h=='<':return a[0]<a[1]
    if h=='>':return a[0]>a[1]
    if h=='>=':return a[0]>=a[1]
    if h=='+':return sum(a)
    if h=='-':return a[0]-a[1] if len(a)==2 else -a[0]
    if h=='*':
        r=F(1)
        for x in a:r*=x
        return r
    if h=='/':return a[0]/a[1]
    raise ValueError(h)

def kind(e):
    """classify an assert so we know which hypotheses it needs"""
    s=str(e)
    if e=='false': return 'degenerate_count'
    if "'at-least'" in s or "'at-most'" in s:
        if "'o" in s and "'p" not in s and "'b" not in s: return 'ownership/dual'
        if re.search(r"'p\d+_\d+'",s) and "(* 3" not in s and "'*', '3'" not in s:
            if "'z" in s: return 'sliding'
            return 'count_p'
        if "'b" in s: return 'count_b'
        if "'*', '3'" in s: return 'sliding'
        return 'count_other'
    return 'structural'

def build(N,k,D):
    D=sorted(set(D)); strict=(N in D) and k%N==0
    marks=sorted({z for a in D for z in range((k//a+1)*a,k+3*N,a)})
    x=[v-k for v in marks]; g=len(x)
    l=sum(v<=N for v in x); m=sum(N<v<=2*N for v in x); r=g-l-m
    return D,strict,x,g,l,m,r

def assign(N,k,D,x,l,m,strict):
    env={f'z{i}':F(v,N) for i,v in enumerate(x)}
    rk={v:i for i,v in enumerate(x)}
    P=set();B=set()
    for a in D:
        pts=[v-k for v in range((k//a+1)*a,k+3*N,a)]
        lo=[p for p in pts if p<=N]; mi=[p for p in pts if N<p<=2*N]; hi=[p for p in pts if p>2*N]
        P.add((rk[lo[-1]],rk[mi[0]]))
        if hi and not(strict and a==N): B.add((rk[mi[-1]],rk[hi[0]]))
    return env,P,B

def check(N,k,D,opts,stats,full=False):
    D,strict,x,g,l,m,r=build(N,k,D)
    if min(l,m,r)<=0 or g>22: return
    s=full_menu.smt(g+1,l,m,r,int(strict),10**6)
    prof=(g+1,l,m,r,int(strict))
    if 'coupled' in opts: s=strengthen.coupled(s,*prof)
    if 'anchor' in opts: s=strengthen.anchor(s)
    if 'top' in opts: s=strengthen.sliding(s,g+1,range(g-2,g+1))
    if 'allspan' in opts: s=strengthen.sliding(s,g+1,range(2,g+1))
    if 'dual' in opts: s=strengthen.dual(s,g,2)
    flags=(int(N in x), int(2*N in x))
    if 'flags' in opts and not strict: s=strengthen.boundary(s,prof,*flags)
    env,P,B=assign(N,k,D,x,l,m,strict)
    cmds=parse(s)
    for c in cmds:
        if c[0]=='declare-const':
            v=c[1]
            if v.startswith('p'): a,b_=map(int,v[1:].split('_')); env[v]=(a,b_) in P
            elif v.startswith('b'): a,b_=map(int,v[1:].split('_')); env[v]=(a,b_) in B
            elif v.startswith('o'): env[v]=None
    # o definitions come as (= o (and P (or ...)))
    for c in cmds:
        if c[0]=='assert' and isinstance(c[1],list) and c[1][0]=='=' and isinstance(c[1][1],str) and c[1][1].startswith('o'):
            env[c[1][1]]=ev(c[1][2],env)
    stats['objects']+=1
    if strict: stats['strict']+=1
    if flags[0]: stats['mark_at_N']+=1
    if flags[1]: stats['mark_at_2N']+=1
    for c in cmds:
        if c[0]!='assert': continue
        e=c[1]
        if isinstance(e,list) and e[0]=='=' and isinstance(e[1],str) and e[1].startswith('o'): continue
        kd=kind(e)
        if not full and kd!='structural':
            continue
        if 'anchor' in opts and not full and str(e).count("'= ', '(- z") : pass
        ok=ev(e,env)
        stats['asserts_'+kd]+=1
        if not ok:
            stats['FAIL_'+kd]+=1
            key='FAIL_'+kd
            if stats[key]<=3: print('FAIL',kd,'N',N,'k',k,'D',D,'x',x,'prof',prof,'flags',flags,'\n   ',str(e)[:300])
    return True

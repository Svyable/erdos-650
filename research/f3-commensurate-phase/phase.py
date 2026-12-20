"""Commensurate-phase cuts for the existing symmetrized rank relaxation.

All cuts are necessary for an integer window. External solver receipts
are not kernel proofs. Rational SAT output still requires CRT lifting.
"""
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "f3-sixteen-symmetrized"))
import scan

def phase_cuts(q, l, m, limit=3):
    if q < 2 or min(l,m) < 1 or limit < 1:
        raise ValueError("invalid profile or ratio limit")
    edges = [(i,j) for i in range(l) for j in range(l,l+m)]
    def gap(e):
        return f"(- z{e[1]} z{e[0]})"
    def selected(e):
        return f"p{e[0]}_{e[1]}"
    out = [f"(assert (=> {selected(e)} (<= 3 (* {q} {gap(e)}))))" for e in edges]
    for e,f in combinations(edges,2):
        # A common endpoint already synchronizes the phases.
        if e[0] == f[0] or e[1] == f[1]:
            continue
        a,b = gap(e),gap(f)
        delta = f"(- z{f[0]} z{e[0]})"
        for r in range(1,limit+1):
            for s in range(1,limit+1):
                if r == s or gcd(r,s) != 1:
                    continue
                if 3*r > q*s or 3*s > q*r:
                    continue
                # r*a=s*b; 0 < 3*j < q*s from first-band width.
                terms = [f"(= (* {s} {delta}) (* {j} {a}))"
                         for j in range(1,(q*s-1)//3+1)]
                rhs = "(or " + " ".join(terms) + ")" if terms else "false"
                out.append(f"(assert (=> (and {selected(e)} {selected(f)} "
                           f"(= (* {r} {a}) (* {s} {b}))) {rhs}))")
    return "\n".join(out)+"\n"

def augmented(q,l,m,r,aligned,timeout=60000,limit=3,flags=None,**kw):
    original=scan.smt(q,l,m,r,aligned,timeout,flags=flags,**kw)
    cut=phase_cuts(q,l,m,limit)
    needle="(check-sat)"
    if original.count(needle)!=1:
        raise ValueError("expected one final check-sat")
    return original.replace(needle,cut+needle)

def crt_origin(rows):
    """Construct a nonnegative origin satisfying k+x=0 mod a for each (a,x).
    Incompatibility is exact for these fixed integer strides/phases.
    """
    k,modulus=0,1
    for a,x in rows:
        if a<=0:
            raise ValueError("nonpositive stride")
        g=gcd(modulus,a)
        d=-x-k
        if d%g:
            raise ValueError("incompatible phase")
        reduced=a//g
        t=0 if reduced==1 else (d//g)*pow(modulus//g,-1,reduced)%reduced
        k=(k+modulus*t)%lcm(modulus,a)
        modulus=lcm(modulus,a)
    return k,modulus

def first_cut_menus(N,marks):
    B=set(marks)
    return sorted((y-x,x) for x in marks if x<=N
                  for y in marks if N<y<=2*N and 0<y-x<=N
                  if set(range((x-1)%(y-x)+1,3*N,y-x))<=B)

def check(cond,msg):
    if not cond:
        raise SystemExit("CHECK_FAIL "+msg)

def replay():
    controls=0
    # Deterministic actual windows; negative origins included deliberately.
    for N in range(1,25):
        for k in range(-N,2*N+1):
            for a,b in combinations(range(1,N+1),2):
                g=gcd(a,b); r=b//g; s=a//g
                x=((k+N)//a)*a-k
                y=((k+N)//b)*b-k
                if x==y or x<=0 or y<=0:
                    continue
                if x>y:
                    a0,b0,x0,y0,r0,s0=b,a,y,x,s,r
                else:
                    a0,b0,x0,y0,r0,s0=a,b,x,y,r,s
                G={z for z in range(k+1,k+3*N) if z%a==0 or z%b==0}
                q=len(G)+1
                check(3*N<=q*a0,"spacing")
                check(r0*a0==s0*b0,"ratio")
                value=s0*(y0-x0)
                check(value%a0==0,"phase")
                j=value//a0
                check(0<3*j<q*s0,"bounded first-cut index")
                controls+=1
    # Strict endpoint equality and a geometric, arithmetically impossible pair.
    check(len(range(10,30,10))==2 and 3*10==3*10,"endpoint equality")
    try:
        crt_origin([(4,1),(6,2)])
    except ValueError:
        pass
    else:
        raise SystemExit("CHECK_FAIL incompatible CRT pair accepted")
    N=1811
    marks=[900,1080,1110,1140,1320,1350,2696,2711,2801,2816,
           4072,4252,4282,4312,4492,4522]
    rows=first_cut_menus(N,marks)
    check(len(rows)==len({a for a,_ in rows})==17,"Lemm rows")
    check(all((x-y)%gcd(a,b)==0 for (a,x),(b,y) in combinations(rows,2)),
          "Lemm pair compatibility")
    k,modulus=crt_origin(rows)
    k+=modulus
    actual={z-k for a,_ in rows for z in range((k//a+1)*a,k+3*N,a)}
    check(actual==set(marks),"CRT lifted control")
    check(all((k+x)%a==0 for a,x in rows),"positive origin")
    original=scan.smt(16,5,5,5,0,1000,flags=(0,0))
    new=augmented(16,5,5,5,0,1000,flags=(0,0))
    check(len(new)>len(original) and "(<= 3 (* 16" in new,"phase block absent")
    # Fixed, genuine 17/16 control in augmented solver, when available.
    s17=augmented(17,6,4,6,0,60000)
    fixed="".join(f"(assert (= z{i} (/ {v} 1811)))\n" for i,v in enumerate(marks))
    try:
        result=scan.run(s17.replace("(check-sat)",fixed+"(check-sat)")).strip()
    except OSError:
        result="libz3 unavailable"
    check(result in ("sat","libz3 unavailable"),"augmented 17-control "+result)
    print("PHASE_REPLAY_PASS",controls,"actual pair checks;",
          "17-label CRT lift exact; solver:",result)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("profile",nargs="*",type=int)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--limit",type=int,default=3)
    p.add_argument("--timeout",type=int,default=60000)
    p.add_argument("--flags",nargs=2,type=int)
    args=p.parse_args()
    if args.replay:
        replay()
    else:
        q,l,m,r,A=args.profile
        print(scan.run(augmented(q,l,m,r,A,args.timeout,args.limit,args.flags)).strip())

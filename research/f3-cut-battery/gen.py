"""Actual integer windows for the #650 open-3N oracle.
Each object: N, window start k, labels D (<= N). Marks = all multiples of D in (k,k+3N).
Emits: N n strict | x_0..x_{n-1} | per label: a c r_0 r_1 ... (ranks of all its multiples)."""
import random,sys
from math import lcm
def emit(N,k,D,out,maxn):
    D=sorted(set(D))
    strict = (N in D) and k%N==0
    marks=sorted({z for a in D for z in range((k//a+1)*a, k+3*N, a)})
    x=[z-k for z in marks]; n=len(x)
    if n>maxn or n<3: return False
    L=sum(v<=N for v in x); H=sum(v<=2*N for v in x)
    if not (0<L<H<n): return False
    rk={v:i for i,v in enumerate(x)}
    rows=[]
    for a in D:
        if strict and a==N: continue
        pts=[z-k for z in range((k//a+1)*a,k+3*N,a)]
        rows.append((a,[rk[p] for p in pts]))
    if len(rows)<2: return False
    out.write(f"{N} {n} {int(strict)} {len(rows)}\n"+" ".join(map(str,x))+"\n")
    for a,r in rows: out.write(f"{a} {len(r)} "+" ".join(map(str,r))+"\n")
    return True
def main(seed,count,maxn,path):
    R=random.Random(seed); out=open(path,'w'); got=0; tries=0
    while got<count:
        tries+=1
        N=R.randint(4,90)
        s=R.randint(2,8)
        lo=max(1,N//R.choice([2,3,4,5]))
        pool=list(range(lo,N+1))
        D=R.sample(pool,min(s,len(pool)))
        if R.random()<0.5 and N not in D: D.append(N)
        if R.random()<0.3:   # force divisibility pairs (a = p b)
            b=R.choice(D); p=R.randint(2,4)
            if p*b<=N: D.append(p*b)
        mode=R.random()
        if mode<0.25: k=R.randint(0,10**6)
        elif mode<0.5:   # a crossing on the first wall
            b=R.choice(D); k=b*R.randint(N//b+1,10**5)-N
        elif mode<0.75:  # a crossing on the second wall
            b=R.choice(D); k=b*R.randint(2*N//b+1,10**5)-2*N
        else:            # both walls hit by some label, possibly N | k
            k=N*R.randint(1,10**4)+(0 if R.random()<0.5 else R.choice(D)*R.randint(0,3))
        if k<0: continue
        got+=emit(N,k,D,out,maxn)
    print("objects",got,"tries",tries,file=sys.stderr)
# Controls: Lemm 17/16 (N=1811) and tight 15/15 (N=421)
def controls(path):
    out=open(path,'w')
    X=10560216278952803440879138996347219778358565593624
    A=[1361,1376,1451,1466,1481,1496,1556,1571,1586,1601,1616,1676,1691,1706,1721,1796,1811]
    emit(1811,X,A,out,16)
    X15=110796530642924944117119659579566385
    A15=[389,391,393,395,397,399,401,403,405,407,409,411,415,417,421]
    emit(421,X15,A15,out,16)
if __name__=='__main__':
    if sys.argv[1]=='controls': controls(sys.argv[2])
    else: main(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])

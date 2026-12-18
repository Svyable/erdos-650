from smtcheck import *
import sys
seed=int(sys.argv[1]); T=int(sys.argv[2])
R=random.Random(seed); st=Counter()
while st['objects']<T:
    N=R.randint(5,120); s=R.randint(2,9)
    lo=max(1,N//R.choice([2,3,4]))
    D=R.sample(range(lo,N+1),min(s,N-lo+1))
    if R.random()<0.6 and N not in D: D.append(N)
    mode=R.random()
    if mode<0.2: k=R.randint(0,10**6)
    elif mode<0.45: b=R.choice(D); k=b*R.randint(N//b+1,10**5)-N
    elif mode<0.7: b=R.choice(D); k=b*R.randint(2*N//b+1,10**5)-2*N
    elif mode<0.85: k=N*R.randint(1,10**4)
    else: b=R.choice(D); k=b*R.randint(1,10**5)   # crossing starts on window edge side
    if k<0: continue
    opts={'coupled','flags'}
    if N in D: opts.add('anchor')
    check(N,k,D,opts,st)
    if st["objects"]%500==0 and st["objects"]: print(dict(st),flush=True)
print(dict(st))

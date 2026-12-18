from smtcheck import *
import smtcheck
R=random.Random(5); st=Counter(); caught=Counter(); tried=Counter()
orig=smtcheck.assign
def bad_assign(N,k,D,x,l,m,strict):
    env,P,B=orig(N,k,D,x,l,m,strict)
    mode=R.choice(['moveP','moveB','zshift'])
    tried[mode]+=1; bad_assign.mode=mode
    if mode=='moveP' and P:
        e=R.choice(sorted(P)); P.discard(e); P.add((e[0],min(e[1]+1,l+m-1)) if e[1]+1<l+m else (max(e[0]-1,0),e[1]))
    elif mode=='moveB' and B:
        e=R.choice(sorted(B)); B.discard(e); B.add((e[0],e[1]+1) if e[1]+1<len(x) else (e[0]-1,e[1]))
    else:
        i=R.randrange(len(x)); env[f'z{i}']+=F(1,7*N)
    return env,P,B
smtcheck.assign=bad_assign
n=0
while n<300:
    N=R.randint(5,60); D=R.sample(range(max(1,N//3),N+1),min(4,N-N//3)); D.append(N)
    k=R.randint(0,10**5)
    c=Counter(); smtcheck.Counter
    import io,contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        r=check(N,k,D,{'coupled','flags','anchor'},c)
    if not r: continue
    n+=1
    if any(key.startswith('FAIL') for key in c): caught[bad_assign.mode]+=1
print('tried',dict(tried),'caught',dict(caught))

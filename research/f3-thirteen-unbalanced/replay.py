"""Exact replay only: rank profiles for the open-3N Erdős 650 variant."""
from itertools import combinations
from collections import Counter
import json
from pathlib import Path

def need(b, msg):
    if not b:
        raise ValueError(msg)

def rows(L, M, R):
    output=[]
    for t in range(L,L+M):
        cur=[]
        for size in range(min(t,11-t)+1):
            for I in combinations(range(t),size):
                for J in combinations(range(t+1,12),size):
                    row=tuple(zip(I,(t,)*size,reversed(J)))
                    if any(i>=L and z<L+M for i,_,z in row):
                        continue
                    left=sum(i<L for i,_,z in row)
                    right=sum(z>=L+M for i,_,z in row)
                    if left<13-L*(M-1) or right<13-R*(M-1):
                        continue
                    mask=sum(1<<(12*i+z) for i,_,z in row)
                    bad=0
                    for i,_,z in row:
                        for j in range(i,12):
                            bad|=((1<<(12-z))-1)<<(12*j+z)
                    cur.append((row,left,right,mask,bad))
        output.append(cur)
    return output

def profiles(L,M,R):
    pool=rows(L,M,R)
    def dfs(k,seq,left,right,bits):
        if k==M:
            need(left==right==13,"invalid leaf")
            yield seq
            return
        remaining=M-k-1
        for row,l,r,mask,bad in pool[k]:
            if bits&bad:
                continue
            u,v=left+l,right+r
            if u<=13<=u+L*remaining and v<=13<=v+R*remaining:
                yield from dfs(k+1,seq+row,u,v,bits|mask)
    return dfs(0,(),0,0,0)

def check_witness(data):
    pat,why,d,coeff=data
    need(d>0 and len(pat)==len(coeff) and all(coeff),"bad coefficients")
    u=[0]*12
    for (i,t,j),c in zip(pat,coeff):
        need(0<=i<t<j<12 and 3<=t<8 and (i<3 or j>=8),"bad triple")
        u[i]+=c
        u[t]-=2*c
        u[j]+=c
    goal=[0]*12
    if why[0]=='equal':
        _,i,j=why
        need(0<=i<j<12,"invalid order tie")
        goal[i]-=d
        goal[j]+=d
    else:
        label,i,j,v,w=why
        need(label in ('left','right') and (i,j)!=(v,w),"bad gap label")
        if label=='left':
            need(i<3 and v<3,"bad left label")
        else:
            need(j>=8 and w>=8,"bad right label")
        goal[i]-=d
        goal[j]+=d
        goal[v]+=d
        goal[w]-=d
    need(u==goal, "linear combination mismatch")
    return frozenset(map(tuple,pat)),why

def excludes(cert,pattern):
    triples,why=cert
    if not triples.issubset(pattern):return False
    if why[0]=='equal':return True
    label,i,j,v,w=why
    edges={(a,b) for a,b,c in pattern} if label=='left' else {(b,c) for a,b,c in pattern}
    return (i,j) in edges and (v,w) in edges

def main():
    cs=[check_witness(data) for data in json.loads(Path(__file__).with_name('witnesses.json').read_text())]
    statuses=Counter()
    for pat in profiles(3,5,4):
        p=frozenset(pat)
        hits=[why[0] for cert,why in cs if excludes((cert,why),p)]
        need(bool(hits), ('uncovered rank profile',pat))
        statuses[hits[0]]+=1
    reflected=sum(1 for _ in profiles(4,5,3))
    need(reflected==sum(statuses.values()),"reflection count mismatch")
    need(not any(profiles(3,6,3)), "unexpected (3,6,3) leaf")
    print(f"(3,5,4): {sum(statuses.values())} exact leaves, {dict(statuses)}, {len(cs)} verified local certificates")
    print(f"(4,5,3): {reflected} leaves, symmetric under rank reversal")
    print("(3,6,3): no compatible exact-count leaf")

if __name__=='__main__':
    main()

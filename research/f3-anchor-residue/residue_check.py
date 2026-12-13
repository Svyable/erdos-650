"""Exact finite controls for the joint full/half residue budget."""
from itertools import combinations, combinations_with_replacement
from math import comb

def require(ok,msg):
    if not ok:raise ValueError(msg)

def joint(t,h):return comb(t,2)-comb(h,2)+(t-h)//2
def comm(M,h):return (M+1)//3 if h==0 else 2*(M+1)//3-1
def cap(q,t,h):return comm(q-1-t,h)+joint(t,h)+1

def residue_test():
    total=0;best={}
    for a in range(2,24):
        for t in range(6):
            for rs in combinations_with_replacement(range(1,a),t):
                h=sum(2*u%a==0 for u in rs)
                f=sum(2*(v-u)%a!=0 for u,v in combinations(rs,2))
                b=sum((u+v)%a==0 and (v-u)%a!=0 for u,v in combinations(rs,2))
                require(f+b<=joint(t,h),(a,rs,f,b))
                total+=1;best[t,h]=max(best.get((t,h),0),f+b)
    require(total==376739,'residue control count')
    print('RESIDUE_CONTROLS',total,'maxima',sorted(best.items()))
    for q in range(14,17):
        for t in range(5):
            for h in range(t+1):require(cap(q,t,h)<q,(q,t,h))
        print('q',q,'t=4 caps',[cap(q,4,h) for h in range(5)],'t=5 caps',[cap(q,5,h) for h in range(6)])
    rs=(1,1,4,4);a=5
    require(sum((u+v)%a==0 and (v-u)%a!=0 for u,v in combinations(rs,2))==4,'K22 half saturation')
    require(sum(2*(v-u)%a!=0 for u,v in combinations(rs,2))==4,'lost full edges')
    print('JOINT_BUDGET_PASS')
if __name__=='__main__':residue_test()

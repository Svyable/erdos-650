"""Independent finite controls for the dense-anchor argument."""
from itertools import product,combinations
def require(ok,msg):
    if not ok:raise ValueError(msg)
# For <=3 off-anchor points, every edge requires opposite residues and
# unequal residues. Enumerate small moduli and all residue triples as controls.
for a in range(2,40):
    for t in range(4):
        for rs in product(range(1,a),repeat=t):
            e=sum((u+v)%a==0 and (u-v)%a!=0 for u,v in combinations(rs,2))
            require(e<=t*t//4,'half-pair capacity')
for q in range(14,17):
    for t in range(4):
        M=q-1-t
        cap=2*(M+1)//3+t*(t-1)//2+t*t//4+1
        require(cap<q,(q,t,cap))
        print(q,M,t,cap)
print('DENSE_ANCHOR_FINITE_CONTROL_PASS')

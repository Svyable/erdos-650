"""Rational checks for the two middle halves and the three-atom entropy test."""
from fractions import Fraction as F
from check_sharpened import ln_bounds as ln, tangent

def ensure(test, name):
    if not test:
        raise ValueError(name)

def entropy(*law):
    ensure(sum(law) == 1, 'not a law')
    return tuple(sum(-p*ln(p)[1-side] for p in law) for side in (0,1))

def upper(rows):
    return sum(k*ln(x)[int(k>0)] for k,x in rows)

# If v is at least the threshold, the three-atom law forces alpha < a.
def donor(v,a):
    x=F(9,100)
    first=entropy(x,1-x)
    summed=entropy(2*x,1-2*x)
    diff=entropy(x,x,1-2*x)
    margin=a*diff[0]-2*v*first[1]-(1-2*v)*summed[1]
    ensure(margin > 0 and first[1] < summed[0], 'donor')
    print(f"v >= {float(v):.5f} forces alpha < {float(a):.8f}, margin {float(margin):.8g} nats")

K=F(227,100)

def test(v,a,q,w,z,shift=0,large=False):
    c=1-2*v
    m=(1-q)/2
    beta_hi=v*ln((q-w)/w)[1]
    ensure(q>2*w>0, 'positive beta')
    if large:
        # Check K^(7/4) z sqrt(1-z) exp(-30(1-(7/4)a)) / 2 <= w
        ensure(upper([(F(7,4),K),(1,z/(2*w)),(F(1,2),1-z)]) < 30*(1-F(7,4)*a),
               'large g')
        slope=w*(2-3*z)/(2*z*(1-z))
    else:
        ensure(beta_hi*w <= a*v*z*z, 'curvature')
        ensure(upper([(1,K*z/2),(-a,w)])<=0, 'power')
        slope=w/(a*z)
    # Supporting affine expression after cancellation of the quadratic.
    for i in (0,1):
        for j in (0,1):
            rows=[(1,K/2),(v*(2-i),1-z),(c+v*i,z),
                (-v*(1-i),1-q),(-v*(i-w),q-w),(-v*w,w),
                (-c*(1-i)/2,m),(-c*(1+i)/2,1-m),
                (v*slope*(j-z),(q-w)/w)]
            result=upper(rows)+shift+(j-z)*((c+v*q)/z-v*(2-q)/(1-z))
            ensure(result < 0, (v,a,i,j,float(result)))
            print(f"v={float(v):.5f}, alpha cap {float(a):.5f}, q={i}, z={j}, upper {float(result):.8g}")

if __name__=="__main__":
    lo=F(3,11)
    hi=F('0.43296')
    donor(hi,F(6,11))
    for v,q0 in [(lo,528288),(F('.427'),472051)]:
        tangent(v, hi, F(11,6), K, F(q0,10**6))
    mid=F('.4304')
    a=F('.547')
    donor(F('.427'),F('.549'))
    donor(mid,a)
    for v,point in [(F('.427'),(4692196,2065602,3706504)),(mid,(4637395,2012528,3653912))]:
        test(v,F('.549'),*(F(n,10**7) for n in point))
    for v,small,big in [(mid,(4741684,2109013,3760756),(4127389,1583282,3330180)),
                        (hi,(4706993,2074067,3726540),(4079304,1562142,3271312))]:
        v_mix=(9*v+F(4,11))/10
        shift=3*(a-F(6,11))*(hi-v)/(hi-mid)
        test(v_mix,a,*(F(n,10**7) for n in small),shift=shift)
        test(v,a,*(F(n,10**7) for n in big),large=True)
    p,q=F(3,100),F(22,100)
    hx=entropy(p,p+q,1-2*p-q)
    hs=entropy(2*q,1-2*q)
    hd=entropy(p,p,q,q,1-2*p-2*q)
    ensure(max(hx[1],hs[1]) < F(563,1000)*hd[0], "five-atom law")
    ensure(5**1000 > K**1000*4**563,"cap at m=5")
    print("Uncapped comparison at m=5 passed")

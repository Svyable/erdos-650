"""Rigorous conversion of tangent bounds to rounded coefficients, standard library only."""
from fractions import Fraction as F

def ln(x):
    # 2 atanh((x-1)/(x+1)), including a geometric bound for the tail
    if x <= 0:
        raise ValueError(x)
    y = (x-1)/(x+1)
    step = y*y
    t = y
    total = F(0)
    for j in range(54):
        total += 2*t/(2*j+1)
        t *= step
    err = 2*abs(t)/(109*(1-step))
    return total-err,total+err

def bound(a,b,c,delta,q0,claim):
    p = a+b+c
    z = (c+b*q0)/p
    w = (1-q0)/2
    for end in [0,1]:
        d = end-q0
        # In nats, F(q0)+F'(q0)*d+p*log(claim) must be negative.
        rows=[(-a-b+delta*b*end-c,F(2)),(p,claim)]
        for weight,x,dx in [(b,q0,d),(c,w,-d/2),(-p,z,d*b/p)]:
            rows.extend([(-weight*(x+dx),x),(-weight*(1-x-dx),1-x)])
        result = sum(k*ln(x)[int(k>0)] for k,x in rows)
        if result >= 0: raise ValueError((delta,end,float(result)))
        print(f"delta={delta}, coefficient={float(claim):.6f}, endpoint={end}, "
              f"upper log margin {float(result):.9g}")

if __name__ == "__main__":
    den=114631769327023765
    fn=tuple(F(x,den) for x in [80908638342740092,74518340847137328,53930565379970708])
    kt=(F(2,3),F(2,3),F(1,2))
    for weights,delta,q0,claim in [(fn,1,F(510335,10**6),F(237,100)),
                                    (fn,0,F(316903,10**6),F(26238,10000)),
                                    (kt,1,F(527772,10**6),F(234,100)),
                                    (kt,0,F(333969,10**6),F(26079,10000))]:
        bound(*weights,delta,q0,claim)
    # Endpoints for u/C in [3/11, 5/11], normalized to p=1
    for u,delta,q0,claim in [(F(3,11),1,F(528288,10**6),F(22067,10000)),
                              (F(5,11),1,F(415683,10**6),F(22067,10000)),
                              (F(3,11),0,F(391154,10**6),F(24039,10000)),
                              (F(5,11),0,F(158742,10**6),F(24039,10000))]:
        bound(u,u,1-2*u,delta,q0,claim)
    if 50000**7 <= 22067**7 * 4**4:
        raise ValueError("cap at m=5")
    print("Uncapped comparison at m=5 passed")

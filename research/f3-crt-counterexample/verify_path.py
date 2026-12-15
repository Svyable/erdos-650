"""Exact entropy certificates for the 13- and 15-point integer paths.

Run with Python 3.10+ using only the standard library. This verifies the
finite laws and the local 13-point comparison. It assumes no global optimum.
The transfer from entropy to finite sets is a separate mathematical step.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache

# Support: one pair for each signed difference i in [-n,n]. An entry
# indexed by |i| is the mass of each atom, without folding either sign.
# Mosaic Intelligence data: https://github.com/teorth/optimizationproblems/pull/92
MOSAIC = [
    494714066770996394581526995777558288,
    224240334409178122023436378222063098,
    28152951098208187450922173968724535,
    249659158235346170979535395401210,
    21948880049702064522424736656,
    97361833892100293951,
    1406,
]
CENTER = [
    4947140667709963945815269957775582901598032282693557896657933745484313520882608859599508118807965693078996604250714644250034042018,
    2242403344091781220234363782220630981826396890481700405890465527601005038230972564416979839748643731326587586455432320433102450666,
    281529510982081874509221739687245347585709932758549637332709369721237029720300753483830746515908853000734360621313864836165721272,
    2496591582353461709795353954012097770139425032025417280011150801964835386699686020192044926755904527030550646874619405485443575,
    219488800497020645224247366556362103558722764105451811278408131185450183120612991124622143891462887172903254618230143688143,
    973618338921002939510457534564738316694341607456366333891547112796488003510448521827398438403164551468736062069944,
    14055199099486919864791374428344359171259223426649178248674334042945744823624083215786234023605391,
]
FIFTEEN = [
    4947140667709963945815269957775582901598032282693557896657933746097010472027322377979737513313850584,
    2242403344091781220234363782220630981826396890481700405890465527409072318069666394212845639220872395,
    281529510982081874509221739687245347585709932758549637332709369589304982703176628248282304292011532,
    2496591582353461709795353954012097770139425032025417280011150808773393233374831195400662895240074,
    219488800497020645224247366556362103558722764105451811278413905476563571475788056346254922851,
    973618338921002939510457534564738316694341607456369177132275061782062879821154474375,
    14055199099486919864791374428344360571686277339722155026216185523548,
    689774864147977347640253340029933,
]

SCALE = 2**512
TERMS = 170


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def ceildiv(a, b):
    return -((-a) // b)


def log_unit(q):
    """Bounds on SCALE * log(q) for 1 <= q <= 2, by positive terms."""
    check(1 <= q <= 2, "log range")
    t = (q-1)/(q+1)
    a, b = t.numerator, t.denominator
    lo, hi = SCALE*a//b, ceildiv(SCALE*a, b)
    total_lo = total_hi = 0
    for i in range(TERMS):
        total_lo += (2*lo)//(2*i+1)
        total_hi += ceildiv(2*hi, 2*i+1)
        lo = (lo*a*a)//(b*b)
        hi = ceildiv(hi*a*a, b*b)
    # 2 sum_{k>=N} t^(2k+1)/(2k+1) <= 2*(1/3)^(2N+1)/(1-1/9) < 9^-N
    return total_lo, total_hi + ceildiv(SCALE, 9**TERMS)


LOG_TWO = log_unit(F(2))


@cache
def loss(p):
    """Bounds on -log(p) in nats."""
    check(0 < p <= 1, "mass range")
    q, k = p, 0
    while q < 1:
        q *= 2
        k += 1
    lo, hi = log_unit(q)
    return F(k*LOG_TWO[0]-hi, SCALE), F(k*LOG_TWO[1]-lo, SCALE)


def law(weights, digits):
    n = len(weights) - 1
    forms = []
    prob = []
    for i in range(-n, n+1):
        x, y = 1 + i//2, 1 + (-i)//2
        check(x-y == i and x+y in (1, 2), "path")
        forms.append((x, y, x+y))
        prob.append(F(weights[abs(i)], 10**digits))
    check(min(prob) > 0 and sum(prob) == 1, "probability")
    bins = [defaultdict(F) for _ in range(3)]
    for row, p in zip(forms, prob):
        for dist, z in zip(bins, row):
            dist[z] += p
    return prob, forms, bins


def entropy(probs):
    logs = [(p, loss(p)) for p in probs]
    return tuple(sum(p*t[k] for p, t in logs) for k in [0, 1])


def ratio(data):
    p, _, bins = data
    h = entropy(p)
    projected = [entropy(b.values()) for b in bins]
    m = [max(t[i] for t in projected) for i in [0, 1]]
    check(m[0] > 0 and h[0] > 0, "entropy")
    return h[0]/m[1], h[1]/m[0]


def floor(q):
    return q.numerator // q.denominator


def positive_definite(A):
    """Positive leading principal minors by Bareiss integer elimination."""
    prev = 1
    for k in range(len(A)):
        pivot = A[k][k]
        check(pivot > 0, "nonpositive leading minor")
        for i in range(k+1, len(A)):
            for j in range(k+1, len(A)):
                u = A[i][j]*pivot - A[i][k]*A[k][j]
                check(u % prev == 0, "Bareiss")
                A[i][j] = u//prev
        prev = pivot


def local_comparison(center, old, new):
    """Bound *all* 13-atom laws in a relative box, including asymmetric laws.

    Write M for the largest of the three marginal entropies, H for the
    difference entropy, and Q = H - sum_j w_j H_j. Then H - C M <= Q.
    The box radius r is relative in EVERY atom. Its center c and the weights
    below were chosen by numerical optimization. Only exact bounds matter.
    """
    c, forms, bins = center
    C = F(17789888414206935498051938874772894751100085774683103512618163097636751235044484360694909706414481670402219281556345668058388321134, 10**130)
    lam = F(13399921240261434482023521998445588438902443677865522719443405882150109526635477950144735876875067998770717071838467432099985280882, 10**130)
    w = [lam/2, lam/2, C-lam]
    r, eta = F(1, 1000), F(1, 1000)
    check(min(w) > 0 and sum(w) == C, "invalid weights")
    check(old[1] == forms and len(c) == 13, "reference support")
    check(all(abs(a-b) < r*b for a, b in zip(old[0], c)), "Mosaic outside box")

    # At c, g_i = -log c_i + sum_j w_j log marginal_j(i).
    # Q(c) = sum c_i*g_i. The gradient differs from g by a constant,
    # which vanishes on every simplex tangent direction.
    T = F(0)
    for ci, row in zip(c, forms):
        lo, hi = loss(ci)
        for weight, dist, z in zip(w, bins, row):
            a, b = loss(dist[z])
            lo, hi = lo-weight*b, hi-weight*a
        T += ci * (hi + r*max(abs(lo), abs(hi)))

    # On the entire box the negative Hessian of Q dominates
    # eta diag(1/c) + A/scale. Each marginal bin has relative error <= r.
    # Rounding a diagonal term down or a subtracted rank-one term up
    # preserves the resulting lower bound in positive-semidefinite order.
    scale = 2**160
    n = len(c)
    A = [[0]*n for _ in c]
    for i in range(n):
        A[i][i] = floor(scale * (1/(1+r) - eta) / c[i])
    for j in range(3):
        for z, mass in bins[j].items():
            a = -floor(-scale*w[j]/((1-r)*mass))
            ids = [i for i in range(n) if forms[i][j] == z]
            for i in ids:
                for k in ids:
                    A[i][k] -= a
    # Restrict to the simplex tangent space using the basis e_i-e_last.
    B = [[A[i][j]-A[i][-1]-A[-1][j]+A[-1][-1] for j in range(n-1)]
         for i in range(n-1)]
    positive_definite(B)

    # Taylor gives Q(p) <= T - eta/2 sum_i (p_i-c_i)^2/c_i.
    # M >= H(X) >= 1-max_x Pr(X=x) > 1/4, by -log t >= 1-t.
    # Also M <= 13 by -t log t <= 1. The maximum exists by compactness.
    check((1+r)*max(bins[0].values()) < F(3, 4), "denominator bound")
    gap = F(1, 10**95)
    check(T < gap/4, "interior upper bound")
    check(T - eta*r*r*min(c)/2 + 13*gap < 0, "boundary upper bound")
    check(ratio(center)[0] > C-gap, "center lower bound")
    check(ratio(new)[0] > C+gap, "15-point law does not beat the box")
    return C-gap, C+gap


def show(label, interval, digits=100):
    def decimal(n):
        return str(n//(10**digits)) + "." + str(n % (10**digits)).zfill(digits)
    a, b = interval
    check(0 < a <= b and b-a < F(1,10**90), "interval width")
    print(label)
    print(" lower", decimal(floor(a*10**digits)))
    print(" upper", decimal(-floor(-b*10**digits)))


if __name__ == "__main__":
    old = law(MOSAIC, 36)
    center = law(CENTER, 130)
    new = law(FIFTEEN, 100)
    local = local_comparison(center, old, new)
    show("Mosaic 13-point law", ratio(old))
    show("Maximum on the 13-point relative box", local)
    show("15-point law", ratio(new))
    check(ratio(new)[0]-ratio(old)[1] > F(4,10**35), "published gap")
    check(ratio(new)[0]-local[1] > F(66,10**69), "local gap")
    print("All checks passed.")

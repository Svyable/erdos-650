"""Exact integer-power certificates for the four-hit asymptotic coefficient."""

from fractions import Fraction as F


def four_hit(v, a, b, d, k):
    c = 1 - 2*v
    if not (0 < v < F(1, 2) and 0 < a < 1 and b > 0 and d > 0 and b+d < 1):
        raise ArithmeticError('invalid weights')
    x, y, i = 2*a/v, 2*(1-a)/v, 1/v
    w, h, j, z = 2*b/v, 2*d/c, 2*(1-b-d)/c, 1/c
    if not (v*(x+y) == 2*v*i == v*w+c*(h+j) == 2*c*z == 2 and x*y <= i*i):
        raise ArithmeticError('weight budget')
    p, n = v.numerator, v.denominator
    r = n-2*p
    scores = {
        'double': (x*w)**(2*p) * h**(2*r),
        'edge': (x*y*i*i)**p * (h*j)**r,
        'center': (x*y)**(2*p) * z**(2*r),
    }
    target = k**(2*n)
    for kind, score in scores.items():
        if score <= target:
            raise ArithmeticError((kind, v, k))
    print(f'v={v}, K={k}, all three four-hit comparisons passed')


def entropy_power(*ns):
    """For probabilities n_i/s, return exp(s H) with natural logs."""
    s = sum(ns)
    result = F(s**s)
    for n in ns:
        result /= n**n
    return result


def three_atom(v):
    p, n = v.numerator, v.denominator
    x = entropy_power(9, 91)
    z = entropy_power(18, 82)
    delta = entropy_power(9, 9, 82)
    # Clear denominators before raising powers.
    left = delta.numerator**6 * z.denominator**11
    right = delta.denominator**6 * z.numerator**11
    ratio = (z/x)**22
    if not (x < z and left**n * ratio.numerator**p > right**n * ratio.denominator**p):
        raise ArithmeticError('three-atom donor')
    print(f'three-atom law forces v < {v}')


if __name__ == '__main__':
    three_atom(F(155,358))
    four_hit(F(3,11), F('.682799'), F('.179897'), F('.559966'), F('2.5039'))
    four_hit(F(155,358), F('.597398'), F('.386134'), F('.366722'), F('2.5039'))
    four_hit(F(4,11), F('.652095'), F('.288553'), F('.463931'), F('2.6282'))

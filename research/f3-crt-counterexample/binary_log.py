"""Generate dyadic intervals accepted by LogBound.lean. No floats required."""


def floor_pow(a, x, y, k, e):
    z = min(2*a, a*x // (y << (e >> k)))
    for j in reversed(range(k)):
        z = min(2*a, (z*z) // (a << ((e >> j) & 1)))
    return z


def check_log(n, lo, hi, k):
    a = 1 << (2*k + 8)
    t = (hi >> k) + 1
    return (n > 0 and floor_pow(a, n, 1, k, lo) >= a
            and floor_pow(a, 1 << t, n, k, (t << k)-hi) >= a)


def interval(n, k=400):
    """Compute an enclosure of 2**k times the binary logarithm of n."""
    if not (n > 0 and k >= 0):
        raise ValueError("Expected n > 0 and k >= 0")
    a = 1 << (2*k + 8)
    e = n.bit_length() - 1
    z = (a*n) >> e
    for _ in range(k):
        z = (z*z) // a
        e *= 2
        if z >= 2*a:
            z //= 2
            e += 1
    if n & (n-1) == 0:
        lo, hi = e, e
    else:
        lo, hi = max(0, e-1), e+2
    if not check_log(n, lo, hi, k):
        raise ArithmeticError("Log enclosure did not verify")
    return lo, hi

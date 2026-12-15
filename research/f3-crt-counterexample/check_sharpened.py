"""Exact numerical tests in Sharpened.md. Python standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

CLASSICAL = F(11, 6)
FARNAMFAR = F(209357544569848128, 114631769327023765)


def require(ok, name):
    if not ok:
        raise ValueError(name)


@lru_cache(maxsize=None)
def ln_bounds(x):
    """Rational enclosure by the odd-power series, reduced to [1, 2]."""
    require(isinstance(x, F) and x > 0, ("ln", x))
    if x < 1:
        lo, hi = ln_bounds(1 / x)
        return -hi, -lo
    if x > 2:
        lo, hi = ln_bounds(x / 2)
        a, b = ln_bounds(F(2))
        return lo + a, hi + b
    y = (x - 1) / (x + 1)
    term = y
    total = F(0)
    for i in range(18):
        total += 2 * term / (2 * i + 1)
        term *= y * y
    return total, total + 2 * term / (37 * (1 - y * y))


def upper(rows):
    return sum(k * ln_bounds(x)[int(k > 0)] for k, x in rows if k)


def binary(weight, x, end):
    # Tangent to weight*h at x, evaluated at end
    return [(-weight * end, x), (-weight * (1 - end), 1 - x)]


def test_law(c_max, p, v, direction):
    # (1-2v)h(p) + 2v h((1-p)/2) - [h(p)+(1-p)ln 2]/c_max < 0
    y = (1 - p) / 2
    rows = binary(1 - 2 * v - 1 / c_max, p, p) + binary(2 * v, y, y)
    rows.append((-(1 - p) / c_max, F(2)))
    require(upper(rows) < 0, ("test law", p, v))
    if direction < 0:
        slope_test = binary(2, p, p) + binary(-2, y, y)
        slope_test += binary(-1, p, p) + [(-(1 - p), F(2))]
        require(upper(slope_test) < 0, ("slope magnitude", p))
    # Prove the sign of the slope using monotonicity of h on [0,1/2].
    require((y - min(p, 1 - p)) * direction > 0, ("slope", p, direction))


def power_bounds(x, power):
    """Bracket x^power by raising positive rationals to integer powers."""
    require(0 < x < 2 and 1 < power < 2, ("power input", x))
    n, d = power.numerator, power.denominator
    scale = 10**12
    left, right = 0, 4 * scale
    while right - left > 1:
        mid = (left + right) // 2
        if F(mid, scale)**d <= x**n:
            left = mid
        else:
            right = mid
    lo, hi = F(left, scale), F(right, scale)
    require(lo**d <= x**n <= hi**d, ("power bracket", x))
    return lo, hi


def tangent(v, high, power, K, q, w=None, z=None, lam=F(0), restricted=False):
    a = 1 - 2 * v
    b = a + v * q
    if z is None:
        z = b
    if w is None:
        w = F(0) if restricted else q / 2
    require(0 < v < F(1, 2) and 0 < q < 1 and 0 < z < 1, "interior")
    require((w == lam == 0) if restricted else (0 < w < q and lam >= 0), "w")
    curve = lam * power * (power - 1) * power_bounds(K / 2, power)[1]
    require(curve < F("0.25") and a > F("0.125") and a + v > F("0.25"),
            "concavity")
    lo, hi = power_bounds(K * z / 2, power)
    corners = [(0, 0), (1, 0)] if restricted else [(0, 0), (1, 0), (1, 1)]
    margins = []
    for (Q, W), Z in product(corners, [0, 1]):
        B = a + v * Q
        rows = [(F(1), K), (-1, F(2)), (B, z), (1 - B, 1 - z)]
        rows += binary(a, (1 - q) / 2, F(1 - Q, 2))
        rows += [(-v * (1 - Q), 1 - q), (-v * (Q - W), q - w)]
        if not restricted:
            rows.append((-v * W, w))
        linear = (b / z - (1 - b) / (1 - z)) * (Z - z)
        coeff = lam * (1 + power * (Z - z) / z)
        result = upper(rows) + linear + coeff * (hi if coeff >= 0 else lo) + lam * (high - v - W)
        require(result < -F(1, 1000000), ("tangent", v, K, Q, W, Z))
        margins.append(result)
    print(f"v={v}, K={K}, {len(margins)} vertex tests below -1/1000000")
    return len(margins)


def main():
    require(F(7, 4) < F(42, 23) < FARNAMFAR < CLASSICAL, "exponent order")
    test_law(CLASSICAL, F(".82"), F(".43296"), -1)
    test_law(FARNAMFAR, F(".80"), F(".42925"), -1)
    test_law(FARNAMFAR, F(".02"), F(".2753"), 1)
    tests = 0
    mid = F(".425")
    for left, right, power, uniform, limit, q_left, split, tilted, q0_left, q0_right in [
        (F(3, 11), ".43296", CLASSICAL, "2.2675", "2.4937", ".528288",
         (".47340854", ".20114470", ".38270532", ".12866751"),
         (".45928045", ".19576680", ".36237526", ".12866751"),
         ".391154", ".215802"),
        (".2753", ".42925", F(42, 23), "2.2728", "2.5059", ".529146",
         (".47283778", ".20573296", ".37788042", ".11095143"),
         (".46569188", ".20291966", ".36740602", ".11095143"),
         ".390628", ".224482")
    ]:
        low, high = F(left), F(right)
        require(low < mid < high and split[-1] == tilted[-1], "affinity")
        tests += tangent(low, high, power, F(uniform), F(q_left))
        tests += tangent(mid, high, power, F(uniform), F(".475049"))
        tests += tangent(mid, high, power, F(uniform), *map(F, split))
        tests += tangent(high, high, power, F(uniform), *map(F, tilted))
        tests += tangent(low, high, power, F(limit), F(q0_left), restricted=True)
        tests += tangent(high, high, power, F(limit), F(q0_right), restricted=True)
    require(tests == 64, "vertex count")
    require(5**177 > F("2.2728")**177 * 4**100, "cap")
    print("Passed 3 test laws, 64 vertex tests and the cap comparison.")


if __name__ == "__main__":
    main()

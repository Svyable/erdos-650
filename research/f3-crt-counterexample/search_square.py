"""Heuristic for SquareBound. Run with Python and NumPy. No proof depends on it."""
import numpy as np


def search(n, rng):
    gaps = np.arange(n)
    p = rng.dirichlet(np.full(n, 2.0))
    j = rng.integers(n - gaps)
    i = j + gaps
    for _ in range(65):
        u = p**0.66
        # Use the reflected pair for negative gaps. Count the diagonal once.
        w = u[i] * u[j] * (1 + (gaps > 0))
        bins = np.bincount(i + j, w, minlength=2 * n)
        for d in rng.permutation(n):
            bins[i[d] + j[d]] -= w[d]
            a = gaps[:n - d]
            z = u[a] * u[a + d] * (1 + (d > 0))
            # Exact coordinate maximizer at fixed p in real arithmetic.
            k = np.argmax(z * (2 * bins[2 * a + d] + z))
            j[d], i[d], w[d] = k, k + d, z[k]
            bins[2 * k + d] += z[k]
        value = bins @ bins
        if value > 1.000000001:
            raise RuntimeError(("candidate requiring exact recheck", value, j, p))
        # Normalize the endpoint contributions to the logarithmic gradient.
        t = w * bins[i + j]
        p = (np.bincount(i, t, n) + np.bincount(j, t, n)) / (2 * value)
        if max(p) > 0.999999:
            break


if __name__ == "__main__":
    rng = np.random.default_rng(650)
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 25, 30, 40):
        for _ in range(100):
            search(n, rng)
        print(n, "points, 100 starts, no candidate above 1 + 1e-9")

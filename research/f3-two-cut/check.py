"""Independent exact-rational matching and geometry controls."""
from fractions import Fraction
from random import Random

def require(test, evidence):
    if not test:
        raise AssertionError(evidence)

def neighbors(a, n, x, scale=3):
    return [b for b in range(1, int(x + scale*n) + 1)
            if x < b < x + scale*n and b % a == 0]

def check_capacity(A, n, x):
    if len(A) >= 2:
        G = set().union(*(neighbors(a, n, x) for a in A))
        require(8*len(A) <= len(G)**2, ("neighborhood square", A, n, x, G))

def match(A, n, x, scale=3):
    owner = {}
    def augment(a, seen):
        for b in neighbors(a, n, x, scale):
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = a
                return True
        return False
    return sum(augment(a, set()) for a in A)

def main():
    profiles = []
    for s in range(11):
        for l in range(11):
            for m in range(11):
                for r in range(11):
                    if l+m+r < s and s <= l*m and s <= m*r+1:
                        profiles.append((s, l, m, r))
    require(profiles == [(10, 2, 5, 2)], profiles)
    g = {10, 11, 12, 13, 15, 19, 27, 43, 44}
    require(all(2*t-11 in g for t in [12, 13, 15, 19, 27]), g)
    require(11+3*(12-11) not in g, "missing-multiple negative control")
    require(2*10 <= 4*5+1 and not (10 <= 4*2 and 10 <= 4*3+1),
            "pooled capacities negative control")
    exhaustive = 0
    for n in range(11):
        A = tuple(range(1, n+1))
        for k in range(1, 3*n+4):
            for frac in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3)):
                x = k+frac
                require(match(A, n, x) == len(A), (A, n, x))
                check_capacity(A, n, x)
                exhaustive += 1
    rng = Random(65010)
    random_cases = 0
    for n in (11, 12, 20, 50, 100):
        for _ in range(60):
            A = tuple(sorted(rng.sample(range(1, n+1), 10)))
            x = Fraction(rng.randint(3, 3000), 3)
            require(match(A, n, x) == 10, (A, n, x))
            check_capacity(A, n, x)
            random_cases += 1
    boundary_cases = 0
    for n in range(1, 31):
        x = 4*n
        require(neighbors(n, n, x) == [5*n, 6*n], (n, x))
        require(neighbors(n, n, x+Fraction(1, 2)) == [5*n, 6*n, 7*n],
                ("endpoint perturbation", n))
        require(neighbors(n, n, x, 1) == [], "length-N falsifier")
        boundary_cases += 1
    require(match((), 0, Fraction(1)) == 0, "empty set at N=0")
    require(8 > len(neighbors(1, 1, Fraction(1)))**2,
            "singleton falsifier for unrestricted square bound")
    for n in (11, 20, 50, 100):
        check_capacity(tuple(range(1, n+1)), n, Fraction(3*n+1, 2))
    print(f"PASS: {exhaustive} small-universe windows, "
          f"{random_cases} large ten-element sets, {boundary_cases} strict endpoint pairs; "
          "unique deficient profile; neighborhood square bound; "
          "closure, pooled-count and singleton falsifiers")

if __name__ == "__main__":
    main()

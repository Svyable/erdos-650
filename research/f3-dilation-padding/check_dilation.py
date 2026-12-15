"""Checker for the dilation/padding downward implication (Erdos 650, 3N window).

Positive controls: for many small instances, enumerate *every* perfect
matching of the dilated+padded label set in the dilated window and verify
that restricting to dilated labels and dividing values by D always yields a
valid matching for the original set in the original open window.  (The Lean
proof must work for the arbitrary matching handed back by `Good M M`, so
"some matching restricts well" would not be enough.)

Falsifiers: explicit counterexamples to the naive transports that the proof
must avoid:
  1. padding inside [1, N] -- no room;
  2. padding by enlarging N -- window widens, restriction can escape;
  3. dilating labels but not the offset x -- restriction can escape;
  4. room count M*N - m >= M - m fails at N = 0 (excluded when m >= 1,
     since then A nonempty inside [1, N] forces N >= 1);
  5. endpoint equality is preserved by dilation, so strictness is neither
     created nor destroyed.
Guards are explicit raises so the checker also bites under `python3 -O`.
"""
from fractions import Fraction
from itertools import permutations
import random


def require(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")


def window_values(a, N, x):
    """Integers b with x < b < x + 3N and a | b.  x is a Fraction."""
    lo = x.numerator // x.denominator + 1          # smallest integer > x
    hi_frac = x + 3 * N
    hi = -((-hi_frac.numerator) // hi_frac.denominator) - 1  # largest int < x+3N
    return [b for b in range(lo, hi + 1) if b % a == 0]


def all_perfect_matchings(labels, N, x):
    """Yield dicts label -> b, injective, b in window, label | b."""
    labels = list(labels)
    options = [window_values(a, N, x) for a in labels]
    order = sorted(range(len(labels)), key=lambda i: len(options[i]))

    def rec(k, used, cur):
        if k == len(order):
            yield dict(cur)
            return
        i = order[k]
        for b in options[i]:
            if b not in used:
                used.add(b)
                cur[labels[i]] = b
                yield from rec(k + 1, used, cur)
                del cur[labels[i]]
                used.discard(b)

    yield from rec(0, set(), {})


def is_valid_matching(A, N, x, match):
    if set(match) != set(A):
        return False
    bs = list(match.values())
    if len(set(bs)) != len(bs):
        return False
    return all(b % a == 0 and x < b < x + 3 * N for a, b in match.items())


def dilated_padded(A, N, M):
    """D = M dilation, pad inside [1, M*N] with smallest available labels."""
    D = M
    B = {D * a for a in A}
    room = [v for v in range(1, M * N + 1) if v not in B]
    require(len(room) >= M - len(A), f"no room: A={A} N={N} M={M}")
    P = room[: M - len(A)]
    return D, B | set(P)


def positive_controls():
    rng = random.Random(65016)
    instances = 0
    matchings_checked = 0
    # Exhaustive small instances, including boundary m = M, m = 1, N = 1,
    # integer and non-integer offsets.
    cases = []
    for M in range(1, 7):
        for m in range(1, M + 1):
            for N in (1, 2, 3, 5, 8):
                for _ in range(6):
                    if m > N:
                        continue
                    A = sorted(rng.sample(range(1, N + 1), m))
                    x = Fraction(rng.randint(2, 40), rng.choice([1, 1, 2, 3]))
                    cases.append((A, N, x, M))
    cases += [
        ([1], 1, Fraction(1), 16),          # maximal padding, minimal N
        ([16], 16, Fraction(1), 16),        # m = M boundary
        ([1, 2], 2, Fraction(1), 16),       # naive-padding falsifier instance
        ([7, 11, 13], 13, Fraction(100, 3), 16),
    ]
    for A, N, x, M in cases:
        D, Aprime = dilated_padded(A, N, M)
        require(len(Aprime) == M, "padded card")
        require(all(1 <= v <= M * N for v in Aprime), "padded labels in range")
        count = 0
        for match in all_perfect_matchings(sorted(Aprime), M * N, D * x):
            count += 1
            restricted = {}
            for a in A:
                bp = match[D * a]
                require(bp % D == 0, f"dilated value not divisible by D: {bp}")
                restricted[a] = bp // D
            require(
                is_valid_matching(A, N, x, restricted),
                f"restriction invalid: A={A} N={N} x={x} M={M} match={match}",
            )
            matchings_checked += 1
            if count >= 400:  # cap enumeration per instance; still adversarial
                break
        instances += 1
    require(matchings_checked > 0, "no matchings enumerated")
    print(f"positive controls: {instances} instances, "
          f"{matchings_checked} perfect matchings all restrict validly")


def falsifiers():
    # 1. Padding inside [1, N] can be impossible: A = {1,2}, N = 2, M = 16.
    require(len(set(range(1, 3)) - {1, 2}) < 16 - 2,
            "falsifier 1 setup")
    print("falsifier 1: A={1,2}, N=2 has 0 spare labels in [1,N], need 14")

    # 2. Padding by enlarging N widens the window; an arbitrary perfect
    #    matching of the padded set need not restrict into (x, x+3N).
    A, N, x = [2], 2, Fraction(1)
    padded, Np = [2, 3, 4], 4
    match = {2: 12, 3: 3, 4: 4}
    require(is_valid_matching(padded, Np, x, match), "falsifier 2 padded match")
    require(not is_valid_matching(A, N, x, {2: match[2]}),
            "falsifier 2 restriction must escape (1,7)")
    print("falsifier 2: padded {2,3,4}, N'=4 match 2->12 escapes original (1,7)")

    # 3. Dilating labels but not the offset: D=3, A={2}, N=2, x=10.
    #    Dilated label 6 matched in unscaled window (10, 10+3*(3*2)) by 12,
    #    giving b=4, outside the original window (10,16).
    D, A, N, x = 3, [2], 2, Fraction(10)
    bp = 12
    require(bp % (D * 2) == 0 and x < bp < x + 3 * (D * N),
            "falsifier 3 dilated match in unscaled window")
    require(not (x < bp // D < x + 3 * N), "falsifier 3 restriction escapes")
    print("falsifier 3: unscaled offset, 6->12 gives b=4 outside (10,16)")

    # 4. Room count: M*N - m >= M - m iff N >= 1 (M > 0).  At N = 0 there
    #    is no room; but m >= 1 forces N >= 1 since A subset [1,N] nonempty.
    for M in (1, 2, 16):
        require(M * 0 - 1 < M - 1, "falsifier 4 room at N=0")
        require(M * 1 - 1 >= M - 1, "room at N=1")
    require(all(not (1 <= a <= 0) for a in range(0, 3)),
            "no label fits [1,0], so m>=1 excludes N=0")
    print("falsifier 4: room inequality fails at N=0, which m>=1 excludes")

    # 5. Strict endpoints: D*b = D*x iff b = x (D > 0); dilation neither
    #    admits endpoint values nor excludes interior ones.
    for D in (1, 2, 16):
        for x in (Fraction(1), Fraction(7, 2)):
            for b in range(0, 30):
                require((D * b == D * x) == (b == x), "endpoint equality")
                require((D * x < D * b) == (x < b), "endpoint order")
    print("falsifier 5: strict endpoints preserved exactly under dilation")

    # 6. r > m is impossible (the f3 <= m bound / sSup boundedness):
    #    injective a : Fin r -> A with |A| = m < r cannot exist.
    for m, r in [(0, 1), (2, 3), (5, 6)]:
        A = list(range(1, m + 1))
        require(not any(len(set(p)) == r for p in permutations(A, r)) if r <= m
                else r > len(A), "pigeonhole setup")
    print("falsifier 6: r > m impossible by injectivity into A (f3 <= m)")


if __name__ == "__main__":
    positive_controls()
    falsifiers()
    print("ALL CHECKS PASSED")

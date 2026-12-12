#!/usr/bin/env python3
"""Independent finite controls for the eleven-divisor 3N theorem.
This oracle computes actual multiples and augmenting paths, independently
of the Lean finite-set construction. It is not the universal proof.
Run normally and with python3 -O. No Python assert is used.
"""
from itertools import combinations
import json

def require(condition, detail):
    if not condition:
        raise RuntimeError(repr(detail))

def multiples(n, x, a):
    return [b for b in range(x + 1, x + 3*n) if b % a == 0]

def legal(n, u, v):
    gap = v-u
    if gap <= 0:
        return False
    if gap <= n:
        return u % gap == 0
    return gap <= 2*n and gap % 2 == 0 and u % (gap//2) == 0

def matching_exists(labels, nbrs):
    assigned = {}
    def augment(a, seen):
        for b in nbrs[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in assigned or augment(assigned[b], seen):
                assigned[b] = a
                return True
        return False
    return all(augment(a, set()) for a in labels)

def selected_pairs(n, x, a):
    ms = multiples(n, x, a)
    c = ms[0]
    exceptional = a == n and c == x+n
    good = not exceptional and n < 2*a and x+3*n <= c+3*a
    if exceptional:
        indices = [(0, 1)]
    elif 2*a < n:
        indices = [(i, i+1) for i in range(5)]
    elif 2*a == n:
        indices = [(i, i+1) for i in range(4)]
    elif good:
        indices = [(0, 1), (1, 2), (0, 2)]
    else:
        indices = [(0, 1), (1, 2), (0, 2), (2, 3), (1, 3)]
    require(len(indices)+2*good+4*exceptional+(2*a == n) == 5,
            ("cost", n, x, a))
    pairs = {(ms[i], ms[j]) for i, j in indices}
    require(len(pairs) == len(indices), ("internal pair duplication", n, x, a))
    require(all(legal(n, u, v) for u, v in pairs), ("pair legality", n, x, a))
    if good:
        require(len(ms) == 3 and x < ms[0] < x+n < ms[1] < x+2*n < ms[2] < x+3*n,
                ("strict thirds", n, x, a, ms))
    return ms, pairs

def check_low_grids():
    cases = 0
    minimum = None
    for n in range(1, 61):
        for a in range(1, n+1):
            if not 2*a < n:
                continue
            for x in range(3*n):
                c = a*(x//a+1)
                size = 6 if 3*n <= 7*a else 7
                points = [c+i*a for i in range(size)]
                require(x < points[0] and points[-1] < x+3*n,
                        ("grid outside interval", n, x, a, points))
                missing = sum(not legal(n, u, v) for u, v in combinations(points, 2))
                require(missing >= 6, ("missing-six failure", n, x, a, points, missing))
                minimum = missing if minimum is None else min(minimum, missing)
                cases += 1
    require(cases == 106575 and minimum == 6, ("grid counts", cases, minimum))
    sharp = [4, 8, 12, 16, 20, 24]
    require(sum(not legal(9, u, v) for u, v in combinations(sharp, 2)) == 6,
            "six-missing sharpness at N=9, a=4, x=0")
    return {"cases": cases, "minimumMissing": minimum, "sharpN": 9, "sharpA": 4, "sharpX": 0}

def check_hall():
    cases = g10 = max_cost = matching_cases = 0
    for n in range(1, 14):
        for x in range(3*n+1):
            nbrs, bits, costs = {}, [0], [0]
            all_pairs = set()
            for a in range(1, n+1):
                ms, pairs = selected_pairs(n, x, a)
                require(all_pairs.isdisjoint(pairs), ("cross-label pair collision", n, x, a))
                all_pairs.update(pairs)
                nbrs[a] = ms
                bits.append(sum(1 << (b-x-1) for b in ms))
                costs.append(len(pairs))
            unions = [0]*(1 << n)
            total_costs = [0]*(1 << n)
            for mask in range(1, 1 << n):
                low = mask & -mask
                a = low.bit_length()
                prev = mask ^ low
                unions[mask] = unions[prev] | bits[a]
                total_costs[mask] = total_costs[prev] + costs[a]
                size = mask.bit_count()
                g = unions[mask].bit_count()
                if size <= 11:
                    require(size <= g, ("Hall failure", n, x, mask, size, g))
                if size == 11:
                    labels = [a for a in range(1, n+1) if mask & (1 << (a-1))]
                    require(matching_exists(labels, nbrs), ("matching failure", n, x, labels))
                    matching_cases += 1
                if g == 10:
                    g10 += 1
                    max_cost = max(max_cost, total_costs[mask])
                    require(total_costs[mask] <= 39, ("pair capacity", n, x, mask, total_costs[mask]))
                cases += 1
    require((cases, g10, max_cost, matching_cases) == (605926, 3141, 22, 3598),
            ("Hall counts", cases, g10, max_cost, matching_cases))
    return {"nonemptySubsets": cases, "tenPointNeighborhoods": g10,
            "maxObservedPairCost": max_cost, "elevenLabelMatchings": matching_cases}

def check_floor():
    cases = 0
    for n in range(1, 14):
        for x in range(1, 3*n+1):
            for den in range(1, 6):
                for rem in range(den):
                    num = x*den+rem
                    for a in range(1, n+1):
                        old = set(multiples(n, x, a))
                        real = {b for b in range(x, x+3*n+1)
                                if num < b*den < num+3*n*den and b % a == 0}
                        require(old <= real, ("floor transport", n, x, a, den, rem))
                        if rem == 0:
                            require(old == real, ("strict integer endpoint", n, x, a))
                        cases += 1
    require(cases == 36855, ("floor count", cases))
    return {"exactRationalCases": cases}

def check_boundaries():
    left, middle, right = {0, 2, 4, 6}, {10, 11}, {14, 16, 18, 20}
    aps = {(0, 10), (2, 10), (4, 10), (6, 10), (2, 11), (4, 11), (6, 11)}
    require(len(left)+len(middle)+len(right) == 10 and len(aps) == 7, "seven AP count")
    require(all(u in left and v in middle and 2*v-u in right for u, v in aps), "seven AP coordinates")
    require(len({v-u for u, v in aps}) == 7, "seven AP distinct gaps")
    require(multiples(3, 3, 3) == [6, 9], "aligned endpoint")
    require(multiples(3, 4, 3) == [6, 9, 12], "unaligned endpoint")
    require((multiples(2, 1, 1)[0], multiples(2, 1, 1)[2]) ==
            (multiples(2, 1, 2)[0], multiples(2, 1, 2)[1]) == (2, 4),
            "strict half-threshold falsifier")
    short_labels = [6, 7, 8, 9]
    short = {a: [b for b in range(10, 18) if b % a == 0] for a in short_labels}
    require(sorted(set().union(*map(set, short.values()))) == [12, 14, 16],
            "short-window neighborhood")
    require(not matching_exists(short_labels, short), "short-window matching falsifier")
    require(matching_exists([], {}), "empty boundary")
    require(legal(4, 4, 8) and not legal(4, 6, 10), "half-label five-clique obstruction")
    half_points = multiples(2, 1, 1)
    half_missing = {(u,v) for i,u in enumerate(half_points) for v in half_points[i+1:]
                    if not legal(2,u,v)}
    require(half_missing == {(2,5),(3,5),(3,6)}, "strict small-divisor hypothesis")
    require(multiples(7,12,3) == [15,18,21,24,27,30], "seventh equals excluded endpoint")
    require(multiples(8,12,3) == [15,18,21,24,27,30,33], "seventh lies inside")
    return {"sevenAPSharp": True, "alignedAndUnaligned": True, "strictHalfThreshold": True,
            "shortWindowFalsifier": True, "emptySet": True, "halfLabelClique": True}

if __name__ == "__main__":
    print(json.dumps({"status": "PASS", "lowGrids": check_low_grids(), "hall": check_hall(),
                      "floor": check_floor(), "controls": check_boundaries()}, sort_keys=True))

#!/usr/bin/env python3
"""Finite regression only, not the proof of the unbounded theorem.
Run normally and with python3 -O; checks deliberately do not use assert.
"""
import json

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def multiples(n, x, a):
    return [b for b in range(x + 1, x + 3 * n) if b % a == 0]

def matching_exists(a_set, neighbors):
    assigned = {}
    def augment(a, seen):
        for b in neighbors[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in assigned or augment(assigned[b], seen):
                assigned[b] = a
                return True
        return False
    return all(augment(a, set()) for a in a_set)

def check_slots():
    counts = dict(endpoints=0, divisors=0, selectedPairs=0,
                  goodTriples=0, exceptional=0, endpointGood=0,
                  halves=0, anchorExclusions=0)
    for n in range(1, 121):
        for x in range(3 * n + 8):
            counts['endpoints'] += 1
            used = {}
            for a in range(1, n + 1):
                counts['divisors'] += 1
                ms = multiples(n, x, a)
                c = ms[0]
                exceptional = a == n and x % n == 0
                good = not exceptional and 2 * a > n and x + 3 * n <= c + 3 * a
                require(exceptional == (a == n and c == x + n), ('exceptional', n, x, a))
                if exceptional:
                    slots = [(0, 1)]
                elif 2 * a < n:
                    slots = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
                elif 2 * a == n:
                    slots = [(0, 1), (1, 2), (2, 3), (3, 4)]
                elif good:
                    slots = [(0, 1), (1, 2), (0, 2)]
                else:
                    slots = [(0, 1), (1, 2), (0, 2), (2, 3), (1, 3)]
                require(len(slots) + 2 * good + 4 * exceptional + (2 * a == n) == 5,
                        ('cost', n, x, a))
                for i, j in slots:
                    require(0 <= i < j < len(ms), ('slot', n, x, a, i, j))
                    pair = (ms[i], ms[j])
                    require(pair not in used, ('pair collision', n, x, a, used.get(pair), pair))
                    used[pair] = a
                    counts['selectedPairs'] += 1
                if good:
                    require(len(ms) == 3, ('exact-three', n, x, a, ms))
                    require(x < c < x + n, ('first-third', n, x, a))
                    require(x + n < c + a < x + 2 * n, ('middle-third', n, x, a))
                    require(x + 2 * n < c + 2 * a < x + 3 * n, ('last-third', n, x, a))
                    require(x + n not in ms and x + 2 * n not in ms, ('anchor', n, x, a))
                    counts['goodTriples'] += 1
                    counts['anchorExclusions'] += 2
                    if a == n:
                        counts['endpointGood'] += 1
                if exceptional:
                    require(ms == [x + n, x + 2 * n], ('exceptional-multiples', n, x, ms))
                    counts['exceptional'] += 1
                if 2 * a == n:
                    counts['halves'] += 1
    expected = dict(endpoints=22740, divisors=1807740, selectedPairs=8474278,
                    goodTriples=275489, exceptional=496, endpointGood=22244,
                    halves=11460, anchorExclusions=550978)
    require(counts == expected, ('slot-counts', counts, expected))
    return counts

def check_hall_and_floor():
    counts = dict(HallSubsets=0, independentAugmentingPathChecks=0,
                  realFloorCases=0, integerOpenEndpointControls=0)
    for n in range(1, 13):
        for x in range(2 * n + 4):
            neighbors = [[]] + [multiples(n, x, a) for a in range(1, n + 1)]
            bits = [sum(1 << (b - x - 1) for b in ns) for ns in neighbors]
            unions = [0] * (1 << n)
            for mask in range(1 << n):
                if mask:
                    low = mask & -mask
                    a = low.bit_length()
                    unions[mask] = unions[mask ^ low] | bits[a]
                size = mask.bit_count()
                if size > 10:
                    continue
                counts['HallSubsets'] += 1
                require(unions[mask].bit_count() >= size, ('Hall', n, x, mask))
                if size == 10:
                    aset = [a for a in range(1, n + 1) if mask & (1 << (a - 1))]
                    require(matching_exists(aset, neighbors), ('matching', n, x, aset))
                    counts['independentAugmentingPathChecks'] += 1
            for denominator in range(1, 6):
                for residue in range(denominator):
                    numerator = x * denominator + residue
                    upper = numerator + 3 * n * denominator
                    for a in range(1, n + 1):
                        counts['realFloorCases'] += 1
                        real = [b for b in range(x, x + 3 * n + 1)
                                if numerator < b * denominator < upper and b % a == 0]
                        require(set(neighbors[a]) <= set(real), ('floor', n, x, denominator, residue, a))
                        if residue == 0:
                            require(real == neighbors[a], ('integer-open-boundary', n, x, a))
                            counts['integerOpenEndpointControls'] += 1
    expected = dict(HallSubsets=212598, independentAugmentingPathChecks=2158,
                    realFloorCases=24180, integerOpenEndpointControls=8060)
    require(counts == expected, ('hall-counts', counts, expected))
    return counts

def check_negative_controls():
    ms1, ms2 = multiples(2, 1, 1), multiples(2, 1, 2)
    require((ms1[0], ms1[2]) == (ms2[0], ms2[1]) == (2, 4), 'half-threshold falsifier')
    ms = multiples(4, 1, 3)
    require(ms == [3, 6, 9, 12] and 1 + 2 * 4 in ms[:3], 'exact-three null')
    require(multiples(3, 3, 3) == [6, 9], 'aligned endpoint')
    require(multiples(3, 4, 3) == [6, 9, 12], 'nonaligned endpoint')
    aset = [6, 7, 8, 9]
    short = {a: [b for b in range(10, 18) if b % a == 0] for a in aset}
    require(sorted(set().union(*map(set, short.values()))) == [12, 14, 16], 'short union')
    require(not matching_exists(aset, short), 'short-window falsifier')
    require(matching_exists([], {}), 'empty-set boundary')
    require(35 + 2 * 5 + 4 + 1 == 50 and 35 <= 36, 'ten arithmetic boundary')
    require(45 + 2 * 5 == 5 * 11 and 2 * 45 == 10 * 9, 'eleven method boundary')
    return dict(halfThreshold=True, exactThreeNull=True, endpointPerturbation=True,
                shortWindow=True, emptySet=True, arithmeticOnlyFeasible=True,
                elevenMethodBoundary=True)

if __name__ == '__main__':
    result = {'status': 'PASS', 'slots': check_slots(),
              'hallAndFloor': check_hall_and_floor(),
              'controls': check_negative_controls()}
    print(json.dumps(result, sort_keys=True))

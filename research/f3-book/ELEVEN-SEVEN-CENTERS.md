# Eleven triples and seven centers with both extreme corners missing

**Research direction and upper/lower-bound pincer design: Sven Hardy Benson (Svyable).**

In the strict open-3N lower-bound argument, consider a deficient 16-label packet with band inventories (4,7,4), eleven center-single extracted triples and seven distinct extracted centers. If neither extreme-difference corner is occupied, this case is impossible. The six-center translated case was already excluded in [MIDDLE-BAND.md](MIDDLE-BAND.md). This is a written reduction with a finite symbolic real-linear certificate, not a Lean proof and not the full Book lower bound.

## Why there are eight shapes

Eleven occupied cells at seven centers require at least four equal-sum pairs. Of five holes, the two extreme-difference corners contribute zero. The other holes must split 2+1 into difference fibers, each with its one occupied partner; one three-hole fiber with an occupied partner would give translated pools and six centers, already excluded, while three holes with no partner provide just three pairs. Therefore exactly four midpoint collisions occur, all disjoint as sets of occupied cells (multiplicities 2,2,2,2,1,1,1). This ensures that the four crossed pairs do not share a cell.

The two holes plus occupied partner in the larger fiber form a three-index partial translate. Their three crossed pairs occupy its six off-diagonal cells. Neither extreme hole can be inside this 3×3: the off-diagonals are occupied and the three diagonals share a non-unique difference. The omitted row and column must therefore both be first or both last (each extreme hole must be covered). Reflect the real-window geometry if needed to omit the final row and column; the test uses progression spacing, not the phase of the multiples, and there is no aligned N because all seven centers are in use. Use coordinates A=(0,a,b,c), right pool T+B with B=(0,a,b,e), a>0, b>a, c>b, e>b. Let k∈{0,1,2} denote the occupied diagonal of the 3×3. Use zero-based grid indices.

The last hole H is one of (1,3),(2,3),(3,1),(3,2),(3,3). It must have an occupied equal-difference partner P whose crossed cells are occupied and are not among the already-paired six off-diagonals. Test only row/column-distinct pairs. Sixteen entries meet this index test before ordering. The ordering and 2+1 split leave the following, fully reproducing the eight shapes. To verify the small index test: for each H,k construct the occupied set as the six off-diagonals plus (k,k), and all cells involving index 3 except the two extreme corners and H. Then enumerate P and check that both crosses are in the occupied set minus the six off-diagonals; equate the differences. H=(3,3) with a diagonal partner would give e=c, merging the fibers, so discard it.

| Type | H | P | Relation | k |
|---|---|---|---|---|
| 0 | (3,3) | (1,2) | e=c+b−a | 0,1,2 |
| 1 | (3,3) | (2,1) | c=e+b−a | 0,1,2 |
| 2 | (2,3) | (1,2) | e=2b−a | 2 |
| 3 | (3,2) | (2,1) | c=2b−a | 2 |

## Exact symbolic port test

Use the occupied sums S=A_i+B_j (no T), giving doubled actual middle marks T+S. Retain all eight distinct formal sums before substitution; the shape relation creates the fourth collision. A repeat with first two middle sums s,t has doubled step d₂=t−s>0. Let n be its number of middle hits, 2≤n≤4 by the [short-step cut](https://github.com/Svyable/erdos-650/blob/c603f18398c53ef153543fcc2f6a20fcca7bc7cd/research/f3-book/SHORT-STEP.md): step ≥3N/10. Its preceding left mark and following right mark must exist and be outer marks, since a repeat cannot have step N. If they have indices l,r, their equations are
    T = 2 A_l + d₂ − s,
    s+n d₂−T−2 B_r = 0.
For every occupied difference v=B_j−A_i, impose
    T > 2c+v,
    2d₂ ≥ T+3v−2e.
Indeed T−c>N by the band gap and T+v≤2N from extraction. Also the endpoint gaps sum to 3N−T−e, so d₂≥3N−T−e. Finally d₂≥2a,2(b−a),2(c−b),2(e−b) from the consecutive outer marks, and include strict ordering and the type relation. No need to assume a finite grid or check actual divisibility: dropping those requirements only overcounts.

For each shape, test 8×7×4×4×3=2688 templates. Store the two equalities (shape relation and outer equation) and substitute T using the left port. Vectors are integer coefficients of (a,b,c,e). Eliminate equalities using a positive pivot, replacing row w by p_i w−w_i p. For inequalities eliminate each variable by pairing opposite signs with positive multipliers; use strict if either input was strict, and reject only if it produces strict 0>0. An inequality involving a variable on just one side disappears with that variable. Divide vectors by positive gcd and deduplicate, keeping strict rows over equal weak rows. Exact arithmetic only; the completed replay described here used safe-integer coefficient vectors. This test intentionally did **not** require all additional middle hits to be in S, so survivors are an upper bound.

Surviving **distinct ordered first-middle pairs** (s,t), after dropping duplicate port choices:

- Type 0, k=0: (0,a+e),(0,b+e),(0,a+c),(0,b+c),(a,b+e). For (0,a+e) and (0,b+c), all feasible ports have n=3. Both fail because their third sum 2t is greater than the maximal sum b+e: respectively e+2a>b, and b+2c>e using e=c+b−a. Leaves 3.
- Type 0, k=1 or 2: (a,b+e). Capacity 1 each.
- Type 1, k=0: (0,a+e),(0,b+e),(0,a+c),(0,b+c). Capacity 4.
- Type 1, k=1 or 2: none.
- Type 2, k=2: (a,c+e). Capacity 1.
- Type 3, k=2: (a,b+e),(a,c+e). Capacity 2.

Each repeat label uses a different doubled step, hence a different pair. The largest capacity is four. Seven used centers means no aligned N, so 16−11=5 repeats needed. Contradiction. This is a small real-linear certificate, not a sweep over N, x or integer coordinates. Separate integer sampling across the eight shapes also found zero feasible repeats against full finite menus; that stronger observation is not a claimed theorem.

## Replay and scope

An independent enumeration using the two linear equalities as pairs of weak inequalities reproduced all 16 index candidates, the eight surviving shapes, and the pre-cleanup ordered-pair capacities in table order (5,1,1; 4,0,0; 1; 2). The n=3 qualification was also reproduced for the two discarded pairs. The largest corrected capacity is four. This computation checks a finite template list over real coefficient constraints; it does not bound the values of N, x or the marks.

Remaining slices include both extremes occupied with five centers, the maximum corner alone missing, and ten or fewer extractions. The kernel-certified threshold from #135 does not depend on this note.

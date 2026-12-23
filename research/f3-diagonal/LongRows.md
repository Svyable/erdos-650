# Cutting at the middle of an open 3N window

We use integer offsets in (0,3N) from X. A label is **mixed** if it has two consecutive hits in [N,2N]. The closed band keeps both cut marks in play. An exact-three row has all three hits strictly inside the three successive bands. A row with extra hits can also supply a consecutive triple there. Call such a chosen triple a through-row.

## The tight grid

For the notation and four-row count see [the grid proof](README.md). Put q = |E|, m = |S| and let T be *all* differences in L × R. Write n = |T| − q. The diagonal charge H satisfies

    H + q + n = |L| |R|.

If 1 ≤ q ≤ 15 and |L| + m + |R| ≤ q, the grid inequality forces equality. The same five collision tangents, now with 4(H+q+n) ≤ (q−m)², give q = 15, m ∈ {3,4,5} and n ≤ 2. For any two sum fibers of total size k the separate tangents give

    C ≥ t(q−k) − (m−2)t(t+1)/2 + jk − j(j+1).

Two consequences of the integer bounds are used below.

* At least one of any two fibers has more than n cells.
* If n ≥ 1 and 2k+2 ≤ |L|+|R|, then n = 1 and 2k+2 = |L|+|R|.

For any two occupied sums, cross a fixed cell of one fiber with every cell in the other. The crossed differences differ by the sum gap. If this gap exceeds the width of the occupied differences, one crossing is outside the occupied interval. Take the larger crossing when above the upper bound and the smaller otherwise. Each branch is injective, and their images are disjoint. Both fibers would fit within n unused differences. This proves the diameter bound. All listed sums occur since deleting an empty one contradicts the grid inequality.

## One exceptional row

Suppose the other rows supply through-triples. Any deficient cover is tight on those triples, so has 16 labels and 15 marks and no cut marks. Use the first and last middle hits b,c of the exceptional step a. If they coincide, a consecutive triple crosses the bands and the grid inequality finishes. Otherwise c−b ≥ a and c−b+2a > N. The diameter bound on doubled centers gives

    c−b ≤ largest through-step − smallest through-step < N/2.

Thus c−b < 2a, so c = b+a and a > N/3. This alone excludes an exact-three core, whose steps exceed 3N/4.

The exceptional row contains b−2a through b+3a. Using the triple centered at b with jump 2a forces that jump to be present already. Another hit on either side would allow a jump of 3a across the bands, impossible since 3a > N. Thus there are exactly six hits, 7a ≥ 3N and some through-step f satisfies N/2 < f ≤ N−a.

Write k for the total multiplicity at b and c. Their left projections are disjoint since the first lies below 2b−2N and the second at or above c−N. Their right projections are disjoint by reflection. At least one of b−2a,b−a is unused by these projections on the left. Otherwise the only possible steps there are both 2a. The right side likewise reserves one of b+2a,b+3a. Thus 2k+2 ≤ |L|+|R|.

The extreme difference 5a > 2N forces n ≥ 1. The second tight-grid consequence forces n = 1 and exactly one reserved position on each side. There can be only one pair with difference above 2N. Indeed two such pairs of equal difference at different positions give a still larger crossing.

The row of step f has a hit on each side of its chosen triple because 3f < 2N. Its outer difference 4f exceeds 2N. Thus its five hits share both endpoints with the six hits and 4f = 5a. Its two inner outer-band hits are distinct from the reserved positions and hence must project from b or c. The only possibilities have the same step 3a−f at two different centers, contradicting distinct steps.

## Exactly two mixed rows — written reduction

Here the geometric argument is written separately from the Lean arithmetic check. Take q ≤ 16 labels with exactly two mixed rows, and assume at most q−1 marks. Let u = q−2. Every other label supplies a through-triple by taking its first hit strictly after N as center. If u = 0 there is no deficit since even a single row has at least two hits. Otherwise u ≤ 14, so the strict grid bound gives at least u+1 marks. Equality follows, every mark is used by these triples, and there are no cut marks. This remains true for every valid choice of triples from the covered marks with distinct steps at most N.

Write l,m,r for the open-band sizes and s = l+r = u+1−m. Each of the two mixed rows has extreme middle hits b,c. Select these two sum fibers (doubled centers) and let k be their combined multiplicity. Both are nonempty. Use n,H as above, so 4(H+u+n) ≤ s². Use the global and separate tangents and C ≤ 2H, improved to 5C ≤ 8H for m ≤ 4.

### A wide pair

If c−b ≥ N/2, every left projection at b crossed with any right projection at c gives a difference strictly above 2N, since those coordinates are respectively below 2b−2N and above 2c−N. These differences take at least k−1 distinct values by traversing the two sorted sets in opposite directions. Hence n ≥ k−1.

For m = 5 the four-vertex bound also drops to four edges. Five edges would realize five distinct sums, including both selected centers. Their two edges cannot share a vertex because the other coordinates would differ by at least N in one open band. They cannot have any edge between them either, since its crossings would include a difference above 2N. This rules out five edges. Summing the four-vertex bound over five vertices as before therefore gives 5C ≤ 8H also for m = 5. The arithmetic rules out this case.

### Two narrow pairs

For each mixed row c−b < N/2 implies c=b+a and N/3 < a < N/2, as before. Its full first-to-last difference is at least 3N−2a > 2N. Thus n ≥ 1.

If the pairs share a middle mark, then n ≥ 2. Otherwise their extreme outer pairs coincide by the unique-overlong-pair argument. The shared middle mark is the first middle hit of both rows or the last of both, since b < N+a < 3N/2 and c > 2N−a > 3N/2. For a shared first middle hit, its distance from the common first outer hit is either two or three steps. Indeed b−2a > 0 and b−4a < N−3a < 0. Equality of those distances would require equal steps or a ratio of 3/2, both impossible in the open step range. Reflect for a shared last middle hit.

If jump 2a is fresh, insert the triple centered at b with that jump, using b−2a and b+2a. It crosses the three bands and its valid neighbors are covered by the original progression. The other mixed step is below N/2, so it is distinct. The one-exception theorem now gives a contradiction. Thus 2a is already a through-step. For each mixed row its doubled step may independently be represented by a triple centered at either b or c. Both triples and any neighbors they require belong to the original row. Only coverage, distinct steps and the band inequalities enter the grid count.

The projection argument reserves one place per side for each selected pair, so 2k+2 ≤ s. If the pairs are disjoint choose k to be the larger total. Then m ≥ 4 and u ≤ 2k+(m−4)⌊s/2⌋ because every other fiber has size at most min(l,r). The arithmetic rules this out even for n = 1. For intersecting pairs we have n ≥ 2, and the arithmetic leaves only u = 14 and m = 4 or 5, with k ≤ 4 and C ≤ 18 when m = 5. This holds for either pair and every switched representation.

The pairs are distinct since their spans are their distinct steps. Switch both doubled steps to the common center. Its multiplicity is at least three, since switching both away still leaves every center used. Both other centers must then have multiplicity one and the common center exactly three. With four centers the last would need nine cells. With five centers the other two together need nine, giving at least 3+6+10 = 19 collisions, again impossible.

## Remaining case

The written reduction stops at three or more mixed rows. There the through-core need no longer use every mark, and switching one row leaves more than one exceptional row. The existing computational closure is a separate proof.

# The middle-band cut for the open-3N Book proof

Status: written reduction, not a kernel proof or submission. This narrows the long-label wall in [#144](https://github.com/Svyable/erdos-650/pull/144). It does not change the independently checked threshold in #135.

Fix (N\ge1), a real (x\ge1), distinct labels (1\le d\le N), and their full sets of multiples in (x,x+3N). Partition the marks into (L=(x,x+N]), (M=(x+N,x+2N]), and (R=(x+2N,x+3N). Call a label *center-single* if it has just one hit in (M). Every label hits (M), because (d\le N).

## Keep the center, not the row length

Let (b) be the single middle hit. Then (b-d>x); if (b-d>x+N), it would be another middle hit, so (b-d\in L). Also (b+d>x+2N), or it too would be another middle hit. And (b+d\le x+3N), with equality possible only for (d=N), (b=x+2N), i.e. (x) an integer multiple of (N). Except for that one aligned label, the three consecutive marks (b-d,b,b+d) therefore hit the three bands. Any extra hits in the outer bands are immaterial. The outer cell has sum (2b) and difference (2d) as in the pure-three proof; differences remain injective.

At alignment, omit label (N) from the triple extraction. Its mark at (x+2N) cannot belong to any extracted triple: if (d<N) hits this seam, it also hits (x+2N-d\in M). Thus alignment costs one label but saves one unused mark. This argument works directly for real (x), without changing endpoints.

## Backward from a Hall deficit: an explicit overlap budget

Let (q\le16) be the number of labels in a deficient family and (r) the number with two or more middle hits. Let (e=1) if the aligned exceptional label is present, and (e=0) otherwise. The (q-r-e) extracted triples need at least (q-r-e) distinct marks by the separated sum–difference bound. For 14–16 triples use the written pure-three argument; for 1–13 use the pair capacities and the collision inequality below. Zero triples need no argument.

There are at most (q-1) marks overall. Outside the extracted triples and the reserved seam mark (when (e=1)), there are at most (r-1) marks. In particular, (r=0) is impossible. When (r=1), the offending row must lie entirely inside the extracted triples' mark set (plus the seam mark, if reserved). More generally, it is enough to show that the middle-multiple rows require at least (r) distinct other marks. **No need to rule out long labels whose repetitions are only in the outer bands.**

A further cheap exclusion is (\operatorname{diam}(M_{\rm marks})<G), where (G) is the largest empty gap between consecutive marks or between a window endpoint and the nearest mark. Every full step is at least (G), whereas any twice-hit middle band requires a step no greater than its mark diameter. A sharper necessary condition is that a middle-multiple step occur as a positive difference of middle marks, also lie in ([G,S/3]) where (S) is total mark span, and occur as a crossing difference at *both* seams. A middle-multiple step cannot be the aligned exception, so it hits all three bands and has at least four hits.

## Exact finite controls and Lean handoff

For 1–13 separated triples, use Section 2 of the [pure-three write-up](https://github.com/Svyable/erdos-650/blob/bf74962e3a9d46df6188d4e105b8827b22640182/research/f3-pure-three-threshold/README.md). Assuming deficient pool sizes (l+m+r<q), reflect so (l\le r). The three pair capacities (q\le\min(lm,lr,mr)) and the inequality (2tq\le l(lr-q)+mt(t+1)) for (0\le t\le q) leave zero triples of pool sizes, as the following exact arithmetic control checks:

```python
for q in range(1, 14):
    for l in range(1, q):
        for m in range(1, q-l):
            for r in range(l, q-l-m):
                if q <= min(l*m,l*r,m*r):
                    assert any(2*t*q > l*(l*r-q)+m*t*(t+1) for t in range(q+1))
```

The center/endpoint extraction was separately checked on 40,248 center-single rows with (1\le N\le45), half-integer endpoints (1\le x\le2N), excluding the exceptional aligned label. This includes 19,706 rows with extra hits and 598 rows in aligned windows. This check is not a substitute for the four inequalities above.

First Lean declarations: center-single triple extraction, the unused aligned seam, then the overlap budget conditional on the abstract separated sum–difference theorem. First mathematical survivor to test: exactly one middle-multiple label, with its whole progression trapped in the extracted mark set. Do not use the 17-label long sweep as evidence for closure over at most 16 labels. No Palomar or FC submission until the proof and exact statement are independently replayed.

## Payoff on the hard (4,7,4) geometry

For extraction into four left and four right marks, use the crossed-corner count from FOUR-CORNER.md. If there were at least 13 extracted triples, keep exactly 13, leaving three holes in the rectangle. The crossed equal-sum pairs number at most `3 + choose(3,2) = 6`, since each must cross to an equal-difference pair containing a hole, and each hole has at most one occupied partner in its difference fiber. With seven possible center marks that allows at most 13 triples (14 would leave two holes, allowing at most three crossed pairs, while needing at least seven). If the aligned label is present, its upper seam is unavailable to the triples, leaving only six centers. Then 13 triples need at least seven equal-sum pairs, exceeding six.

Thus 16 labels on a (4,7,4) mark inventory require **at least three labels with repeated middle hits in either alignment regime**: at most 13 extracted triples without the exception, or at most 12 extracted triples plus the one aligned exception. Outer-band repetitions alone cannot supply these three. This is a written obstruction, not the elimination of the profile.

## Eleven extracted triples on the hard (4,7,4) profiles

**Written result, not Lean-checked.** If 16 distinct labels in the strict open-3N window have an inventory of exactly four left, seven middle and four right marks, at most eleven labels give extracted center-single triples. Thus at least five labels repeat in the middle, or at least four if the aligned label is present. The crossed-corner and upper/lower-bound pincers are Sven Hardy Benson's research direction.

**Cross the collisions.** Write an occupied outer cell as (a,b), with midpoint (a+b)/2 and step (b−a)/2. Its step is >N/2: otherwise, to avoid both neighboring multiples in the middle band, its midpoint would have to be at once ≤x+N+d and >x+2N−d. The differences of occupied cells are distinct. Crossing the two cells of an equal-sum pair gives a pair of equal-difference cells, at least one a hole. Crossing is an involution on the unordered pairs at issue, hence injective. Each difference fiber has size ≤4; if it contains h holes, its pair capacity is at most C(h,2)+h if h≤3 and C(4,2) if h=4. The second term counts pairing each hole with the single possible occupied cell. With 0, 1, 2, 3 or 4 holes the respective maximal capacities are 0, 1, 3, 6 and 7. Each extreme-difference corner is alone in its fiber, so a hole there contributes nothing.

Fourteen or more triples are excluded (keep 14, which on seven centers need at least seven colliding pairs, but leave just two holes). Thirteen need at least six collisions on seven centers and seven collisions on six centers, so use all seven centers and occupy both extreme corners. Twelve triples on five or fewer centers need at least nine collisions, so use six or seven centers; on seven they still need five collisions, so the two extreme corners cannot both be missing. These lower bounds follow by balancing the multiplicities across the available centers.

**Both extreme corners occupied.** Write the outer marks as a₁<⋯<a₄<b₁<⋯<b₄. The two extreme differences are b₄−a₁ (the total span) and b₁−a₄. The occupied maximum is ≤2N, so the two empty endpoint gaps sum to ≥N. Every label's step is at least each empty endpoint gap, hence ≥N/2. The occupied minimum is >N, so the outer diameters sum to <N and the extracted centers span <N/2. If all seven centers are used, none of the labels can repeat in the middle, contradicting the at least three repeat labels forced by the counts.

If twelve triples use six centers, each repeat uses the sole unused middle mark U. It has exactly two middle hits, since three with spacing ≥N/2 cannot fit in a half-open band of width N. The partners of U all lie to the same side of U, again because two opposite-side partners would span ≥N. Read the order in that direction, reflecting coordinates if necessary; this is a distance argument and does not require reflection to preserve the phase of multiples. The repeat of step d then has consecutive hits U−d, U, U+d, U+2d. The first and last are in the near and far outer pools: the two middle hits are consecutive, and taking one step outward from either middle hit stays in the window since d<N. For the largest repeat step D, the triple with midpoint U+D has a near endpoint strictly before U. Its far endpoint must be strictly past U+2D.

Without alignment all four far marks are already the four distinct U+2d. With alignment, U is the omitted seam, and in this direction the aligned label contributes U+N to the far pool. The occupied maximum is then strictly less than 2N because the step N was omitted, so all repeats have d>N/2. The three distinct U+2d and U+N exhaust the far pool, with no mark past U+2D in either case.

**Exactly one extreme corner missing at twelve triples.** The other three holes must lie in a single difference fiber with one occupied cell: a split into groups of size at most two gives at most four pairs, and a three-hole fiber with no occupied cell gives only three. A full four-cell difference fiber forces the right pool to be a translate of the left one. After shifting the origin, write them as A and A+T with A=(0,g₁,g₁+g₂,D), D=g₁+g₂+g₃. The selection occupies eleven off-diagonal cells and exactly one diagonal. The six off-diagonal cells of one sign are intact (the only off-diagonal hole is the extreme corner), so all six positive gaps of A are distinct. The six unordered off-diagonal sums and the selected diagonal sum are distinct: an equal sum of different unordered pairs would give a repeated positive gap. Each unordered off-diagonal pair provides a midpoint: both orders are occupied except at the hole, where the other order remains occupied. Hence all seven centers are used and alignment is absent.

Put g=min(g₁,g₃). If the maximum corner is missing, the two bounds on occupied differences give T+D−g≤2N and T−D>N; if the minimum is missing, they give T+D≤2N and T−D+g>N. Either gives 2D<N+g and total span ≤2N+g. The endpoint gaps therefore force every step ≥(N−g)/2>D−g. Subtract T/2 from the centers. The off-diagonal midpoints lie in [g/2,D−g/2], so a repeating row must use the one diagonal midpoint. If that is interior to A, its distances to off-diagonal midpoints are ≤D−3g/2. Otherwise read the order from that endpoint as 0. Any off-diagonal midpoint >D−g must use the mark D (the other marks are at most D−g) and cannot use 0 (since D>2g). This leaves at most two partners, hence at most two repeats, not the four required.

The unclosed Book case on these profiles is **eleven or fewer extractions**. Formalize the crossed-pair injection and the maximum-partner argument as separate reusable lemmas before touching the final dispatcher. This written reduction does not change the scope of the kernel-checked result in #135.

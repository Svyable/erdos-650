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

## Lean (Dec 23): triples, pair capacities, collision charge, and the 13-step case

[MiddleBand.lean](MiddleBand.lean) proves these statements over the exact real open window, with
no search beyond one kernel-checked Boolean table. The workflow `f3-middle-band.yml` replays it
and audits 8 declarations (standard axioms only, no sorry).

* `window_middle_hit`: every selected step hits `(x + N, x + 2N]`.
* `window_center_triple`: a step `d` with exactly one middle hit `b`, other than `d = N` with
  `b = x + 2N`, has `b - d` in `(x, x + N]` and `b + d` in `(x + 2N, x + 3N)`.
* `center_capacity`, `window_center_capacity`: any two coordinates fix the step, so `q ≤ lm`,
  `q ≤ mr` and `q ≤ lr` for `q` such steps and band counts `l`, `m`, `r`.
* `window_band_sum`: `l + m + r` is at most the number of marks.
* `collision_charge`, `window_center_collision`: for every `t`,
  `2tq ≤ l(lr − q) + m·t(t + 1)`. The proof maps each ordered equal-sum pair `((x,y),(u,v))` to
  a (hole, left mark) pair. If the crossed cell `(x, v)` is a hole, it maps to `((x, v), u)`;
  otherwise it maps to `((u, y), u)`, and then `(u, y)` must be a hole. This is injective, so
  2C ≤ l·h directly, with no difference fibers.
* `window_single_small`: **a family of at most 13 steps, each with exactly one middle hit and
  none the aligned exception, is never deficient.** The finite filter of Section 2 of the
  pure-three write-up is the private Boolean `profileCheck`, which the kernel evaluates
  (`decide +kernel`). It only needs the left-band form of the collision charge; no reflection
  is used.

**What remains for the middle-band route.** Steps with two or more middle hits (the overlap
budget above), the aligned step `N`, and 14 to 16 center-single steps (Sections 3 to 5 of
the pure-three write-up: fiber overlaps, translate rigidity, seven residual profiles).

**Update (Dec 26).** The aligned step and 14 to 16 center-single steps are now closed in Lean:
[FIBER-GRAPH.md](FIBER-GRAPH.md) proves that at most 16 steps, each with exactly one middle
hit, are never deficient (`window_one_mid_sixteen`). Only steps with two or more middle hits
remain on this route.

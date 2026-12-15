# Two-sided inverse-window attack (2026-12-13)

Scope: strict open-3N matching variant of Erdős 650. No resolution of f3(14), f3(15), f3(16), or the first-failure threshold. The 17-label upper bound is already certified and merged via PR45. No external submission or novelty claim.

## Exact mathematical reductions (Lean candidates)
1. Endpoint normalization: for each positive label a take the first multiple weakly above k+3N, and slide the right endpoint to the minimum of these. The new interval has no new interior multiples, so preserves a counterexample. The origin may change the cut profiles: use this only as a global existence reduction, not for arbitrary fixed profiles.
2. Inverse window: for a finite absolute mark pool G with extremes lo,hi, every feasible label is a positive difference of two points of G (two consecutive multiples exist for a<=N). Retain a only when it divides the two marks and every multiple between lo and hi is in G. Write P_a and Q_a for its nearest excluded predecessor/successor. The necessary and sufficient start interval at scale N is
   [max(P_a,hi-3N+1,1), min(Q_a-3N,lo-1)].
   Only scales max(a,n0) and n0=ceil((hi-lo+2)/3) need testing. For any selected family, compress to max(n0,max labels) inside its original window while retaining G, using y=max(x,hi+1-3M). An integer endpoint event sweep finds the maximum simultaneous labels. This is complete for the specified fixed mark pool and its tested subsets, not all configurations.
3. One new mark: a minimal Hall obstruction has at least two distinct owners for each mark. One owner is strictly below N; every mark of that label lies in some consecutive triple. The other two marks are retained, so the new point is one of 2u-v, 2v-u, (u+v)/2. In the endpoint cases require v-u divides u, and in the midpoint case require (v-u)/2 integral and dividing u. This proves completeness of the single-new-absolute-mark candidate list; no magnitude restriction. The minimal Hall premise is explicit, not claimed for arbitrary families.

## Replays
Exact Python fixed pools (normal and -O, 247 independent brute small-pool controls): Lemm absolute pool at N=1811, X=10560216278952803440879138996347219778358565593624 from PR47; tight15 from PR59 at N=421, X=110796530642924944117119659579566385. For marks of sizes 13,14,15,16 the Lemm maximum covers are 12,13,15,17. Tight15 maxima for 13,14,15 are 12,13,15. No smaller obstruction.

Complete one-new-mark mutations (normal local replay):
Lemm 13: 71642 sets, 2536367 events, maximum 12.
Lemm 14: 25888 sets, 1182379 events, maximum 13.
Lemm 15: 6436 sets, 378952 events, maximum 15.
Tight15 13: 11578 sets, 330404 events, maximum 12.
Tight15 14: 3116 sets, 115381 events, maximum 13.
Tight15 15: 513 sets, 24821 events, maximum 15.
Total 119173 inventories, 4568304 interval events, zero deficient covers at these sizes. Counts are deduplicated within each pool/size; pools need not be disjoint in general. Includes candidates that reinstate an original pool point. At most one new absolute mark, not arbitrary mutations.

Additional actual arithmetic scan around tight15: N=391..451 and origin shifts -150..150; 18361 full-label perfect matchings. This is a finite rectangle, not global. Reproduce via g++ -O3 basin.cpp -o basin && ./basin 110796530642924944117119659579566385 391 451 150.

## Lower side
Extend PR59's six reported residual cases, with endpoint-hit disjunction, ratio-phase congruence (small coprime ratios), and prefix actual ownership instead of only total marks. The positive Lemm control remains SAT. Three external passes on the six classes: endpoint alone 10000ms, endpoint+ratios+prefix ownership 6500ms, endpoint+coupled cuts+PR56 written dense-anchor inequality 7000ms. All 18 returned UNKNOWN. No new profile elimination. crossphase.py provides reproducible constraints against the pinned PR59 solver scripts; solver timings and heuristic order may differ. Do not convert unknown to UNSAT. Congruence and dense-anchor ideas also appear in PR56; no priority claim.

The prior reported six residual symmetry classes and earlier SMT exclusions are computational, not kernel-certified. All six remain unresolved in this pass. Separately repaired PR51 rank induction rewrite and PR59 reflection injectivity; exact-head check required.

## Certification
InverseWindow.lean contains eight candidate theorems, including the endpoint slide, exact interval equivalence, span compression, explicit commensurate phase, and one-mark AP completion. CI pins Lean 4.33.1/Mathlib 0df444a, uses fatal warnings and standard-only named axiom audits. Python and -O verify exact pool/mutation counts. Lean theorem-to-enumerator adapter and independently checked SMT certificates remain distinct missing steps. No claims of global threshold or Palomar readiness.

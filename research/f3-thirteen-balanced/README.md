# Balanced 13-label reflection certificates

Parent: #32, immutable 1f49e2559c861397bcd73cceaf3e182f2b366d4c, exact-head CI green. This draft advances the regular (4,4,4) case of the open-3N variant; not the original 2N problem and not f3(13).

Given sorted coordinates x_0<...<x_11, the three strips have ranks 0..3,4..7,8..11. A reflection triple (i,t,j) satisfies x_i+x_j=2*x_t. Its center is in the middle strip, and at least one endpoint is outer. Each first-cut edge supplies a successor and each second-cut edge a predecessor by the parent's Geometry closure. If both endpoints are outer the same triple accounts for both cuts. For a fixed center t, left endpoints increase and corresponding right endpoints strictly decrease, so choose a sublist of ranks below t and match it to a strictly decreasing list above t. Across increasing center rows, an earlier triple cannot have BOTH endpoints greater than or equal to those of a later triple. These necessary conditions come from strict order and the AP equation. Both cuts have 13 edges, so each of the four rows has between one and four left edges and one and four right edges; both global deficits are 3.

The verified core RankCertificate proves completeness of genRow for individual actual rank rows, and proves five exact small forbidden AP configurations. In each, two distinct first-cut gaps are forced equal by the listed AP equations. RankSearch proves the global search is complete for four actual row lists satisfying the per-row membership, compatibility and total counts. It also proves cross-row compatibility from the integer AP equations. No coordinate height or floating point enters these proofs.

Independent replay enumerates row choices using subset/zip (not the Lean recursive generator) and checks linear implications by exact rational elimination. Counts: 295,247,247,295 row options; 809 admissible exact-count patterns; every pattern contains one of the five forbidden configurations. Removing each certificate loses coverage of at least one pattern. Both normal and optimized Python modes agree. Lean's compiled evaluation also gives search=false. The pending gate is **kernel** verification of that Boolean equality, and the final actual-geometry-to-all-four-rows transfer. Compiled evaluation alone is not a Lean proof. The five local contradictions and completeness lemmas are unconditional. Do not claim balanced exclusion until the full kernel certificate and actual adapter compile.

Lean 4.33.1; core-only scoped check, fatal warnings; standard axioms only. The parent proof is not changed. New proof mechanism; no mathematical priority claim.

## Verified actual-coordinate adapter
RankModel.lean constructs the sorted rank coordinate for actual Geometry with four points in each strip. Both outer edge directions have a proved reflection-triple witness, and every actual selected row lies in the enumerator. All fourteen named theorems in this module separately compiled with fatal warnings and standard axioms only, on the parent pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The final exact global count and kernel search gates remain separate. Use F3_MATHLIB and check-model.sh for fresh source replay.

## Exact balanced-window adapter

`RankClosure` counts reflection triples without duplicates and transports both cut-edge sets bijectively. Every actual row lies in the enumerator and the four rows have the exact 13/13 totals required by the search. The theorem `balanced_window_false_of_search_false` wraps the genuine regular `Window` geometry. Its only additional premise is the finite Boolean equality `search = false`; the original 809-pattern replay is not itself a proof of that equality. The kernel evaluation gate and the unbalanced profiles remain separate.

## Kernel check of the balanced obstruction

The certificate uses ordinary kernel reduction only. Splitting the first-row domain bounds evaluation peak memory: six disjoint 25-row blocks are checked as 5-row lemmas, and the remaining 145 rows are checked one per Lean process. The verified split and the empty suffix reassemble the original Boolean search with no semantic changes. The generator emits those fixed Lean statements only; it does not decide their truth. No external solver or native evaluation occurs in the proof.

The final theorem `Erdos650Twelve.BalancedRank.balanced_thirteen_window` is unconditional for actual regular 13-label windows with strip sizes `(4,4,4)`. It does not close the three remaining unbalanced profiles in the `f₃(13)` reduction.

From repository root, use the exact Mathlib checkout and run:

```sh
F3_MATHLIB=/path/to/pinned/mathlib F3_BALANCED_CLOSE=1 bash research/f3-thirteen-balanced/check-model.sh
```

# Thirteen-label aligned obstruction: monotone middle transport

Base: verified PR #29 head 238aebf3b62dcb67d0d4ecaaddbc89d00a9b4a8a, exact f3(m)=m through 12. This draft is a written unconditional finite result and Lean candidate, NOT a solution for 13. No inherited certification.

Use the unchanged StrictCut slot from PR29 for a<N. For c and c+N the selected middle marks are y1=c+slot(c).2 and y2=c+N-slot(c+N).1. Both are multiples of a. If y1>y2 their difference is at least a. A slot coordinate exceeds a only if it equals 2a, 2a<N and the cut is divisible by a. If neither exceeds a, or exactly one does, the difference is <a. If both do, a divides N and 2a<N, hence N>=3a; reversal is possible only at N=3a. But the residue-tested orientation at c mod 3a and (c+N) mod 3a forbids both being 2a. Thus y1<=y2.

If T images at the two cuts are the full products L×M and M×R with |L|=|R|, injectivity gives identical middle-coordinate sums. Monotonicity then gives y1=y2 label by label. This is an actual middle mark identity, not just balanced degrees.

## Stronger new row obstruction
Let C=sum(L)+sum(R), u=|L|=|R|>0. A clean row y contains only labels a>=N/2. The labels through y biject with L and R. For each such a, its left gap equals a unless it divides the first cut c, in which case the gap is 2a. Its right gap equals a unless it divides c+N, in which case it is 2a. A first-cut exceptional a must equal y-c; a second-cut exceptional a must equal c+N-y. There is at most one of each. If both occur, they equal N/2, so their excess cancels.

Thus every clean row has one of three types:
- neutral: C=2u*y and every x in L is >= y-N, every z in R <= y+N;
- first only: C=(2u-1)y+c, and 2c-y belongs to L;
- second only: C=(2u-1)y+c+N, and 2(c+N)-y belongs to R.

Each type has at most one row. All three cannot coexist: if the neutral row is x, first y, second z, the endpoint bounds give x+y<=2c+N<=x+z, so y<=z. But the two equations imply (2u-1)(y-z)=N>0. Contradiction. Hence at most two clean rows. Each nonclean row contains at least one strictly short label, which has one middle mark. Thus |M|<=2+#short labels. This is sharp in the abstract saturated slot model (c=1,N=7,T={4,6},L={0},M={4,6},R={12}).

## Actual thirteen-label gate
For an aligned Hall-deficient actual integer window with |S|=13, N in S, N dividing k, |G|<=12, remove both anchors. Strict cuts give u+v+w<=10, 12<=uv, 12<=vw. Only (2,6,2) and (3,4,3) remain, both fully saturated and u=w. If an open full-width strip contains two marks, each a<N/2 forces two consecutive multiples inside it; they must be the same two marks for every such a, so there is at most one short label. The bound v<=2+#short excludes (2,6,2). Therefore only (3,4,3) remains, with at least two distinct short labels. Regular 13-label profiles are not excluded here. Next target: use the short-label incidence pattern in three-point strips, then regular profiles.

## Evidence
Independent local Python from the exact checker (SHA-256 914d40cf9dbfdd7270a103525016d4d4afbf878a8f0b7744215c5909db0be8e4) passed normal and -O: 167825 strict-slot checks including negative cuts; 525 saturated products; clean types counts 210/102/114; exact sharpness and N=3a orientation control. No coordinate enumeration is a proof premise.

Lean candidate: 20 named new axiom reports configured; pinned parent compiler 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact-head CI must pass; no local compiler. No historical priority, merge, or registry action. Reproduce F3_MATHLIB=/absolute/path/to/pinned/mathlib bash research/f3-thirteen-middle/replay.sh.

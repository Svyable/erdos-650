# The shortest useful cut: the saturated (4,7,4) three-hit grid

**Scope:** three ordered, disjoint pools of 4, 7 and 4 real marks. A three-hit row is an arithmetic progression with one mark in each pool. A four-hit row is an arithmetic progression with one mark in each outer pool and its two remaining marks in the middle pool. All rows have distinct positive steps. This is an independent structural result for this separated geometry, not a replacement of the full open-3N proof or an analysis of profiles that do not have these row types.

**Written reduction plus exact finite enumeration:** at most 13 three-hit rows occur. If 13 occur, at most **one** aligned four-hit row can coexist. Both limits are attained together. Consequently, 15 or 16 rows of these two types in this geometry require at least three or four four-hit rows respectively. This does not exclude less saturated mixes or treat five-hit rows.

## The four corners and equality

Credit: Sven Hardy Benson supplied the equal-midpoint / crossed-difference argument. The methodological analogue, borrowing the cut and its crossing data rather than the triangulation theorem, is [Global Kalai–Meagher, §§7–8](https://hexagonmath.org/pdf/2612.03415v1).

Record each three-hit row by its outer cell (a,b). The midpoint is (a+b)/2 and the step is (b−a)/2. Crossing the corners sends an unordered equal-midpoint pair to a distinct unordered equal-difference pair, injectively. If h cells are unoccupied then there are at most h(h−1)/2 such pairs of holes and at most h pairs of a hole and an occupied cell. At least 9−h equal-midpoint pairs are needed when there are 16−h occupied cells and seven midpoints. Thus h≥3.

At h=3 both bounds equal six. Every pair of holes must have the same difference, and every hole must match an occupied cell of that same difference. A fixed difference uses each row and column at most once, so these four cells force the right pool to be a translate of the left pool. The occupied cells are exactly the 12 off-diagonal cells and one diagonal cell k. Writing the left pool as A=(0,g₁,g₁+g₂,g₁+g₂+g₃), all positive pair differences in A are distinct. With right shift T, the middle pool is exactly the seven marks (T+u)/2 for u in S={aᵢ+aⱼ : i<j}∪{2aₖ}. In particular there is no unused middle mark to hide a fourth hit.

## Carrying the crossing data

For one four-hit row write endpoints a and T+b with a,b in A and middle marks (T+u)/2,(T+v)/2 with u,v in S, v>u. Its two equations are

    u+v = 2(a+b),
    2T = 3(v−u) − 2(b−a).

The step is (v−u)/2. Keep the strict separation inequalities `4 max(A)<2T+2z` and `2z<2T` for every z∈S. These are the constraints that cross the cut. For a second four-hit row impose equal T and unequal steps. Existing three-hit steps, `(2T+2(b−a))/4` on the occupied cells, are also checked for conflicts. No integer-coordinate bound is imposed.

The exact verifier enumerates k, (u,v), and (a,b). All quantities above are integer linear forms in the three positive gaps. Gaussian elimination substitutes equalities, maintaining signs by multiplying by positive pivots. Strict Fourier–Motzkin pairs each positive coefficient with each negative coefficient, imposing that every lower bound is strictly below every upper bound. A zero strict form refutes feasibility. A forbidden-equality form rejects a case only when it is forced to be zero by the equalities; overlooking other obstructions cannot falsely reject a genuine row. All arithmetic is checked for exact safe integers. There are 34 surviving single-row templates (across the four choices of k), 140 same-k pairs and **zero** surviving pairs. Dropping strict separation lets 16 pairs through, so the cut cannot forget that information.

A sharp fixture is A={0,2,6,14}, T=32, k=0. Keep the 13 three-hit rows above and add (14,20,26,32), of step 6. The 13 other steps are all distinct and at least 9.

Run `node research/f3-book/four-corner.mjs` and repeat with `--omit-separation` for the negative control. No Lean, CI speedup or new final coverage theorem is claimed here. Next: replace the enumerator with a Lean-checked signed linear certificate for the 140 pair cases and prove the precise adapter to the existing packet row types before pruning any production replay.

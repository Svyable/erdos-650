# Saturation as a hidden algebraic order

**Scope:** a Lean-certified abstract finite-set obstruction, intended for the open 3N first-failure hunt in Erdős #650. It does not prove `f3 16 = 16` and does not yet exclude the actual symmetric Hall window.

## Equality forces a complete cross

Let U be a 5×5 grid (25 cells) and P a 3×4 special rectangle (12 cells). Suppose an edge family E is contained in U, has exactly 16 occupied cells, and meets P in at most 3 cells. Then all 13 cells of U outside P are in E. Indeed, E needs at least 3 cells in P by the 25-cell capacity constraint, and therefore exactly 3. It has 13 outside P, filling every such cell.

This is the `saturated_complement` theorem. It works for arbitrary finite sets, not merely integer multiples.

## The symmetric two-cut obstruction

In both 5×5 cuts, suppose special multiples occupy bands of counts 3,4,3. There is exactly one other middle mark z. Saturation forces the edge (u,z) from **every** left special mark, and (z,v) to **every** right special mark. Taking the outermost special marks u and v gives two consecutive edges, each with gap at most N.

The ten special multiples in the full window are consecutive in the arithmetic progression of step a. Thus `v-u=9a`. Since the left band contains only three multiples of a, its length satisfies `N<4a` (an interval of length 4a would contain four). The forced edges instead imply `9a=(z-u)+(v-z)≤2N<8a`, a contradiction.

Lean 4.33.1 source `Saturation.lean` proves the exact finite-set forcing lemma, the nine-step inequality contradiction, and a combined no-go result **under the explicit overlap-cap, extreme-span, and N<4a assumptions**. These are not postulated as axioms: they are ordinary theorem hypotheses that must be discharged when specializing to a real Hall-deficient window.

## Remaining exact formal bridge

1. From `WindowBudget.Data` and `FourMiddleActual.symmetric_555_window` (merged PR #75), derive the complete three-band, 3/4/3 special-multiple structure and `N<4a`.
2. Reuse the `WindowBudget.missing` injection underlying `WindowBudget.budgets` to obtain the two overlap caps (each intersection has at most three edges).
3. Choose the unique nondivisible middle mark, prove the two extreme special marks are nine a-steps apart, instantiate `saturated_two_cut_obstruction`.
4. This would exclude the four-middle branch of the regular `(5,5,5)` case. It would **not** establish `f3(16)=16`, `PacketRanks.Coverage`, or the exact first-failure threshold at seventeen by itself.

## Evidence discipline

Source contains no `sorry`, `admit`, `native_decide`, or custom axiom declarations. CI pins Lean 4.33.1 and the exact Mathlib commit; it checks the actual PR-head SHA, runs warning-as-error compilation, verifies all four named axiom reports, and replays elementary controls. Review prior art and novelty separately before external publication.

Background: https://github.com/Svyable/erdos-650/pull/72 and https://github.com/Svyable/erdos-650/pull/75.

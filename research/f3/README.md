# Erdős #650 at length 3N: `f₃(m) = m` for `m ≤ 9` (Lean, end to end)

**Label: Lean-certified end-to-end for the statement below; novelty
unaudited; no Palomar submission, no upstream PR.** This directory stacks on
PR #6 (`f3_nine`) and generalises its Hall wrapper from `m = 9` to every
`m ≤ 9`, adds finite controls, and adds the CI workflow that actually
compiles this file (the main `verify` workflow builds only the repository
Lake targets at toolchain v4.28.0 and does not touch `research/f3/`).

## Statement (exact)

`Erdos650.f3` is the supremum of `r` such that for every `N`, every
`A ⊆ {1, …, N}` with `|A| = m`, and every real `x ≥ 1`, there are injective
`a, b : Fin r → ℕ` with `a i ∈ A`, `b i ∈ (x, x + 3N)` (open interval), and
`a i ∣ b i`. Proved:

- `Erdos650.f3_eq_of_le_nine (m : ℕ) (hm : m ≤ 9) : f3 m = m`
- `Erdos650.f3_nine : f3 9 = 9` (corollary)
- `Erdos650.matching_of_card_le_nine` / `nine_matching`: the perfect
  matching itself, before the supremum wrapper.

`f₃(10)` is **not** settled here and remains open in this repo (see PR #5).

## Mechanism (all steps Lean, no hypotheses left explicit)

1. **Multiples / slots** (`first`, `slots`, `slot_bounds`, `slot_cost`,
   `slot_base`): for integer `z = ⌊x⌋` and `0 < a ≤ N`, selected adjacent
   pairs of multiples in `(z, z+3N)`, plus outer (width-2) pairs only when
   `N < 2a`. Exact cost identity
   `|slots| + 2[good] + 4[a=N] + [2a=N] = 5`, where *good* is
   `a < N ∧ N < 2a ∧ z+3N ≤ first+3a`.
2. **Pair distinctness** (`ordered_pair_injective`,
   `selected_pair_capacity`): an ordered selected pair determines `a` and
   the slot (gap `a` vs `2a` separated by the strict threshold `N < 2a`),
   so `2·Σ|slots| ≤ g(g−1)` for `g = |Γ(S)|`.
3. **Thirds placement** (`good_triples`, `eight_points_five_triples`):
   a good `a` gives an AP triple with one point in each third
   `(z, z+N]`, `(z+N, z+2N]`, `(z+2N, z+3N)`; three coordinate sets of
   total size 8 contain at most 5 such triples (pairwise-product cases
   `(2,3,3)` + rectangle collapse).
4. **Neighbourhood bound** (`neighborhood_ge`): `|S| ≤ |Γ(S)|` whenever
   `|S| ≤ 9` — pair capacity alone kills `g ≤ 7`; `g = 8, |S| = 9` forces
   ≥ 6 good elements by the cost identity, contradicting the thirds cap 5.
5. **Hall wrapper** (`matching_of_card_le_nine`): Hall's theorem
   (`Finset.all_card_le_biUnion_card_iff_exists_injective`) on the integer
   interval, transported to real `x` via `z = ⌊x⌋`; then the supremum
   definition of `f3` with the trivial upper bound `r ≤ m`.

## Verification

```bash
# Standalone pinned toolchain (NOT the repo v4.28.0 Lake build):
#   Lean v4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55
lake env lean -DwarningAsError=true research/f3/F3Nine.lean   # in that Mathlib
python3 research/f3/check_f3_full.py && python3 -O research/f3/check_f3_full.py
```

Zero `sorry`/`admit`/`native_decide`; the ten `#print axioms` audits depend
only on `propext`, `Classical.choice`, `Quot.sound`. CI:
`.github/workflows/f3-nine.yml` replays exactly this at the PR head and
fails on any admission token or non-standard axiom. The Python checker is
finite controls only (positive / falsifier / boundary, including the
`m = 10` arithmetic feasibility boundary) — it is not part of the proof.

## Residual / next flip

`f₃(10)`: the arithmetic system above becomes feasible at `s = 10, g = 9`
(checker exhibits `(P,t,r,h)` solutions), so a new ingredient is needed —
PR #5/#8 pin the obstruction shape. Novelty of `f₃(m) = m` for `m ≤ 9`
versus the literature (van Doorn–Li–Tang settle `2 ≤ c < 3`;
Erdős–Selfridge `√(6m)` neighbourhood bound at `c = 3`) is unaudited.

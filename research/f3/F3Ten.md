# Erdős #650 at length 3N: attack on f₃(10)

**Verdict: f₃(10) is NOT settled here.** What is proved (written, with
Lean-certified finite core in `F3TenCore.lean`) is the exact shape any
ten-element Hall obstruction must take: |Γ(A)| = 9, at least 5 good
elements (at least 7 if N ∉ A), thirds counts (3,3,3) or a permutation
of (2,3,4), and near-saturation of the selected-pair count in the
t = 5 case. The remaining cases are named below; no obstruction was
found and none is claimed impossible yet.

Labels, exact: written attack on top of `F3Nine.md` (f₃(9) = 9, same
label status: written proof, Lean arithmetic core, wrapper not
Lean-certified, novelty not established). No Palomar submission, no
upstream PR. The 2N equality and 2 ≤ c < 3 results of van Doorn–Li–Tang
(arXiv:2603.28636, Lean in their §5) are not re-ported.

## Setup

As in `F3Nine.md`: A ⊆ {1,…,N}, |A| = 10, I = (x, x+3N), Γ(S) the
multiples of S in I, selected pairs adjacent {b, b+a} and (a > N/2)
outer {b, b+2a}, all distinct, P = total selected ≤ C(g,2),
g = |Γ(A)|. Suppose no perfect matching exists.

**g = 9 exactly.** Some S has |Γ(S)| ≤ |S| − 1. Every S with |S| ≤ 9
satisfies Hall by the f₃(9) argument applied to S, so S = A and
g ≤ 9. Any 9-subset S′ ⊆ A has |Γ(S′)| ≥ 9, and Γ(S′) ⊆ Γ(A), so
g ≥ 9. Hence g = 9 and P ≤ 36. (Pair counting alone gives only
g ≥ 8 at s = 10, since 8·7 = 56 = 6·10 − 4; the subset step is
load-bearing — falsifier control in `F3TenCore.lean`.)

## Refined budget

Split A by size: p₀ = #{a < N/2}, p₁ = #{a = N/2} ≤ 1,
t = #good (3N/4 ≤ a < N, exactly 3 multiples), u = #non-good middle
(N/2 < a < N, not good), r = 1 iff N ∈ A. Selected counts
c(a) = mult(a) − 1 for a ≤ N/2 and 2·mult(a) − 3 for a > N/2, with
the multiples table of `F3Nine.md`, give

| class | c(a) ≥ |
|---|---|
| a < N/2 (mult ≥ 6) | 5 |
| a = N/2 (mult ≥ 5) | 4 |
| good (mult = 3) | 3 |
| non-good middle (mult ≥ 4) | 5 |
| a = N (mult ≥ 2) | 1 |

So P ≥ 5p₀ + 4p₁ + 3t + 5u + r = 30 + (2p₀ + p₁ + 2u − 2r) using
p₀ + p₁ + t + u + r = 10, and P ≤ 36 gives the budget

  2p₀ + p₁ + 2u ≤ 6 + 2r.        (★)

**Consequences (Lean: `good_lower_bound`, `five_near_saturated`).**
t ≥ 5 always; t ≥ 7 if r = 0; if t = 5 then r = 1 and the budget cost
2p₀ + p₁ + 2u − 2r ∈ {5, 6}, i.e. P ≥ 35: at most one of the 36 pairs
of Γ(A) is unselected, and every c(a) is within 1 of its class minimum
(in particular mult(N) = 2, since c(N) = 3 would cost excess 2).
Minimum P lower bounds by t: t=5→35, 6→33, 7→31, 8→29, 9→28, 10→30
(enumerated in `check_f3_ten.py`, 41 admissible count tuples).

**Thirds (Lean: `thirds_of_seven`, `thirds_of_five`).** Good triples
are transversal APs, determined by any two coordinates, so
t ≤ min(ℓμ, μρ, ℓρ) for thirds counts ℓ + μ + ρ = 9. Hence t ≥ 7
forces (ℓ,μ,ρ) = (3,3,3), and t ≥ 5 forces (3,3,3) or a permutation
of (2,3,4). No third is nearly empty — the collapse argument of
m = 9 (which needed a count-2 third against t = 6) does not replay.

## Offset coordinates for good triples

Write good-triple points by thirds offsets X ⊆ (0,N], Y ⊆ (0,N],
Z ⊆ (0,N) (subtract x, x+N, x+2N). A good triple (b, b+a, b+2a) has
offsets (ξ, η, ζ) with ξ + ζ = 2η and η − ξ = a − N ∈ [−N/4, 0):
offsets strictly decrease, drops d = N − a ∈ (0, N/4] distinct per
triple. So t is the number of transversal APs ξ > η > ζ with equal
drops ≤ N/4. On a 12-point offset grid with 3-sets X, Y, Z the maximum
such t is 5 (`check_f3_ten.py`; finite, suggestive only) — below the
t ≥ 7 required when r = 0. A real-offset bound t ≤ 6 for (3,3,3)
would kill the r = 0 case outright; that bound is **not** proved here.

## Residual cases (the flip)

1. **r = 0, t ≥ 7, thirds (3,3,3).** Kill via a real-offset AP bound
   t ≤ 6, or exhibit 7 transversal APs with distinct drops ≤ N/4
   plus the remaining ≤ 3 elements' multiples inside the same 9 points.
2. **r = 1, t = 5, P ≥ 35.** Near-saturated: selected pairs form K₉
   minus ≤ 1 edge, edge-disjointly decomposed into 5 good triangles,
   paths (small a), K₄-minus-edge blocks (non-good middle, mult = 4)
   and one edge (a = N, mult = 2). Kill via degree/thirds constraints
   on this decomposition, or exhibit it.
3. **r = 1, t = 6, P ≥ 33, thirds (3,3,3) or perm (2,3,4).**
   Intermediate saturation; same decomposition question with ≤ 3
   unselected pairs.

Any of these resolved positively (obstruction exhibited) gives
f₃(10) = 9; all three killed gives f₃(10) = 10. Until then the
certified statement is only the case shape above.

## Verification

- `F3TenCore.lean` — core-only Lean 4.36.0, exit 0,
  `-DwarningAsError=true`, zero sorry; axioms printed per theorem.
  Certifies the budget consequences and thirds patterns only.
- `check_f3_ten.py` — passes under `python3` and `python3 -O`:
  41 count tuples, min-P table, thirds patterns, 12-grid AP maximum,
  falsifiers (drop p₁ ≤ 1 ⇒ t = 4 fits; drop budget ⇒ t = 0 fits;
  pair count alone allows g = 8).

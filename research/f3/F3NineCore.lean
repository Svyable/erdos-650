/-
  Erdős #650 at interval length 3N — finite core for f₃(9) = 9.

  Core-only Lean (no Mathlib), checked with Lean 4.36.0:
    lean -DwarningAsError=true F3NineCore.lean

  What is certified here (and only this):
  * the pair-count arithmetic that forces a Hall obstruction at m = 9 to
    have |S| = 9 and |Γ(S)| = 8, and rules out obstructions for m ≤ 8;
  * the excess case analysis: with p small (a ≤ N/2), q middle
    (N/2 < a < N), r = 1 iff N ∈ A, p + q + r = 9, selected-pair excess
    E ≤ 1 - p + 2r, and every non-good middle element contributing
    excess ≥ 2, there are at least 6 good elements
    (3N/4 ≤ a < N with exactly 3 multiples in the interval);
  * the collapse lemma: for integer point sets of sizes 2 and 3, the
    values 2y - x take at least 4 distinct values (exhibited explicitly).

  NOT certified here: the interval-to-Hall wrapper (multiples counts,
  selected-pair distinctness, thirds placement of good triples, Hall's
  theorem), which is written in F3Nine.md, and the counts enumeration
  (ℓ + μ + ρ = 8 with pairwise products ≥ 6 forces a permutation of
  (2,3,3)), which is checked in check_f3.py.
-/

/-- Pair-count threshold: if `g * (g - 1) ≥ 6 * s - 4` (in the
    subtraction-free form `6 * s ≤ g * (g - 1) + 4`) and `s ≤ 8`, then
    `g ≥ s`.  This is Hall's condition for `m ≤ 8`. -/
theorem hall_of_pair_count_le_eight {s g : Nat} (hs : s ≤ 8)
    (h : 6 * s ≤ g * (g - 1) + 4) : s ≤ g := by
  by_cases hlt : s ≤ g
  · exact hlt
  -- now g < s ≤ 8
  -- g < s ≤ 8, so g ≤ 7; enumerate g and let omega finish each case.
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- At `s = 9`, the pair count forces `g ≥ 8`: a Hall obstruction
    (`g ≤ 8`) must have `g = 8` exactly. -/
theorem obstruction_at_nine {g : Nat}
    (h : 6 * 9 ≤ g * (g - 1) + 4) : 8 ≤ g := by
  by_cases hlt : 8 ≤ g
  · exact hlt
  -- now g ≤ 7
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Excess case analysis.  `p` = #small, `q` = #middle, `r` ∈ {0,1}
    indicates `N ∈ A`, `bad` = #non-good middle elements, `E` = total
    selected-pair excess over the base `4p + 3q + r`.
    Hypotheses: `p + q + r = 9`, `r ≤ 1`, `E ≤ 1 - p + 2r` (written as
    `E + p ≤ 1 + 2 * r`), `2 * bad ≤ E` (each non-good middle element
    contributes excess ≥ 2), and `bad ≤ q`.  Conclusion: at least 6
    good middle elements, i.e. `6 + bad ≤ q` — except the case
    `p = 3, r = 1`, which is excluded separately because at most one
    small element can equal `N / 2` (the others contribute excess ≥ 1
    each, recorded here as the hypothesis `p ≤ 2 ∨ r = 0` after that
    refinement; see F3Nine.md). -/
theorem six_good {p q r bad E : Nat}
    (hpqr : p + q + r = 9) (hr : r ≤ 1)
    (hE : E + p ≤ 1 + 2 * r) (hbad : 2 * bad ≤ E)
    (hbadq : bad ≤ q) (hp : p ≤ 2 ∨ r = 0) :
    6 + bad ≤ q := by
  omega

/-- The `p = 3, r = 1` case is impossible once the small-element
    refinement is included: at least two small elements are `< N / 2`,
    contributing excess ≥ 1 each, so `E ≥ 2`, contradicting
    `E + p ≤ 1 + 2r = 3` with `p = 3`. -/
theorem p_three_r_one_impossible {E : Nat}
    (hE : E + 3 ≤ 1 + 2 * 1) (hsmall : 2 ≤ E) : False := by
  omega

/-- Collapse lemma, sizes (2,3): for integers `x₁ < x₂` and
    `y₁ < y₂ < y₃`, four of the values `2y - x` are pairwise distinct.
    Hence `{2y - x}` has at least 4 elements and cannot fit in a
    3-element third of the interval. -/
theorem collapse_2_3 {x₁ x₂ y₁ y₂ y₃ : Int}
    (hx : x₁ < x₂) (hy₁ : y₁ < y₂) (hy₂ : y₂ < y₃) :
    (2 * y₁ - x₂ ≠ 2 * y₁ - x₁ ∧ 2 * y₁ - x₂ ≠ 2 * y₂ - x₂ ∧
     2 * y₁ - x₂ ≠ 2 * y₃ - x₁ ∧ 2 * y₁ - x₁ ≠ 2 * y₂ - x₂ ∧
     2 * y₁ - x₁ ≠ 2 * y₃ - x₁ ∧ 2 * y₂ - x₂ ≠ 2 * y₃ - x₁) ∨
    (2 * y₁ - x₂ ≠ 2 * y₁ - x₁ ∧ 2 * y₁ - x₂ ≠ 2 * y₃ - x₂ ∧
     2 * y₁ - x₂ ≠ 2 * y₃ - x₁ ∧ 2 * y₁ - x₁ ≠ 2 * y₃ - x₂ ∧
     2 * y₁ - x₁ ≠ 2 * y₃ - x₁ ∧ 2 * y₃ - x₂ ≠ 2 * y₃ - x₁) := by
  by_cases h : 2 * y₁ - x₁ = 2 * y₂ - x₂
  · right
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · left
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Collapse lemma, sizes (3,2): for integers `x₁ < x₂ < x₃` and
    `y₁ < y₂`, four of the values `2y - x` are pairwise distinct. -/
theorem collapse_3_2 {x₁ x₂ x₃ y₁ y₂ : Int}
    (hx₁ : x₁ < x₂) (hx₂ : x₂ < x₃) (hy : y₁ < y₂) :
    (2 * y₁ - x₃ ≠ 2 * y₁ - x₁ ∧ 2 * y₁ - x₃ ≠ 2 * y₂ - x₃ ∧
     2 * y₁ - x₃ ≠ 2 * y₂ - x₁ ∧ 2 * y₁ - x₁ ≠ 2 * y₂ - x₃ ∧
     2 * y₁ - x₁ ≠ 2 * y₂ - x₁ ∧ 2 * y₂ - x₃ ≠ 2 * y₂ - x₁) ∨
    (2 * y₁ - x₃ ≠ 2 * y₁ - x₂ ∧ 2 * y₁ - x₃ ≠ 2 * y₁ - x₁ ∧
     2 * y₁ - x₃ ≠ 2 * y₂ - x₁ ∧ 2 * y₁ - x₂ ≠ 2 * y₁ - x₁ ∧
     2 * y₁ - x₂ ≠ 2 * y₂ - x₁ ∧ 2 * y₁ - x₁ ≠ 2 * y₂ - x₁) := by
  by_cases h : 2 * y₁ - x₁ = 2 * y₂ - x₃
  · right
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · left
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Boundary control: `a = N / 2` contributes exactly 4 adjacent pairs
    (5 multiples), `a = 3N / 4` is good (3 multiples, contribution 3),
    `a = N` contributes 1 pair (2 multiples).  Base total at
    `p = 1, q = 7, r = 1` is `4 + 21 + 1 = 26 ≤ 28`, excess budget 2. -/
theorem boundary_control : 4 * 1 + 3 * 7 + 1 = 26 ∧ 26 ≤ 28 := by
  decide

/-- Falsifier control: the pair count alone does NOT rule out
    `s = 9, g = 8` (`8 * 7 = 56 ≥ 50`); the thirds/collapse argument
    is load-bearing. -/
theorem pair_count_alone_insufficient : 6 * 9 ≤ 8 * (8 - 1) + 4 := by
  decide

#print axioms hall_of_pair_count_le_eight
#print axioms obstruction_at_nine
#print axioms six_good
#print axioms p_three_r_one_impossible
#print axioms collapse_2_3
#print axioms collapse_3_2
#print axioms boundary_control
#print axioms pair_count_alone_insufficient

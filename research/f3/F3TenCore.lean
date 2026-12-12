/-
  Erdős #650 at interval length 3N — finite core for the f₃(10) attack.

  Core-only Lean (no Mathlib), checked with Lean 4.36.0:
    lean -DwarningAsError=true F3TenCore.lean

  Setting (written wrapper in F3Ten.md, building on F3Nine.md): a Hall
  obstruction at m = 10 has |Γ(A)| = 9 (a 9-subset already forces
  |Γ| ≥ 9 by f₃(9) = 9), so the selected-pair count P satisfies
  P ≤ C(9,2) = 36.  Writing
    p0 = #{a < N/2},  p1 = #{a = N/2} ≤ 1,  t = #good,
    u = #non-good middle,  r = 1 iff N ∈ A,
  the selected-pair lower bounds c(a) ≥ 5, 4, 3, 5, 1 respectively give
  P ≥ 30 + (2·p0 + p1 + 2·u − 2·r), hence the budget
  2·p0 + p1 + 2·u ≤ 6 + 2·r.

  Certified here (and only this): the budget forces t ≥ 5, forces
  t ≥ 7 when r = 0, forces near-saturation P ≥ 35 when t = 5, and the
  thirds counts (ℓ, μ, ρ) with ℓ + μ + ρ = 9 and t ≤ min(ℓμ, μρ, ℓρ)
  are (3,3,3) if t ≥ 7 and (3,3,3) or a permutation of (2,3,4) if
  t ≥ 5.  NOT certified: the interval-to-Hall wrapper, and f₃(10)
  itself — the remaining cases are named in F3Ten.md.
-/

set_option autoImplicit false
set_option warningAsError true

namespace F3Ten

/-- Pair count alone does NOT close m = 10: at s = 10 it only forces
    g ≥ 8 (56 = 8·7).  The f₃(9) subset argument (g ≥ 9) is
    load-bearing.  Falsifier control. -/
example : 6 * 10 ≤ 8 * (8 - 1) + 4 := by omega

/-- Budget ⇒ at least 5 good elements; at least 7 if `N ∉ A`. -/
theorem good_lower_bound {p0 p1 t u r : Nat}
    (htotal : p0 + p1 + t + u + r = 10)
    (hp1 : p1 ≤ 1) (hr : r ≤ 1)
    (hbudget : 2 * p0 + p1 + 2 * u ≤ 6 + 2 * r) :
    5 ≤ t ∧ (r = 0 → 7 ≤ t) := by
  constructor <;> omega

/-- The t = 5 case is near-saturated: the budget cost
    `2·p0 + p1 + 2·u − 2·r` is 5 or 6, so P ≥ 35 of the 36 pairs of
    Γ(A) are selected, and necessarily `r = 1` (N ∈ A). -/
theorem five_near_saturated {p0 p1 t u r : Nat}
    (htotal : p0 + p1 + t + u + r = 10)
    (hp1 : p1 ≤ 1) (hr : r ≤ 1)
    (hbudget : 2 * p0 + p1 + 2 * u ≤ 6 + 2 * r)
    (ht : t = 5) :
    r = 1 ∧ 5 ≤ 2 * p0 + p1 + 2 * u - 2 * r := by
  constructor <;> omega

/-- Thirds counts at g = 9 with t ≥ 7 good triples: only (3,3,3).
    A good triple is determined by any two coordinates, so
    t ≤ ℓμ, t ≤ μρ, t ≤ ℓρ. -/
theorem thirds_of_seven {l m rho t : Nat}
    (hsum : l + m + rho = 9)
    (hlm : t ≤ l * m) (hmr : t ≤ m * rho) (hlr : t ≤ l * rho)
    (ht : 7 ≤ t) :
    l = 3 ∧ m = 3 ∧ rho = 3 := by
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨
      l = 7 ∨ l = 8 ∨ l = 9 := by omega
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 := by omega
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-- Thirds counts at g = 9 with t ≥ 5: (3,3,3) or a permutation of
    (2,3,4).  In particular no third contains ≤ 1 point of Γ(A). -/
theorem thirds_of_five {l m rho t : Nat}
    (hsum : l + m + rho = 9)
    (hlm : t ≤ l * m) (hmr : t ≤ m * rho) (hlr : t ≤ l * rho)
    (ht : 5 ≤ t) :
    (l = 3 ∧ m = 3 ∧ rho = 3) ∨
    (l = 2 ∧ m = 3 ∧ rho = 4) ∨ (l = 2 ∧ m = 4 ∧ rho = 3) ∨
    (l = 3 ∧ m = 2 ∧ rho = 4) ∨ (l = 4 ∧ m = 2 ∧ rho = 3) ∨
    (l = 3 ∧ m = 4 ∧ rho = 2) ∨ (l = 4 ∧ m = 3 ∧ rho = 2) := by
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨
      l = 7 ∨ l = 8 ∨ l = 9 := by omega
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 := by omega
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-! ## Controls (QA: positive / falsifier / boundary) -/

/-- Positive/boundary: t = 5 is not excluded by the budget
    (p0 = 3, p1 = 1, u = 0, r = 1: cost 5, P ≥ 35).  This is why
    f₃(10) needs more than pair counting. -/
example : 3 + 1 + 5 + 0 + 1 = 10 ∧ 2 * 3 + 1 + 2 * 0 ≤ 6 + 2 * 1 := by
  omega

/-- Falsifier: dropping `p1 ≤ 1` (at most one a equals N/2) breaks
    t ≥ 5 — six copies of N/2 would give t = 4 within budget. -/
example : 0 + 6 + 4 + 0 + 0 = 10 ∧ 2 * 0 + 6 + 2 * 0 ≤ 6 + 2 * 0 := by
  omega

/-- Falsifier: dropping the budget breaks t ≥ 5 (t = 0, u = 10). -/
example : ¬ (2 * 0 + 0 + 2 * 10 ≤ 6 + 2 * 0) := by omega

/-- Boundary: thirds (2,3,4) allow t = 6 but not t = 7
    (min pairwise product 6). -/
example : 6 ≤ 2 * 3 ∧ ¬ (7 ≤ 2 * 3) := by omega

#print axioms good_lower_bound
#print axioms five_near_saturated
#print axioms thirds_of_seven
#print axioms thirds_of_five

end F3Ten

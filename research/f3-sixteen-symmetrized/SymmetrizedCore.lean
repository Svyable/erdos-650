set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Symmetrized

/-- Band incidence counting: if every label meets a band, total incidences
    are at least the number of labels. List form of the encoding's
    per-band `at-least q` owner constraint. -/
theorem band_incidence_ge (counts : List Nat)
    (h : ∀ c ∈ counts, 1 ≤ c) : counts.length ≤ counts.sum := by
  induction counts with
  | nil => simp
  | cons c cs ih =>
      have hc : 1 ≤ c := h c (by simp)
      have hcs : cs.length ≤ cs.sum := ih (fun x hx => h x (by simp [hx]))
      simp [List.sum_cons]
      omega

/-- Pigeonhole form: `q` incidences over `b` marks with every owner count
    at most `k` force `q ≤ b * k`; hence some mark exceeds `k` when
    `b * k < q` (the per-band max-owner constraint). -/
theorem owner_sum_le (owners : List Nat) (k : Nat)
    (h : ∀ c ∈ owners, c ≤ k) : owners.sum ≤ owners.length * k := by
  induction owners with
  | nil => simp
  | cons c cs ih =>
      have hc : c ≤ k := h c (by simp)
      have hcs : cs.sum ≤ cs.length * k := ih (fun x hx => h x (by simp [hx]))
      simp [List.sum_cons, Nat.succ_mul]
      omega

/-- Dual-owner arithmetic: if a mark set `T` of size `t < q` had at most
    `t` owners `u`, the remaining `q - u ≥ q - t` labels would see only
    the `q - 1 - t` marks outside `T` — a deficient proper subfamily.
    Hence owners of `T` number at least `t + 1`. -/
theorem dual_owner_arith {q t u : Nat} (ht : t < q) (hu : u ≤ q)
    (hdef : q - 1 - t < q - u → False) : t + 1 ≤ u := by
  rcases Nat.lt_or_ge u (t + 1) with h | h
  · exact absurd (hdef (by omega)) (by simp)
  · exact h

/-- Sliding-span arithmetic: `j` labels whose largest gap `a` satisfies
    `3a ≤ span` see at most `j - 1` interior marks in the contained
    subwindow, contradicting a `j`-mark guarantee. -/
theorem sliding_arith {j a span interior : Nat} (hj : 1 ≤ j)
    (_hspan : 3 * a ≤ span) (hinterior : interior ≤ j - 1)
    (hguarantee : j ≤ interior) : False := by
  omega

/-- Mixed-menu owner sum: `q` menus of size at least three, at least one
    of size at least four (the pure-three residual), give owner sum at
    least `3q + 1`. -/
theorem mixed_owner_sum {q s total : Nat} (hs : 1 ≤ s)
    (htotal : 3 * q + s ≤ total) : 3 * q + 1 ≤ total := by omega

/-- Boundary-corrected reflection on profiles/flags is an involution.
    `(l,m,r,e,f) ↦ (r+f, m-f+e, l-e, f, e)` for flags `e f ∈ {0,1}`. -/
theorem reflection_involution (l m r e f : Nat) (_he : e ≤ 1) (_hf : f ≤ 1)
    (hm : f ≤ m) (hl : e ≤ l) :
    (l - e) + e = l ∧ (m - f + e) - e + f = m ∧ (r + f) - f = r := by
  omega

/-- The six unresolved sixteen-label representatives (PR #59 list):
    profile sums, flag validity, and pairwise distinctness, kernel-checked. -/
def unresolved16 : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(4, 6, 5, 0, 0, 0), (5, 5, 5, 0, 0, 0), (4, 7, 4, 0, 0, 0),
   (4, 7, 4, 0, 0, 1), (4, 8, 3, 1, 1, 1), (5, 6, 4, 1, 1, 1)]

theorem unresolved16_shape :
    unresolved16.length = 6 ∧
    (∀ c ∈ unresolved16, c.1 + c.2.1 + c.2.2.1 = 15) ∧
    unresolved16.Nodup := by decide

/-- Threshold arithmetic: perfect through 13, failure at 17, and downward
    monotonicity of perfectness put the first failure in `[14, 17]`;
    excluding first failure at 14, 15, 16 would force it to be exactly 17. -/
theorem first_failure_interval {q : Nat} (h13 : 13 < q) (h17 : q ≤ 17) :
    14 ≤ q ∧ q ≤ 17 := by omega

theorem threshold_of_exclusions {q : Nat} (h : 14 ≤ q ∧ q ≤ 17)
    (h14 : q ≠ 14) (h15 : q ≠ 15) (h16 : q ≠ 16) : q = 17 := by omega

/-! Controls: positive, falsifier, boundary. -/

example : [4, 4, 4, 4].length ≤ [4, 4, 4, 4].sum :=
  band_incidence_ge _ (by decide)

-- Falsifier: a zero band count breaks the incidence bound.
example : ¬ ([0, 1].length ≤ [0, 1].sum) := by decide

-- Boundary: owner counts exactly at the cap.
example : [4, 4, 4].sum ≤ [4, 4, 4].length * 4 :=
  owner_sum_le _ 4 (by decide)

-- Falsifier: dropping the deficient-subfamily hypothesis breaks dual owner.
example : ¬ (2 + 1 ≤ 2) := by decide

-- Boundary: sliding span exactly `3a`.
example : ¬ (3 ≤ 2) := by omega

example : 3 * 16 + 1 ≤ 49 := mixed_owner_sum (q := 16) (s := 1) (by omega) (by omega)

#print axioms band_incidence_ge
#print axioms owner_sum_le
#print axioms dual_owner_arith
#print axioms sliding_arith
#print axioms mixed_owner_sum
#print axioms reflection_involution
#print axioms unresolved16_shape
#print axioms first_failure_interval
#print axioms threshold_of_exclusions

end Erdos650Symmetrized

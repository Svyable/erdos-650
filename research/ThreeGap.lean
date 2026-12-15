import Lean
set_option autoImplicit false
set_option warningAsError true
namespace ThreeGap

/-- A wide pair has gap above the full divisor range. -/
def gap (a : Nat) (wide : Bool) : Nat := if wide then 2*a else a

theorem gap_label_unique {N a b : Nat} {u v : Bool}
    (ha : a ≤ N) (hb : b ≤ N) (hau : u = true → N < 2*a)
    (hbv : v = true → N < 2*b) (h : gap a u = gap b v) :
    a = b ∧ u = v := by
  cases u <;> cases v <;> simp [gap] at * <;> omega

/-- Arithmetic of the Hermite-style pair bound at a deficient Hall subset.
Here m is the total, s the subset, r the desired matching, g the neighborhood. -/
theorem hall_payment (m s r g : Int)
    (_hs : 1 ≤ s) (hsm : s ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m)
    (hg : 0 ≤ g) (hmain : (r-1)*(r-2) < 6*m-4)
    (hloc : 6*s-4 ≤ g*(g-1)) : r ≤ m-s+g := by
  apply Classical.byContradiction
  intro h
  let d := m-s
  let t := r-1
  let v := t-d
  have hd : 0 ≤ d := by omega
  have hgv : g ≤ v := by omega
  have hv : 0 ≤ v := by omega
  have hvbound : v+1 ≤ s := by omega
  have hmono : g*(g-1) ≤ v*(v-1) := by
    by_cases h0 : g = 0
    · by_cases h1 : v = 0
      · simp [h0,h1]
      · have hp := Int.mul_nonneg hv (show 0 ≤ v-1 by omega)
        simp [h0]
        omega
    · have h1 := Int.mul_le_mul_of_nonneg_right hgv (show 0 ≤ g-1 by omega)
      have h2 := Int.mul_le_mul_of_nonneg_left (show g-1 ≤ v-1 by omega) hv
      exact Int.le_trans h1 h2
  by_cases ht : t ≤ 6
  · have hx := Int.mul_le_mul_of_nonneg_left (show v-1 ≤ 5 by omega) hv
    omega
  · have hx := Int.mul_le_mul_of_nonneg_left (show 6 ≤ 2*t-d-1 by omega) hd
    have heq : v*(v-1)+d*(2*t-d-1)=t*(t-1) := by
      dsimp [v]
      grind
    have htr : t*(t-1) < 6*m-4 := by simpa [t, show r-1-1=r-2 by omega] using hmain
    omega

theorem eight_full_hall (m s g : Int) (hm : m ≤ 8)
    (hs : 1 ≤ s) (hsm : s ≤ m) (hg : 0 ≤ g)
    (hloc : 6*s-4 ≤ g*(g-1)) : s ≤ g := by
  have hp : (m-1)*(m-2) < 6*m-4 := by
    have h1 : 1 ≤ m := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left (show m-2 ≤ 6 by omega) (show 0 ≤ m-1 by omega)
    omega
  have h := hall_payment m s m g hs hsm (by omega) (by omega) hg hp hloc
  omega

/-! ## Controls (QA: positive / falsifier / boundary) -/

/-- Positive: wide label above the divisor range is identified. -/
example : gap 6 true = 12 ∧ gap 6 false = 6 := by decide

/-- Falsifier: without the strict wide threshold `N < 2*a`, uniqueness fails
at the boundary `2*a = N`: `gap 5 true = gap 10 false` with `5 ≠ 10`.
This is why `hau`/`hbv` must be strict. -/
example : gap 5 true = gap 10 false ∧ ¬ (10 < 2 * 5) ∧ (5 : Nat) ≠ 10 := by
  decide

/-- Boundary: `a = N` narrow and `a = N` wide have distinct gaps. -/
example : gap 10 false ≠ gap 10 true := by decide

/-- Positive/boundary: `hall_payment` at the sharp end `m = s = r = g = 8`,
where `hmain` is `42 < 44`. -/
example : (8 : Int) ≤ 8 - 8 + 8 :=
  hall_payment 8 8 8 8 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- Falsifier: dropping the local pair bound `hloc` breaks the conclusion
(`m = s = r = 8`, `g = 0` would force `8 ≤ 0`). -/
example : ¬ ((8 : Int) ≤ 8 - 8 + 0) := by omega

/-- Boundary: `eight_full_hall` at `m = s = g = 8`. -/
example : (8 : Int) ≤ 8 :=
  eight_full_hall 8 8 8 (by omega) (by omega) (by omega)
    (by omega) (by omega)

#print axioms eight_full_hall
#print axioms gap_label_unique
#print axioms hall_payment
end ThreeGap

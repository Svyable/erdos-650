import NineHitWindow
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Erdos650NineHit

/-- The actual union of marked multiples in the strict real width-3N window.
The effective strict upper endpoint is a ceiling, not a floor. -/
noncomputable def realWindowUnion (x : ℝ) (N : Nat) (labels : List Nat) : List Nat :=
  windowUnion (Nat.floor x) (Nat.ceil (x + 3 * (N : ℝ))) labels

theorem mem_realWindowUnion {x : ℝ} {N v : Nat} {labels : List Nat} (hx : 0 ≤ x) :
    v ∈ realWindowUnion x N labels ↔
      x < (v : ℝ) ∧ (v : ℝ) < x + 3 * (N : ℝ) ∧ ∃ f ∈ labels, f ∣ v := by
  unfold realWindowUnion
  rw [mem_windowUnion, Nat.floor_lt hx, ← Nat.add_one_le_iff,
    Nat.add_one_le_ceil_iff]

/-- The ceiling is the smaller endpoint exactly in the integral phase;
the half-integral control is handled by the other endpoint. -/
theorem realWindow_phase (x : ℝ) (N : Nat) (hx : 0 ≤ x) :
    Nat.ceil (x + 3 * (N : ℝ)) =
      Nat.floor x + 3*N + (if x = (Nat.floor x : ℝ) then 0 else 1) := by
  have hshift : Nat.ceil (x + 3 * (N : ℝ)) = Nat.ceil x + 3*N := by
    have hcast : ((3*N : Nat) : ℝ) = 3 * (N : ℝ) := by push_cast; rfl
    rw [← hcast, Nat.ceil_add_natCast hx]
  rw [hshift]
  split
  · rename_i h
    have hc : Nat.ceil x = Nat.floor x := by
      calc
        Nat.ceil x = Nat.ceil (Nat.floor x : ℝ) := congrArg Nat.ceil h
        _ = Nat.floor x := Nat.ceil_natCast _
    omega
  · rename_i h
    have hl : (Nat.floor x : ℝ) < x :=
      lt_of_le_of_ne (Nat.floor_le hx) (Ne.symm h)
    have hc : Nat.floor x + 1 ≤ Nat.ceil x := Nat.add_one_le_ceil_iff.mpr hl
    have hu : Nat.ceil x ≤ Nat.floor x + 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one x).le)
    omega

theorem realWindow_phase_bounds (x : ℝ) (N : Nat) (hx : 0 ≤ x) :
    Nat.floor x + 3*N ≤ Nat.ceil (x + 3 * (N : ℝ)) ∧
      Nat.ceil (x + 3 * (N : ℝ)) ≤ Nat.floor x + 3*N + 1 := by
  rw [realWindow_phase x N hx]
  split <;> omega

/-- Enter the nine-hit argument from the real window without a separate
integer-window model, completeness predicate, or endpoint-phase premise. -/
theorem real_nine_hit_anchor_bounds (x : ℝ) (N d : Nat) (labels : List Nat)
    (hx : 0 ≤ x) (hd : d ∈ labels)
    (hsteps : ∀ a ∈ labels, 0 < a ∧ 3*N ≤ 10*a)
    (hdscale : 3*d ≤ N) (hcard : (realWindowUnion x N labels).length ≤ 15)
    (h9 : (hitRow (realWindowUnion x N labels) d).length = 9) :
    3*N ≤ 10*d ∧ ∀ f ∈ labels, d ≤ f := by
  have hphase := realWindow_phase_bounds x N hx
  constructor
  · exact nine_hit_width_bound _ _ _ _ _ (hsteps d hd).1 hd hphase.1 h9
  · intro f hf
    exact nine_hit_anchor_le_selected_step _ _ _ _ _ _ hf hsteps hdscale
      hcard (by omega) hphase.1 hphase.2

#print axioms mem_realWindowUnion
#print axioms realWindow_phase
#print axioms realWindow_phase_bounds
#print axioms real_nine_hit_anchor_bounds

end Erdos650NineHit

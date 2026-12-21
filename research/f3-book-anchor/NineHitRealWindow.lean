import NineHitWindow
import NineHitSlots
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
    have hcast : ((3*N : Nat) : ℝ) = 3 * (N : ℝ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]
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

/-- Exactly nine hits give the ten-step width bound in the real model. -/
theorem real_nine_hit_width (x : ℝ) (N d : Nat) (labels : List Nat)
    (hx : 0 ≤ x) (hd : 0 < d) (hdmem : d ∈ labels)
    (h9 : (hitRow (realWindowUnion x N labels) d).length = 9) :
    3*N ≤ 10*d := by
  exact nine_hit_width_bound _ _ _ _ _ hd hdmem (realWindow_phase_bounds x N hx).1 h9

/-- Enter the minimum-step argument without a duplicate integer-window model. -/
theorem real_nine_hit_anchor_minimum (x : ℝ) (N d : Nat) (labels : List Nat)
    (hx : 0 ≤ x) (hsteps : ∀ a ∈ labels, 0 < a ∧ 3*N ≤ 10*a)
    (hdscale : 3*d ≤ N) (hcard : (realWindowUnion x N labels).length ≤ 15)
    (h9 : 9 ≤ (hitRow (realWindowUnion x N labels) d).length) :
    ∀ f ∈ labels, d ≤ f := by
  intro f hf
  have hphase := realWindow_phase_bounds x N hx
  exact nine_hit_anchor_le_selected_step _ _ _ _ _ _ hf hsteps hdscale
    hcard h9 hphase.1 hphase.2

/-- In real coordinates a row has three consecutive hits unless its step
equals N and the left endpoint itself is an aligned multiple of N. -/
theorem real_three_consecutive_or_aligned {x : ℝ} {N f : Nat}
    (hx : 0 ≤ x) (hf : 0 < f) (hfN : f ≤ N) :
    (∃ a : Nat, x < (a : ℝ) ∧ (a : ℝ) + 2*(f : ℝ) < x + 3*(N : ℝ) ∧ f ∣ a) ∨
    (f = N ∧ x = (Nat.floor x : ℝ) ∧ f ∣ Nat.floor x) := by
  have hphase := realWindow_phase_bounds x N hx
  rcases three_consecutive_or_exception hf hfN hphase.1 with h | h
  · obtain ⟨a, ha, hu, hdvd⟩ := h
    have hu' := Nat.add_one_le_ceil_iff.mp (Nat.succ_le_of_lt hu)
    have hu'' : (a : ℝ) + 2*(f : ℝ) < x + 3*(N : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hu'
    exact Or.inl ⟨a, (Nat.floor_lt hx).mp ha, hu'', hdvd⟩
  · obtain ⟨hstep, hup, hdvd⟩ := h
    have heq : x = (Nat.floor x : ℝ) := by
      by_contra hne
      have hformula := realWindow_phase x N hx
      simp only [if_neg hne] at hformula
      omega
    exact Or.inr ⟨hstep, heq, hdvd⟩

#print axioms mem_realWindowUnion
#print axioms realWindow_phase
#print axioms realWindow_phase_bounds
#print axioms real_nine_hit_width
#print axioms real_nine_hit_anchor_minimum
#print axioms real_three_consecutive_or_aligned

end Erdos650NineHit

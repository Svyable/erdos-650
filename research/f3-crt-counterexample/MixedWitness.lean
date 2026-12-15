import MiddleMultiplicity
import Fifteen

/-! Only mixtures of single and double hits can violate the proposed
coefficients at arbitrarily large sizes. All counts refer to one window. -/
set_option autoImplicit false
namespace Erdos650Three
open Real Finset

private theorem alpha_upper : kitExponent ≤ 9/16 := by
  exact Fifteen.fifteen_bound.le.trans (by norm_num)

theorem share {g b t : ℕ} {c K r : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ c) (hr : 1 ≤ r)
    (hnum : c^16*r^9 ≤ K^16)
    (ht : K * (b:ℝ)^kitExponent ≤ (t:ℝ))
    (fail : (t:ℝ) < c*(g:ℝ)^kitExponent) : r*(b:ℝ) < (g:ℝ) := by
  by_contra! hs
  have hp : 0 ≤ kitExponent := by linarith [kitExponent_ge]
  have h : c*r^kitExponent ≤ K := by
    apply le_of_pow_le_pow_left₀ (n := 16) (by decide) hk
    rw [mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ r)]
    have he : kitExponent * (↑(16:ℕ) : ℝ) ≤ (↑(9:ℕ) : ℝ) := by
      norm_num
      linarith [alpha_upper]
    have hu := rpow_le_rpow_of_exponent_le hr he
    rw [rpow_natCast] at hu
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hnum
  apply (not_le.mpr fail)
  calc
    _ ≤ c*(r*b)^kitExponent := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hs hp) hc
    _ = c*r^kitExponent*(b:ℝ)^kitExponent := by
      rw [mul_rpow (by linarith : 0 ≤ r) (by positivity), mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity)).trans ht

/-- Explicit sublinear error for the labels with at least three middle hits. -/
theorem triple_power {g h t : ℕ} (hg : 0 < g)
    (many : 729*h^4 ≤ t^7) (fail : (t:ℝ) < 3*(g:ℝ)^kitExponent) :
    h^64 ≤ 3^16*g^63 := by
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hv : (h:ℝ)^4 ≤ 3*((g:ℝ)^kitExponent)^7 := by
    have h₁ : 729*(h:ℝ)^4 ≤ (t:ℝ)^7 := by exact_mod_cast many
    have h₂ := h₁.trans (pow_le_pow_left₀ (by positivity) fail.le 7)
    rw [mul_pow] at h₂
    linarith only [h₂]
  have hh := pow_le_pow_left₀ (by positivity) hv 16
  rw [← pow_mul,mul_pow,← pow_mul,← Real.rpow_mul_natCast (by positivity : 0 ≤ (g:ℝ))] at hh
  have he : kitExponent * (↑(7*16:ℕ) : ℝ) ≤ (↑(63:ℕ) : ℝ) := by
    norm_num
    linarith [alpha_upper]
  have hu := rpow_le_rpow_of_exponent_le hg' he
  rw [rpow_natCast] at hu
  have hfinal := hh.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  norm_num only [show 4*16 = (64:ℕ) by decide] at hfinal
  exact_mod_cast hfinal

/-- Each target forces upper bounds on both main classes, on the same labels. -/
def Mixed (c : ℝ) (g s d h : ℕ) : Prop :=
  s+d+h = g ∧ h^64 ≤ 3^16*g^63 ∧
  (c = 227/100 → 1000*s < 816*g ∧ 1000*d < 442*g) ∧
  (c = 25039/10000 → 1000*s < 971*g ∧ 1000*d < 527*g)

theorem mixed_witness (m : ℕ) {c : ℝ}
    (hc : c = 227/100 ∨ c = 25039/10000)
    (fail : (f3 m:ℝ) < min (m:ℝ) (c*((m-1:ℕ):ℝ)^kitExponent)) :
    ∃ (x : ℝ) (N : ℕ) (A T : Finset ℕ), 1 ≤ x ∧
      (∀ a ∈ A, 0 < a ∧ a < N) ∧
      (∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) ∧
      m ≤ A.card + f3 m ∧ A.card ≤ m ∧ T.card ≤ A.card ∧ T.card ≤ f3 m ∧
      (T.card:ℝ) < c*(A.card:ℝ)^kitExponent ∧
      Mixed c A.card (singles x N A).card (doubles x N A).card (triples x N A).card := by
  by_contra hf
  apply (not_le.mpr fail)
  apply hall_coefficient_large m (by rcases hc with rfl|rfl <;> norm_num)
  intro x hx N A T ha cov hl hm ht hr
  by_contra! bad
  have hx0 : 0 ≤ x := by linarith
  have hs := (middle_thresholds x hx0 N A T ha cov).1
  have hd := double_bound x hx0 N A T ha cov
  have hh := triple_bound x hx0 N A T ha cov
  have hpos : 0 < A.card := by
    have : f3 m < m := by exact_mod_cast (lt_min_iff.mp fail).1
    omega
  have hu : c ≤ 3 := by rcases hc with rfl|rfl <;> norm_num
  apply hf
  refine ⟨x,N,A,T,hx,ha,cov,hl,hm,ht,hr,bad,count_split _ _ _,
    triple_power hpos hh (bad.trans_le (mul_le_mul_of_nonneg_right hu (by positivity))),?_,?_⟩
  · intro he
    rw [he] at bad
    have hs' := share (r := 1000/816) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs bad
    have hd' := share (r := 1000/442) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd bad
    constructor <;> apply Nat.cast_lt (α := ℝ) |>.mp <;> push_cast <;> linarith
  · intro he
    rw [he] at bad
    have hs' := share (r := 1000/971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs bad
    have hd' := share (r := 1000/527) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd bad
    constructor <;> apply Nat.cast_lt (α := ℝ) |>.mp <;> push_cast <;> linarith

end Erdos650Three
#print axioms Erdos650Three.triple_power
#print axioms Erdos650Three.mixed_witness
#print axioms Erdos650Three.share

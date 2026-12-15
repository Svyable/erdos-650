import BalancedGap
import FiniteMatchingExponent

/-! Apply the projection-budget gap to the signed kit of PR 87.
The full-rank case adapts the power comparison in StrictMatching. -/
set_option autoImplicit false
namespace Erdos650Three
open Real

private theorem budget_full_slack {m : ℕ} (hm : 2 ≤ m) (hfull : m ≤ f3 m) :
    log 2 ≤ 11 * (2*(f3 m : ℝ)^6 - 1) *
      (log (f3 m) - kitExponent * log ((2*m-1 : ℕ) : ℝ)) := by
  have h : (2*m-1)^5 ≤ m^8 := by
    by_cases h4 : 4 ≤ m
    · calc
        _ ≤ (2*m)^5 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        _ = 2^5*m^5 := mul_pow _ _ _
        _ ≤ m^3*m^5 := Nat.mul_le_mul_right _ ((by decide : 2^5 ≤ 4^3).trans
          (Nat.pow_le_pow_left h4 3))
        _ = m^8 := by ring
    · rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl <;> decide
  have hp : 2 ≤ ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2*m-1 by omega)
  have he : ((2*m-1 : ℕ) : ℝ)^5 ≤ (m : ℝ)^8 := by exact_mod_cast h
  have hu := log_le_log (by positivity) he
  rw [log_pow,log_pow] at hu
  norm_num at hu
  have h0 := log_pos (by norm_num : (1:ℝ)<2)
  have h1 := log_le_log (by norm_num : (0:ℝ)<2) hp
  have h2 := mul_le_mul_of_nonneg_right f3_growth.2.2.2.le (h0.trans_le h1).le
  have hl : log m ≤ log (f3 m) :=
    log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hfull)
  have hp6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ f3 m by exact_mod_cast hm.trans hfull) 6
  refine le_trans (b := 40 * (log (f3 m) - kitExponent * log ((2*m-1 : ℕ) : ℝ))) ?_ ?_
  · linarith only [hu,h1,h2,hl]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp6]) (by linarith only [hu,h0,h1,h2,hl])

theorem matching_budget_gap
    {m : ℕ} (hm : 2 ≤ m) :
    log 2 ≤ 11 * (2*(f3 m : ℝ)^6 - 1) *
      (log (f3 m) - kitExponent * log ((2*m-1 : ℕ) : ℝ)) := by
  have hm' := kit_pred_le_f3 m
  rcases le_total m (K (m-1)) with hle | hle
  · rw [min_eq_left hle] at hm'
    exact budget_full_slack hm hm'
  · rw [min_eq_right hle] at hm'
    obtain ⟨G,hG,hx,hy,hs⟩ := signed_kit_projections (show 0 < m-1 by omega)
    have hg : (differences G).card = 2*m-1 := by omega
    rw [← hg]
    exact projection_budget_gap G (f3 m) (show 2 ≤ (differences G).card by omega) (hx.trans hm') (hy.trans hm') (hs.trans hm')


end Erdos650Three
#print axioms Erdos650Three.matching_budget_gap

import StrictConstant
import Nineteen
import FiniteMatchingExponent

/-! The path obstruction, at every large matching size and for arbitrary varying widths. -/
set_option autoImplicit false
namespace Constant3b
open Erdos650Three Real Filter

noncomputable def path19 : ℝ :=
  (17789888414206935498051938874772894751100085774683103512618163097637413010956251806586439824934702447768752707713334117817725712753076366265098152806610836585089843783464952539457960698541979926963259305720567368471162036187718409610618512645357688971697365602346798888639749861240875481063584045 : ℝ) /
  10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem path19_pos : 0 < path19 := by unfold path19; positivity

theorem exponent19 : kitExponent < 1/path19 := by
  rw [path19,one_div,inv_div]
  exact Nineteen.nineteen_bound

theorem c3b_nineteen : path19 < C3b := by
  have hp : 0 < kitExponent := lt_of_lt_of_le (by norm_num) kitExponent_ge
  rw [sharp_exponent,lt_div_iff₀ hp,mul_comm]
  exact (lt_div_iff₀ path19_pos).mp exponent19

/-- Failure of the constant-one test from PR 87. -/
theorem signed_failure19 :
    ¬ ∀ m : ℕ, 2 ≤ m →
      1/path19 ≤ log (f3 m) / log ((2*m-1 : ℕ) : ℝ) := by
  rw [← projection_iff_signed_matching,projection_iff]
  exact not_le.mpr exponent19

theorem all_large_failure19 :
    ∀ᶠ m : ℕ in atTop, ∀ c ∈ Set.Ico (3:ℝ) 4,
      log (widthRank c m) / log ((2*m-1 : ℕ) : ℝ) < 1/path19 :=
  eventual_failure exponent19

end Constant3b
#print axioms Constant3b.exponent19
#print axioms Constant3b.c3b_nineteen
#print axioms Constant3b.signed_failure19
#print axioms Constant3b.all_large_failure19

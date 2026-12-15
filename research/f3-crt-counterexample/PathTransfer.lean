import WidthExponent
import Seventeen
import Constant3b

/-! Uniform power obstruction for open matching windows, including widths below three. -/
set_option autoImplicit false
namespace Constant3b
open Filter Real Erdos650Three

theorem uniform_power_obstruction {b : ℝ} (hb : kitExponent < b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, c < 4 →
      (widthRank c m : ℝ) < ε * (m : ℝ)^b := by
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun m : ℕ => log (f3 m) / log m + (log 6 - log ε) / log m)
      atTop (nhds kitExponent) := by
    simpa only [add_zero] using f3_log_limit.add (hlog.const_div_atTop (log 6 - log ε))
  filter_upwards [eventually_ge_atTop 6,hu.eventually (gt_mem_nhds hb)] with m hm h
  intro c hc
  have hf : 0 < f3 m := by
    have := K_pos (show 0 < m-1 by omega)
    have := kit_pred_le_f3 m
    omega
  have h6 : widthRank c m ≤ f3 m * 6 := by
    have := width_le_three_K hc m
    have := K_le_succ_f3 hm
    omega
  have mp : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have pos : 0 < (m:ℝ) := by linarith
  apply lt_of_le_of_lt (show (widthRank c m:ℝ) ≤ (f3 m:ℝ)*6 by exact_mod_cast h6)
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by norm_num),log_mul he.ne' (by positivity),log_rpow pos]
  change log (f3 m) / log m + (log 6 - log ε) / log m < b at h
  rw [← add_div,div_lt_iff₀ (log_pos mp)] at h
  linarith

theorem c3b_seventeen :
    (177898884142069354980519388747728947511000857746831035126181630976374130109562518065864398249347024477687527077133341178177257127530763662650981528066108365850 : ℝ) /
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < C3b := by
  rw [sharp_exponent,div_lt_div_iff₀ (by norm_num) (lt_of_lt_of_le (by norm_num) kitExponent_ge),
    one_mul,mul_comm]
  exact (lt_div_iff₀ (by norm_num)).mp Seventeen.seventeen_bound

theorem seventeen_all_widths {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, c < 4 →
      (widthRank c m : ℝ) < ε * (m : ℝ)^
        ((100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) /
         177898884142069354980519388747728947511000857746831035126181630976374130109562518065864398249347024477687527077133341178177257127530763662650981528066108365850) :=
  uniform_power_obstruction Seventeen.seventeen_bound he

end Constant3b
#print axioms Constant3b.uniform_power_obstruction
#print axioms Constant3b.c3b_seventeen
#print axioms Constant3b.seventeen_all_widths

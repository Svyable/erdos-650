import WidthThree

/-!
# Projection criterion throughout the width interval [3,4)

The multiplier may vary arbitrarily with the number of labels, including
along sequences converging to 4. The logarithmic exponent is constant and
the optimal inequality already holds at each finite size.
-/
set_option autoImplicit false
namespace Erdos650Three
open Real Filter

private theorem f3_ge_one {m : ℕ} (hm : 2 ≤ m) : 1 ≤ f3 m := by
  have := K_pos (show 0 < m-1 by omega)
  have := kit_pred_le_f3 m
  omega

theorem width_sandwich {c : ℝ} (hc : c ∈ Set.Ico (3:ℝ) 4) {m : ℕ} (hm : 6 ≤ m) :
    f3 m ≤ widthRank c m ∧ widthRank c m ≤ 3 * f3 m + 3 := by
  refine ⟨f3_le_widthRank hc.1 m, (width_le_three_K hc.2 m).trans ?_⟩
  have := K_le_succ_f3 hm
  omega

theorem width_log_limit (w : ℕ → ℝ) (hw : ∀ m, w m ∈ Set.Ico (3:ℝ) 4) :
    Tendsto (fun m : ℕ => log (widthRank (w m) m) / log m) atTop (nhds kitExponent) := by
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun m : ℕ => log (f3 m) / log m + log 6 / log m)
      atTop (nhds kitExponent) := by
    simpa only [add_zero] using f3_log_limit.add (hlog.const_div_atTop (log 6))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' f3_log_limit hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast (show 0 < f3 m from f3_ge_one hm))
        (by exact_mod_cast f3_le_widthRank (hw m).1 m))
      (log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
  · filter_upwards [eventually_ge_atTop 6] with m hm
    obtain ⟨hlo,hhi⟩ := width_sandwich (hw m) hm
    have hf : 0 < f3 m := f3_ge_one (by omega)
    have h6 : widthRank (w m) m ≤ f3 m * 6 := by omega
    have h : log (widthRank (w m) m) ≤ log ((f3 m:ℝ)*6) :=
      log_le_log (by exact_mod_cast (show 0 < widthRank (w m) m by omega)) (by exact_mod_cast h6)
    rw [log_mul (by positivity) (by norm_num)] at h
    have := div_le_div_of_nonneg_right h
      (log_nonneg (by exact_mod_cast (show 1 ≤ m by omega) : (1:ℝ) ≤ m))
    rw [add_div] at this
    exact this

/-- The same finite criterion applies to every sequence of widths. -/
theorem projection_iff_width_matching (w : ℕ → ℝ) (hw : ∀ m, w m ∈ Set.Ico (3:ℝ) 4)
    (x : ℝ) : ProjectionBound x ↔
      ∀ m : ℕ, 2 ≤ m → x ≤ log (widthRank (w m) m) / log ((2*m-1 : ℕ) : ℝ) := by
  constructor
  · intro hx m hm
    have hp : 1 < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2*m-1 by omega)
    exact ((projection_iff_signed_matching x).mp hx m hm).trans
      (div_le_div_of_nonneg_right
        (log_le_log (by exact_mod_cast (show 0 < f3 m from f3_ge_one hm))
          (by exact_mod_cast f3_le_widthRank (hw m).1 m)) (log_pos hp).le)
  intro hx
  rw [projection_iff]
  apply ge_of_tendsto (width_log_limit w hw)
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hpos : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hle : (m : ℝ) ≤ ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*m-1 by omega)
  have hf := (f3_ge_one hm).trans (f3_le_widthRank (hw m).1 m)
  exact (hx m hm).trans (div_le_div_of_nonneg_left
    (log_nonneg (by exact_mod_cast hf)) (log_pos hpos) (log_le_log (by positivity) hle))

end Erdos650Three

#print axioms Erdos650Three.width_sandwich
#print axioms Erdos650Three.width_log_limit
#print axioms Erdos650Three.projection_iff_width_matching

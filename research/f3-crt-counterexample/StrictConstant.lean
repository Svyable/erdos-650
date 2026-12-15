import Constant3b
import StrictMatching
import WidthExponent

/-!
# Strict finite witnesses for the optimal real constant

The following uses the names and orientation of the proposed optimization
constant. The endpoint remains the least valid exponent. Equality fails for
every configuration having at least two differences.
-/
set_option autoImplicit false
namespace Constant3b
open Finset Real Erdos650Three Filter

theorem c3b_strict (A B : Finset ℝ) (G : Finset (ℝ × ℝ))
    (h : G ⊆ A.product B) (hm : 2 ≤ (partialDiff G).card) :
    ((partialDiff G).card : ℝ) <
      ((max (max A.card B.card) (partialSum G).card : ℕ) : ℝ) ^ C3b := by
  let r := max (max A.card B.card) (partialSum G).card
  let m := (partialDiff G).card
  have hx : (G.image Prod.fst).card ≤ r := by
    refine le_trans ?_ ((le_max_left A.card B.card).trans (le_max_left _ _))
    exact card_le_card (image_subset_iff.mpr (fun z hz => (mem_product.mp (h hz)).1))
  have hy : (G.image Prod.snd).card ≤ r := by
    refine le_trans ?_ ((le_max_right A.card B.card).trans (le_max_left _ _))
    exact card_le_card (image_subset_iff.mpr (fun z hz => (mem_product.mp (h hz)).2))
  have ne : G.Nonempty := Finset.Nonempty.of_image (show (partialDiff G).Nonempty from
    card_pos.mp (by omega))
  have hr : (0:ℝ) < r := by exact_mod_cast (card_pos.mpr (ne.image Prod.fst)).trans_le hx
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have ht := group_projection_gap G r hm hx hy (le_max_right _ _)
  have hv := (log_pos (by norm_num : (1:ℝ)<2)).trans_le ht
  change 0 < 11 * (4*(m:ℝ)^6 - 1) * (log r - kitExponent * log m) at hv
  have hp : (1:ℝ) ≤ (m:ℝ)^6 := one_le_pow₀ hm'.le
  have hk : 0 < kitExponent := lt_of_lt_of_le (by norm_num) kitExponent_ge
  change (m:ℝ) < (r:ℝ)^C3b
  rw [← log_lt_log_iff (zero_lt_one.trans hm') (rpow_pos_of_pos hr _),
    log_rpow hr,sharp_exponent,one_div,lt_inv_mul_iff₀ hk]
  by_contra! hh
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (by linarith only [hp]) (sub_nonpos.mpr hh))) hv

theorem strict_width {c : ℝ} (hc : 3 ≤ c) {m : ℕ} (hm : 2 ≤ m) :
    ((2*m-1 : ℕ):ℝ)^(1/C3b) < widthRank c m := by
  have hp : 1 < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2*m-1 by omega)
  have hf : 0 < f3 m := by
    have := K_pos (show 0 < m-1 by omega)
    have := kit_pred_le_f3 m
    omega
  refine lt_of_lt_of_le (b := (f3 m : ℝ)) ?_ (by exact_mod_cast f3_le_widthRank hc m)
  rw [sharp_exponent,one_div_one_div,← log_lt_log_iff
    (rpow_pos_of_pos (zero_lt_one.trans hp) _) (by exact_mod_cast hf), log_rpow (zero_lt_one.trans hp)]
  exact (lt_div_iff₀ (log_pos hp)).mp (strict_matching hm)

/-- Every exponent above the endpoint fails at all sufficiently large
sizes, with one threshold for the entire interval of widths. -/
theorem eventual_failure {x : ℝ} (hx : kitExponent < x) :
    ∀ᶠ m : ℕ in atTop, ∀ c ∈ Set.Ico (3:ℝ) 4,
      log (widthRank c m) / log ((2*m-1 : ℕ) : ℝ) < x := by
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun m : ℕ => log (f3 m) / log m + log 6 / log m)
      atTop (nhds kitExponent) := by
    simpa only [add_zero] using f3_log_limit.add (hlog.const_div_atTop (log 6))
  filter_upwards [eventually_ge_atTop 6, hu.eventually (gt_mem_nhds hx)] with m hm hupper
  intro c hc
  obtain ⟨hlo,hhi⟩ := width_sandwich hc hm
  have hf : 0 < f3 m := by
    have := K_pos (show 0 < m-1 by omega)
    have := kit_pred_le_f3 m
    omega
  have h6 : widthRank c m ≤ f3 m * 6 := by omega
  have h : log (widthRank c m) ≤ log ((f3 m:ℝ)*6) :=
    log_le_log (by exact_mod_cast (show 0 < widthRank c m by omega)) (by exact_mod_cast h6)
  rw [log_mul (by positivity) (by norm_num)] at h
  have hpos : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hle : (m : ℝ) ≤ ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*m-1 by omega)
  have ha := div_le_div_of_nonneg_right h (log_pos hpos).le
  rw [add_div] at ha
  have hn : 1 ≤ (widthRank c m : ℝ) := by exact_mod_cast (show 1 ≤ widthRank c m by omega)
  exact lt_of_le_of_lt ((div_le_div_of_nonneg_left
    (log_nonneg hn) (log_pos hpos) (log_le_log (by positivity) hle)).trans ha) hupper

/-- One exponent passes all widths at least 3 up to M, then fails
simultaneously for all widths in [3,4) at every sufficiently large size. -/
theorem uniform_cutoff (M : ℕ) :
    ∃ x : ℝ, 1/C3b < x ∧
      (∀ (c : ℝ), 3 ≤ c → ∀ m : ℕ, 2 ≤ m → m ≤ M →
        x ≤ log (widthRank c m) / log ((2*m-1 : ℕ) : ℝ)) ∧
      (∀ᶠ m : ℕ in atTop, M < m ∧ ∀ c ∈ Set.Ico (3:ℝ) 4,
        log (widthRank c m) / log ((2*m-1 : ℕ) : ℝ) < x) := by
  rw [sharp_exponent,one_div_one_div]
  obtain ⟨x,hx,hl,_⟩ := matching_cutoff M
  have small (c : ℝ) (hc : 3 ≤ c) (m : ℕ) (hm : 2 ≤ m) (h : m ≤ M) :
      x ≤ log (widthRank c m) / log ((2*m-1 : ℕ) : ℝ) := by
    have hf : 0 < f3 m := by
      have := K_pos (show 0 < m-1 by omega)
      have := kit_pred_le_f3 m
      omega
    have hp : 1 < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2*m-1 by omega)
    exact (hl m hm h).trans (div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast hf) (by exact_mod_cast f3_le_widthRank hc m)) (log_pos hp).le)
  exact ⟨x,hx,small,(eventually_gt_atTop M).and (eventual_failure hx)⟩

end Constant3b
#print axioms Constant3b.c3b_strict
#print axioms Constant3b.strict_width
#print axioms Constant3b.eventual_failure
#print axioms Constant3b.uniform_cutoff

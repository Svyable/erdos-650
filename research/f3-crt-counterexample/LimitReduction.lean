import MixedWitness

/-! A failure below the limiting target produces arbitrarily large
families containing only single and double hits in a strict density band. -/
set_option autoImplicit false
namespace Erdos650Three
open Real Finset Filter

private theorem small_power {a m C δ : ℝ} (n : ℕ)
    (hm : 0 < m) (hd : 0 < δ) (h : a^(n+1) ≤ C*m^n)
    (hl : C/δ^(n+1) < m) : a < δ*m := by
  by_contra! bad
  have ht := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hl)
    (show 0 < m^n by positivity)
  have he : C*m^n < (δ*m)^(n+1) := by
    rw [mul_pow,pow_succ m]
    exact ht.trans_eq (by ring)
  exact (not_lt.mpr h) (he.trans_le (pow_le_pow_left₀ (by positivity) bad _))

private theorem large_cover {m : ℕ} (hm : 2 ≤ m) (hf : f3 m < m) :
    ∃ (x : ℝ) (N : ℕ) (A T : Finset ℕ), 1 ≤ x ∧
      (∀ a ∈ A, 0 < a ∧ a < N) ∧
      (∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) ∧
      m ≤ A.card + f3 m ∧ A.card ≤ m ∧ T.card ≤ f3 m := by
  by_contra h
  have hu : min (m:ℝ) ((m:ℝ)*((m-1:ℕ):ℝ)^kitExponent) ≤ (f3 m:ℝ) := by
    apply hall_coefficient_large m (by positivity)
    intro x hx N A T ha cov hl hmA _ ht
    exact (h ⟨x,N,A,T,hx,ha,cov,hl,hmA,ht⟩).elim
  have he := one_le_rpow (by exact_mod_cast (show 1 ≤ m-1 by omega) :
    (1:ℝ) ≤ ((m-1:ℕ):ℝ)) (by linarith [kitExponent_ge] : 0 ≤ kitExponent)
  rw [min_eq_left (le_mul_of_one_le_right (by positivity) he)] at hu
  exact (not_le.mpr hf) (by exact_mod_cast hu)

/-- The only remaining local input. The band has strict endpoints and
there are no labels with a third hit in the middle. -/
def TwoHitBand : Prop :=
  ∀ᶠ g : ℕ in atTop, ∀ (x : ℝ), 1 ≤ x → ∀ (N : ℕ) (B T : Finset ℕ),
    (∀ a ∈ B, 0 < a ∧ a < N) →
    (∀ a ∈ B, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) →
    B.card = g → triples x N B = ∅ →
    29*g < 1000*(doubles x N B).card → 1000*(doubles x N B).card < 527*g →
    25039/10000 * (g:ℝ)^kitExponent ≤ (T.card:ℝ)

def ShortCover (K : ℝ) : Prop :=
    ∀ᶠ g : ℕ in atTop, ∀ (x : ℝ), 1 ≤ x → ∀ (N : ℕ) (B T : Finset ℕ),
      (∀ a ∈ B, 0 < a ∧ a < N) →
      (∀ a ∈ B, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) →
      B.card = g → triples x N B = ∅ →
      K * (g:ℝ)^kitExponent ≤ (T.card:ℝ)

private theorem remove_band (band : TwoHitBand) : ShortCover (25039/10000) := by
  unfold ShortCover
  unfold TwoHitBand at band
  filter_upwards [band] with g h
  intro x hx N B T ha cov he ht
  subst g
  by_contra! bad
  have hs := (middle_thresholds x (by linarith) N B T ha cov).1
  have hd := double_bound x (by linarith) N B T ha cov
  have hs' := share (r := 1000/971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs bad
  have hd' := share (r := 1000/527) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd bad
  have hsplit := count_split x N B
  rw [ht,card_empty,add_zero] at hsplit
  have h₁ : 1000*(singles x N B).card < 971*B.card := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith
  apply (not_le.mpr bad)
  apply h x hx N B T ha cov rfl ht (by omega)
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  linarith

private theorem scaled {c m b K : ℝ} (hK : 0 < K) (hc : 0 < c) (hm : 0 < m)
    (hb : c*m ≤ K*b) (hbm : b ≤ m) :
    c*m^kitExponent ≤ K*b^kitExponent := by
  have hp : 0 < b := by exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hc hm) hb) hK.le
  have hr := (one_le_div hp).mpr hbm
  have h : (m/b)^kitExponent ≤ m/b :=
    (rpow_le_rpow_of_exponent_le hr (by linarith [f3_growth.2.2.2] : kitExponent ≤ 1)).trans
      (rpow_one _).le
  have h' : c*(m/b)^kitExponent ≤ K := by
    apply (mul_le_mul_of_nonneg_left h hc.le).trans
    rw [← mul_div_assoc,div_le_iff₀ hp]
    exact hb
  rw [div_rpow hm.le hp.le,← mul_div_assoc,div_le_iff₀ (by positivity)] at h'
  exact h'

theorem limit_from_local {K : ℝ} (hK : 0 < K) (hk : K ≤ 3) (localBound : ShortCover K)
    (c : ℝ) (hc : c < K) :
    ∀ᶠ m : ℕ in atTop, c*(m:ℝ)^kitExponent ≤ (f3 m:ℝ) := by
  by_cases cp : 0 < c
  swap
  · exact Eventually.of_forall fun m =>
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt cp) (by positivity)).trans (by positivity)
  unfold ShortCover at localBound
  obtain ⟨g₀,hg₀⟩ := eventually_atTop.1 localBound
  let δ := (K-c)/10
  have hd : 0 < δ := by unfold δ; linarith
  have hd' : δ < 1/3 := by unfold δ; linarith
  have hlarge : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (3*g₀),
    hlarge.eventually (eventually_gt_atTop ((3:ℝ)^5/δ^5)),
    hlarge.eventually (eventually_gt_atTop ((3:ℝ)^16/δ^64))] with m hm hg h₁ h₂
  by_contra! bad
  have hp : 0 < m := by omega
  have hpm : (0:ℝ) < m := by exact_mod_cast hp
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hp
  have hu : (f3 m:ℝ) < 3*(m:ℝ)^kitExponent :=
    bad.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hf : (f3 m:ℝ)^5 ≤ 3^5*(m:ℝ)^4 := by
    have h := pow_le_pow_left₀ (by positivity) hu.le 5
    rw [mul_pow,← Real.rpow_mul_natCast hpm.le] at h
    have he : kitExponent * (↑(5:ℕ) : ℝ) ≤ (↑(4:ℕ) : ℝ) := by
      norm_num
      linarith [f3_growth.2.2.2]
    have h' := rpow_le_rpow_of_exponent_le hm1 he
    rw [rpow_natCast] at h'
    exact h.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  have hfs := small_power 4 hpm hd hf h₁
  have hfm : f3 m < m := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    nlinarith
  obtain ⟨x,N,A,T,hx,ha,cov,hl,hmA,ht⟩ := large_cover hm hfm
  let H := triples x N A
  let B := A \ H
  have hs : H ⊆ A := filter_subset _ _
  have he : B.card + H.card = A.card := card_sdiff_add_card_eq_card hs
  have hh : H.card^64 ≤ 3^16*m^63 := triple_power hp
    (triple_bound x (by linarith) N A T ha cov)
    (lt_of_le_of_lt (by exact_mod_cast ht : (T.card:ℝ) ≤ f3 m) hu)
  have hhs := small_power 63 hpm hd (by exact_mod_cast hh :
    (H.card:ℝ)^64 ≤ 3^16*(m:ℝ)^63) h₂
  have hsum : (m:ℝ) ≤ (B.card:ℝ) + H.card + f3 m := by
    exact_mod_cast (show m ≤ B.card + H.card + f3 m by omega)
  have hb : g₀ ≤ B.card := by
    have h3 : (m:ℝ) ≤ 3*B.card := by nlinarith
    have h3' : m ≤ 3*B.card := by exact_mod_cast h3
    omega
  have hempty : triples x N B = ∅ := by
    ext d
    simp [triples,B,H]
    tauto
  have hlocal := hg₀ B.card hb x hx N B T
    (fun a h => ha a (mem_sdiff.mp h).1) (fun a h => cov a (mem_sdiff.mp h).1) rfl hempty
  apply (not_le.mpr bad)
  refine (scaled hK cp hpm (b := (B.card:ℝ)) ?_ ?_).trans
    (hlocal.trans (by exact_mod_cast ht))
  · unfold δ at hfs hhs
    have loss : (m:ℝ) - B.card < 2*((K-c)/10*m) := by linarith
    have aux := mul_lt_mul_of_pos_left loss hK
    have aux' := mul_le_mul_of_nonneg_right hk (show 0 ≤ (K-c)*(m:ℝ) by exact mul_nonneg (sub_nonneg.mpr hc.le) hpm.le)
    nlinarith only [aux,aux',mul_pos (sub_pos.mpr hc) hpm]
  · exact_mod_cast (show B.card ≤ m by omega)

/-- Liminf formulation with the original denominator m^α and no loss
in the target coefficient. Only the two-hit band remains as a premise. -/
theorem limit_of_two_hit_band (band : TwoHitBand) (c : ℝ) (hc : c < 25039/10000) :
    ∀ᶠ m : ℕ in atTop, c*(m:ℝ)^kitExponent ≤ (f3 m:ℝ) :=
  limit_from_local (by norm_num) (by norm_num) (remove_band band) c hc

end Erdos650Three
#print axioms Erdos650Three.limit_of_two_hit_band
#print axioms Erdos650Three.limit_from_local

import KitComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Existence of the open-window matching exponent

Formalization of the logarithmic growth argument from GENERALIZED.md.
The least kit costs are monotone and submultiplicative. Comparing m with
adjacent powers of any fixed base proves convergence along all integers.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Filter Real

theorem K_mono : Monotone K := by
  intro m n h
  obtain ⟨A,⟨D,p,hD,hp⟩,ha⟩ := K_hit n
  obtain ⟨E,sub,he⟩ := exists_subset_card_eq (show m ≤ D.card by omega)
  rw [← ha]
  exact K_le_of_kit ⟨E,p,he,fun a h => hp a (sub h)⟩

theorem K_pos {m : ℕ} (hm : 0 < m) : 0 < K m := by
  obtain ⟨A,⟨D,p,hD,hp⟩,ha⟩ := K_hit m
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < D.card by omega)
  rw [← ha]
  exact card_pos.mpr ⟨p d,(hp d hd).2.1⟩

theorem K_tensor (m n : ℕ) : K (m*n) ≤ K m * K n := by
  obtain ⟨A,⟨D,p,hD,hp⟩,ha⟩ := K_hit m
  obtain ⟨B,⟨E,q,hE,hq⟩,hb⟩ := K_hit n
  let C := D.sup id + 1
  let f (z : ℕ × ℕ) := z.1 + C*z.2
  have hc (d : ℕ) (hd : d ∈ D) : d < C := Nat.lt_succ_of_le (le_sup (f := id) hd)
  have dec (z : ℕ × ℕ) (hz : z ∈ D ×ˢ E) : f z % C = z.1 ∧ f z / C = z.2 := by
    have h1 := hc z.1 (mem_product.mp hz).1
    dsimp [f]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _
      (by omega : 0 < C), Nat.div_eq_of_lt h1,zero_add]
    exact ⟨rfl,rfl⟩
  have hi : Set.InjOn f (↑(D ×ˢ E)) := by
    intro v hv w hw h
    have h1 := dec v hv
    have h2 := dec w hw
    rw [h] at h1
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  let T := (A ×ˢ B).image f
  have ht : T.card ≤ K m * K n := card_image_le.trans (by rw [card_product,ha,hb])
  refine le_trans (K_le_of_kit ?_) ht
  refine ⟨(D ×ˢ E).image f,fun d => p (d%C)+C*q (d/C), ?_, ?_⟩
  · rw [card_image_of_injOn hi,card_product,hD,hE]
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  obtain ⟨h1,h2⟩ := dec z hz
  simp only [h1,h2]
  obtain ⟨hp0,hp1,hp2,hp3⟩ := hp _ hx
  obtain ⟨_,hq1,hq2,hq3⟩ := hq _ hy
  exact ⟨by dsimp [f]; omega,
    mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hp1,hq1⟩,rfl⟩,
    mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hp2,hq2⟩,by dsimp [f]; ring⟩,
    mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hp3,hq3⟩,by dsimp [f]; ring⟩⟩

private theorem K_power (n k : ℕ) : K (n^(k+1)) ≤ (K n)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),pow_succ _ (k+1)]
    exact (K_tensor _ _).trans (Nat.mul_le_mul_right _ ih)

/-- The progression-kit growth exponent, with the infimum taken over all
positive finite problems with at least two requested differences. -/
noncomputable def kitExponent : ℝ :=
  sInf {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ log (K n) / log n = x}

private theorem at_one {m : ℕ} (hm : 2 ≤ m) : 0 < log m :=
  log_pos (by exact_mod_cast (show 1 < m by omega))

theorem kitExponent_le_ratio {m : ℕ} (hm : 2 ≤ m) :
    kitExponent ≤ log (K m) / log m := by
  unfold kitExponent
  refine csInf_le ?_ ⟨m,hm,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ K n from K_pos (by omega))))
    (at_one hn).le

private theorem fpos {m : ℕ} (hm : 2 ≤ m) : 0 < f3 m := by
  by_contra! h
  have u := f3_signed_power m
  have : 0 < (2*m-1)^6 := Nat.pow_pos (by omega)
  rw [show f3 m = 0 by omega] at u
  norm_num at u
  omega

private theorem low {m : ℕ} (hm : 2 ≤ m) :
    kitExponent*log m ≤ log 4 + log (f3 m) := by
  have hf := fpos hm
  have hb := (kit_comparison m).1
  have hn : K m ≤ 4*f3 m := by omega
  have hf' : 0 < (f3 m : ℝ) := by exact_mod_cast hf
  rw [← log_mul (by norm_num) hf'.ne']
  exact ((le_div_iff₀ (at_one hm)).mp (kitExponent_le_ratio hm)).trans
    (log_le_log (by exact_mod_cast K_pos (show 0 < m by omega)) (by exact_mod_cast hn))

private theorem high {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    log (f3 m) ≤ log (K n)/log n * log m + (log 3 + log (K n)) := by
  let k := Nat.log n m
  have hk1 : n^k ≤ m := Nat.pow_log_le_self _ (by omega)
  have hk2 : m ≤ n^(k+1) := (Nat.lt_pow_succ_log_self (by omega : 1 < n) m).le
  have hc : f3 m ≤ 3 * K n ^ (k+1) :=
    (kit_comparison m).2.trans (Nat.mul_le_mul_left _ ((K_mono hk2).trans (K_power n k)))
  have hkp : 0 < (K n : ℝ) := by exact_mod_cast K_pos (show 0 < n by omega)
  have hk : log (f3 m) ≤ log (3 * (K n : ℝ) ^ (k+1)) :=
    log_le_log (by exact_mod_cast fpos hm) (by exact_mod_cast hc)
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_add,Nat.cast_one] at hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : log ((n : ℝ)^k) ≤ log m := log_le_log (by positivity) (by exact_mod_cast hk1)
  rw [log_pow] at hd
  have hkn : 0 ≤ log (K n) := log_nonneg (by exact_mod_cast (show 1 ≤ K n from K_pos (by omega)))
  have h1 : k * log (K n) ≤ log (K n) / log n * log m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (at_one hn)]
    nlinarith [mul_le_mul_of_nonneg_left hd hkn]
  linarith

/-- Logarithmic growth of the matching function along all cardinalities. -/
theorem f3_log_limit : Tendsto (fun m : ℕ => log (f3 m)/log m)
    atTop (nhds kitExponent) := by
  have hl : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he := (hl.const_div_atTop (log 4)).eventually_lt_const (sub_pos.mpr ha)
    filter_upwards [eventually_ge_atTop 2, he] with m hm h
    exact (lt_div_iff₀ (at_one hm)).mpr (by
      have := (div_lt_iff₀ (at_one hm)).mp h
      linarith [low hm])
  · intro b hb
    have hex : {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ log (K n) / log n = x}.Nonempty :=
      ⟨_,2,le_rfl,rfl⟩
    obtain ⟨_,⟨n,hn,rfl⟩,hu⟩ := exists_lt_of_csInf_lt hex hb
    have he := (hl.const_div_atTop (log 3 + log (K n))).eventually_lt_const (sub_pos.mpr hu)
    filter_upwards [eventually_ge_atTop 2, he] with m hm h
    exact (div_lt_iff₀ (at_one hm)).mpr (by
      have := (div_lt_iff₀ (at_one hm)).mp h
      linarith [high hm hn])

theorem kitExponent_ge : 6/11 ≤ kitExponent := by
  unfold kitExponent
  refine le_csInf ⟨_,2,le_rfl,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  obtain ⟨A,⟨D,p,hD,hp⟩,ha⟩ := K_hit n
  have h := signed_progression_bound D A p (card_pos.mp (ha.symm ▸ K_pos (by omega))) hp
  rw [hD,ha] at h
  have h1 : (n : ℝ)^6 ≤ (K n : ℝ)^11 := by
    exact_mod_cast (Nat.pow_le_pow_left (show n ≤ 2*n+1 by omega) 6).trans h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2 := log_le_log (by positivity) h1
  rw [log_pow,log_pow] at h2
  apply (le_div_iff₀ (at_one hn)).mpr
  norm_num at h2
  linarith

end Erdos650Three
#print axioms Erdos650Three.K_tensor
#print axioms Erdos650Three.f3_log_limit
#print axioms Erdos650Three.kitExponent_ge

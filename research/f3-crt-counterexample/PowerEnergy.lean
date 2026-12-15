import Diagonal

/-! Optimize the sum reference exactly after identifying the endpoints. -/
set_option autoImplicit false
namespace Erdos650Three.Power
open Finset Real
noncomputable section
variable {I : Type} [Fintype I]

def bins (x y : I → ℤ) := univ.image (fun i => x i+y i)
def edge (b t : ℝ) (p : ℤ → ℝ) (u v : ℤ) :=
  exp (t*((log (p u)+log (p v))/2)/b)
def coeff (x y : I → ℤ) (b t : ℝ) (p : ℤ → ℝ) (z : ℤ) :=
  ∑ i, if x i+y i = z then edge b t p (x i) (y i) else 0
def power (q v : ℝ) := exp (log v / (1-q))
def EnergyBound (b t K : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (x y : J → ℤ),
    Function.Injective (fun i => x i-y i) →
    ∀ p : ℤ → ℝ, Budget p → (∀ i, 0 < p (x i)) → (∀ i, 0 < p (y i)) →
    ∑ z ∈ bins x y, power ((1-t)/b) (coeff x y b t p z) ≤ K

private theorem hit (x y : I → ℤ) (i : I) : x i+y i ∈ bins x y :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem positiveCoeff (x y : I → ℤ) (b t : ℝ) (p : ℤ → ℝ) {z : ℤ}
    (hz : z ∈ bins x y) : 0 < coeff x y b t p z := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  apply sum_pos' (fun j _ => by split <;> [exact (exp_pos _).le; exact le_rfl])
  exact ⟨i,hi,by rw [if_pos rfl]; exact exp_pos _⟩

private theorem groupMass (x y : I → ℤ) (b t : ℝ) (p s : ℤ → ℝ) :
    ∑ i, mass b t p p s (x i) (y i) =
    ∑ z ∈ bins x y, coeff x y b t p z * exp (((1-t)/b)*log (s z)) := by
  unfold coeff
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq _ _ (fun z => edge b t p (x i) (y i) * exp (((1-t)/b)*log (s z))),
    if_pos (hit x y i)]
  unfold mass price edge
  rw [← exp_add]
  congr 1
  ring

private theorem normalize {T : Finset ℤ} {F : ℤ → ℝ} (hf : ∀ z, 0 < F z)
    {Z : ℝ} (he : ∑ z ∈ T, F z = Z) (hp : 0 < Z) :
    Budget (fun z => if z ∈ T then F z / Z else 0) := by
  intro U
  rw [← sum_filter]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul,← he]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
    (fun i _ _ => (hf i).le)

theorem sharp {b t : ℝ} (hq : (1-t)/b < 1) (h : PartitionBound b t) :
    EnergyBound b t 1 := by
  intro J tJ nJ x y hi p hp hx hy
  let q := (1-t)/b
  let F := fun z => power q (coeff x y b t p z)
  let Z := ∑ z ∈ bins x y, F z
  have hf (z) : 0 < F z := exp_pos _
  have hz : 0 < Z := sum_pos (fun z _ => hf z)
    ⟨_,hit x y (Classical.choice nJ)⟩
  let s := fun z => if z ∈ bins x y then F z / Z else 0
  have hs (i) : 0 < s (x i+y i) := by
    unfold s
    rw [if_pos (hit x y i)]
    exact div_pos (hf _) hz
  have m := h x y hi p p s hp hp (normalize hf rfl hz) hx hy hs
  rw [groupMass] at m
  have d : 0 < 1-q := sub_pos.mpr hq
  have a : Z * exp (-q * log Z) ≤ 1 := by
    refine le_trans (le_of_eq ?_) m
    rw [show Z = ∑ z ∈ bins x y, F z from rfl]
    rw [sum_mul]
    apply sum_congr rfl
    intro z hmem
    change F z * exp (-q*log Z) = coeff x y b t p z * exp (q*log (s z))
    unfold s
    rw [if_pos hmem, log_div (hf z).ne' hz.ne',← exp_log (positiveCoeff x y b t p hmem)]
    unfold F power
    simp only [log_exp,← exp_add]
    congr 1
    field_simp
    ring
  have l := log_le_log (mul_pos hz (exp_pos _)) a
  rw [log_mul hz.ne' (exp_pos _).ne',log_exp,log_one] at l
  change Z ≤ 1
  by_contra! bad
  linarith only [l,mul_pos d (log_pos bad)]

private theorem tangent {u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    (log u - log w + 1)*w ≤ u := by
  rw [← le_div_iff₀ hw,← log_div hu.ne' hw.ne']
  linarith [log_le_sub_one_of_pos (div_pos hu hw)]

private theorem young {v s q : ℝ} (hv : 0 < v) (hs : 0 < s) (hq : 0 ≤ q) (hl : q < 1) :
    v * exp (q*log s) ≤ (1-q)*power q v + q*s := by
  let w := v * exp (q*log s)
  have hw : 0 < w := mul_pos hv (exp_pos _)
  have he : log w = (1-q)*log (power q v) + q*log s := by
    unfold w power
    rw [log_mul hv.ne' (exp_pos _).ne',log_exp,log_exp,mul_div_cancel₀ _ (sub_pos.mpr hl).ne']
  have hf : 0 < power q v := exp_pos _
  have a := mul_le_mul_of_nonneg_left (tangent hf hw) (sub_nonneg.mpr hl.le)
  have d := mul_le_mul_of_nonneg_left (tangent hs hw) hq
  rw [he] at a d
  change w ≤ _
  linarith only [a,d]

theorem energy_iff {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hl : (1-t)/b < 1) : (∃ K, EnergyBound b t K) ↔ PartitionBound b t := by
  refine ⟨?_,fun h => ⟨1,sharp hl h⟩⟩
  rintro ⟨K,h⟩
  let q := (1-t)/b
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht.2) hb.le
  apply (diagonal_iff hb ht).mp
  refine ⟨(1-q)*K+q,?_⟩
  intro J tJ nJ x y hi p s hp hs hx hy hz
  rw [groupMass]
  have a (z) (hm : z ∈ bins x y) : 0 < s z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact hz i
  apply le_trans (sum_le_sum fun z hm => young (positiveCoeff x y b t p hm) (a z hm) hq hl)
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (h x y hi p hp hx hy) (sub_nonneg.mpr hl.le))
    (mul_le_of_le_one_right hq (hs _))

theorem record_iff {c : ℝ} (hc : 0 < c) (target : c ≤ 1002539 / 550576) :
    Constant3b.C3b ≤ c ↔ ∃ t ∈ Set.Ioo (0.6325984:ℝ) 0.8520412, ∃ K, EnergyBound (1/c) t K := by
  rw [WeightWindow.record_iff hc target]
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  have ht1 : t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine (energy_iff (one_div_pos.mpr hc) ht1 ?_).symm
  rw [div_lt_iff₀ (one_div_pos.mpr hc),one_mul,lt_div_iff₀ hc]
  linarith only [target,mul_lt_mul_of_pos_right ht.1 hc]

theorem optimal : ∃ t ∈ Set.Ioo (0.61488:ℝ) 0.86634, EnergyBound kitExponent t 1 := by
  obtain ⟨t,ht,h⟩ := WeightWindow.optimal
  refine ⟨t,ht,sharp ?_ h⟩
  rw [div_lt_iff₀ (by linarith [kitExponent_ge] : 0 < kitExponent)]
  linarith [kitExponent_ge,ht.1]
end
end Erdos650Three.Power
#print axioms Erdos650Three.Power.energy_iff
#print axioms Erdos650Three.Power.record_iff
#print axioms Erdos650Three.Power.optimal

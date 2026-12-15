import Typical
import TensorProjection

/-!
# Entropy transfer for finite alphabets with distinct differences

The scaled surprise of each word bounds its probability under the corresponding
product law. A common typical set has many words but few projected words.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real
variable {α : Type} [Fintype α]

noncomputable def marginal (p : α → ℝ) (x : α → ℤ) (z : ℤ) : ℝ :=
  ∑ a, if x a = z then p a else 0

noncomputable def surprise (p : α → ℝ) (x : α → ℤ) (a : α) : ℝ :=
  -log (marginal p x (x a))

noncomputable def information (p : α → ℝ) (x : α → ℤ) : ℝ :=
  ∑ a, p a * surprise p x a

noncomputable def sourceEntropy (p : α → ℝ) : ℝ := ∑ a, p a * (-log (p a))

private theorem marginal_pos (p : α → ℝ) (hn : ∀ a, 0 < p a)
    (x : α → ℤ) (a : α) : 0 < marginal p x (x a) := by
  unfold marginal
  have h := single_le_sum (f := fun i => if x i = x a then p i else 0)
    (s := univ) (fun i _ => by split <;> [exact (hn i).le; exact le_rfl]) (mem_univ a)
  simp only [↓reduceIte] at h
  exact (hn a).trans_le h

private theorem marginal_total (p : α → ℝ) (hp : ∑ a, p a = 1) (x : α → ℤ) :
    ∑ z ∈ univ.image x, marginal p x z = 1 := by
  unfold marginal
  rw [sum_comm, ← hp]
  apply sum_congr rfl
  intro a _
  rw [sum_ite_eq _ _ (fun _ => p a), if_pos (mem_image_of_mem x (mem_univ a))]

private theorem marginal_product (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hn : ∀ a, 0 < p a) (x : α → ℤ) {n : ℕ} (T : Finset (Fin n → α)) :
    ∑ w ∈ T.image (fun w i => x (w i)), (∏ i, marginal p x (w i)) ≤ 1 := by
  let S := univ.image x
  let forget (w : Fin n → S) (i : Fin n) := (w i).val
  have hf : Function.Injective forget :=
    fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  have sub : T.image (fun w i => x (w i)) ⊆ univ.image forget := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨fun i => ⟨x (v i),mem_image_of_mem x (mem_univ _)⟩,mem_univ _,rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans ?_
  · intro w hw _
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    apply prod_nonneg
    intro i _
    have hvi : (v i).val ∈ univ.image x := (v i).property
    obtain ⟨a,_,ha⟩ := mem_image.mp hvi
    exact le_of_lt (by rw [show forget v i = x a from ha.symm]; exact marginal_pos p hn x a)
  rw [sum_image hf.injOn]
  have hS : ∑ z : S, marginal p x z = 1 := by
    rw [← sum_subtype S (fun _ => Iff.rfl) (marginal p x)]
    exact marginal_total p hp x
  exact (iid_sum (fun z : S => marginal p x z) hS n).le

private theorem upper_words (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hn : ∀ a, 0 < p a) (x : α → ℤ) {n : ℕ} (T : Finset (Fin n → α))
    (hne : T.Nonempty) (B : ℝ) (hb : ∀ w ∈ T, (∑ i, surprise p x (w i)) ≤ B) :
    log (T.image (fun w i => x (w i))).card ≤ B := by
  let X (w : Fin n → α) (i : Fin n) := x (w i)
  have h : ∑ _w ∈ T.image X, exp (-B) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (marginal_product p hp hn x T)
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have hp' : 0 < ∏ i, marginal p x (x (v i)) := prod_pos fun _ _ => marginal_pos p hn x _
    apply (le_log_iff_exp_le hp').mp
    rw [log_prod (fun _ _ => (marginal_pos p hn x _).ne')]
    have hu := hb v hv
    simp only [surprise, sum_neg_distrib] at hu
    exact neg_le.mp hu
  rw [sum_const, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos B), one_mul] at h
  exact (log_le_iff_le_exp (by exact_mod_cast card_pos.mpr (hne.image X))).mpr h

omit [Fintype α] in
private theorem lower_words (p : α → ℝ) (hn : ∀ a, 0 < p a)
    {n : ℕ} (T : Finset (Fin n → α)) (hne : T.Nonempty)
    (h : 1 / 2 ≤ ∑ w ∈ T, (∏ i, p (w i))) (B : ℝ)
    (hb : ∀ w ∈ T, B ≤ ∑ i, -log (p (w i))) :
    B - log 2 ≤ log T.card := by
  have h' : 1 / 2 ≤ ∑ _w ∈ T, exp (-B) := by
    refine h.trans (sum_le_sum ?_)
    intro w hw
    apply (log_le_iff_le_exp (prod_pos fun _ _ => hn _)).mp
    rw [log_prod (fun _ _ => (hn _).ne')]
    have hl := hb w hw
    rw [sum_neg_distrib] at hl
    exact le_neg.mp hl
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos B)] at h'
  apply (le_log_iff_exp_le (by exact_mod_cast card_pos.mpr hne)).mpr
  rw [exp_sub,exp_log (by norm_num : (0:ℝ) < 2)]
  linarith

/-- Finite-alphabet form of the entropy upper bound on the matching exponent.
The proof derives the inequality from finite sums. -/
theorem entropy_projection [DecidableEq α] (p : α → ℝ) (x y : α → ℤ)
    (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (hi : Function.Injective (fun a => x a - y a)) :
    kitExponent * sourceEntropy p ≤
      max (max (information p x) (information p y)) (information p (fun a => x a+y a)) := by
  let z := fun a => x a + y a
  let M := max (max (information p x) (information p y)) (information p z)
  have hl : 0 < kitExponent := lt_of_lt_of_le (by norm_num) kitExponent_ge
  have hu : kitExponent < 1 := f3_growth.2.2.2.trans (by norm_num)
  by_contra! h
  change M < kitExponent * sourceEntropy p at h
  let ε := (kitExponent * sourceEntropy p - M)/3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨n,T,hB,hT,hw⟩ := typical p (fun a => -log (p a)) (surprise p x)
    (surprise p y) (surprise p z) hp hn ε he (log 2/ε)
  have hε := (div_lt_iff₀ he).mp hB
  have hne : T.Nonempty := by
    by_contra! h'
    rw [h',sum_empty] at hT
    norm_num at hT
  have lo := lower_words p hn T hne hT (n * sourceEntropy p - n * ε)
    (fun w hw' => (hw w hw').1)
  have bound (u : α → ℤ) (hu' : information p u ≤ M)
      (hc : ∀ w ∈ T, (∑ i, surprise p u (w i)) ≤ n * information p u + n * ε) :
      log (T.image (fun w i => u (w i))).card ≤ (n:ℝ)*M + n*ε :=
    (upper_words p hp hn u T hne _ hc).trans
      (by gcongr)
  have hx := bound x ((le_max_left _ _).trans (le_max_left _ _))
    (fun w h' => (hw w h').2.1)
  have hy := bound y ((le_max_right _ _).trans (le_max_left _ _))
    (fun w h' => (hw w h').2.2.1)
  have hz := bound z (le_max_right _ _) (fun w h' => (hw w h').2.2.2)
  have hc := (mul_le_mul_of_nonneg_left lo hl.le).trans
    ((tensor_projection x y hi T hne).trans (max_le (max_le hx hy) hz))
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have hε' := mul_lt_mul_of_pos_right hu (l2.trans hε)
  have ha := mul_lt_mul_of_pos_right hu l2
  have ht : 3 * ((n:ℝ) * ε) = (n:ℝ) * (kitExponent * sourceEntropy p - M) := by unfold ε; ring
  linarith only [hc,ht,hε,hε',ha]

end Erdos650Three
#print axioms Erdos650Three.entropy_projection

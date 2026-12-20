import Splice
import NineteenTransfer

/-! A nonrectangular four-sum improvement over the exact 19-point law. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Erdos650Three.FourSum
open Real Finset Cert Nineteen Splice Constant3b
abbrev A := Fin 19
noncomputable def p := law w N
noncomputable def t := ((10:ℝ)^4000)⁻¹
noncomputable def P := perturbed p t
def X := extend 32 38 28 x
def Y := extend 32 28 38 y

private theorem hp : ∑ i, p i = 1 := by
  have ht : ∑ i, w i = N := by decide +kernel
  have hn : 0 < N := by decide +kernel
  simp only [p,law,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,ht,
    mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]
private theorem hn (i : A) : 0 < p i := by
  have hw : ∀ j, 0 < w j := by decide +kernel
  have h : 0 < N := by decide +kernel
  exact div_pos (by exact_mod_cast hw i) (by positivity)
private theorem ht : 0 < t := by unfold t; positivity
theorem probability : ∑ i, P i = 1 ∧ ∀ i, 0 < P i := law_ok p hp hn ht

private theorem diff (i : A) : x i - y i = (i.val:ℤ) - 9 := by
  exact (by decide +kernel : ∀ j : Fin 19, x j - y j = (j.val:ℤ)-9) i

private theorem old (i j : A) :
    X (.inl (.inl (i,j))) - Y (.inl (.inl (i,j))) =
      ((i.val:ℤ)-9) + 32*((j.val:ℤ)-9) := by
  change x i + 32*x j - (y i + 32*y j) = _
  rw [← diff,← diff]
  ring

theorem distinct : Function.Injective (fun i => X i - Y i) := by
  have h1 : X (.inl (.inr ())) - Y (.inl (.inr ())) = 10 := rfl
  have h2 : X (.inr ()) - Y (.inr ()) = -10 := rfl
  rintro (((⟨i,j⟩|⟨⟩))|⟨⟩) (((⟨a,b⟩|⟨⟩))|⟨⟩) h <;>
    simp only [old,h1,h2,Sum.inl.injEq,Prod.mk.injEq] at * <;> omega

theorem four_sums : univ.image (fun i => X i + Y i) = ({33,34,65,66} : Finset ℤ) := by
  have h : ∀ i, x i + y i = 1 ∨ x i + y i = 2 := by decide +kernel
  apply Subset.antisymm
  · rw [image_subset_iff]
    rintro ((⟨i,j⟩|⟨⟩)|⟨⟩) _
    · change x i + 32*x j + (y i + 32*y j) ∈ _
      simp only [mem_insert,mem_singleton]
      have := h i
      have := h j
      omega
    · exact (by decide +kernel : (66:ℤ) ∈ ({33,34,65,66} : Finset ℤ))
    · exact (by decide +kernel : (66:ℤ) ∈ ({33,34,65,66} : Finset ℤ))
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨.inl (.inl (0,0)), mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨.inl (.inl (9,0)), mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨.inl (.inl (0,9)), mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨.inr (), mem_univ _, rfl⟩

private theorem light (i : A) : -log (square p (i,9)) ≤ 331*log 10 := by
  have hw : ∀ j, N^2 ≤ (10:ℕ)^331 * (w j * w 9) := by decide +kernel
  have h : 0 < N := by decide +kernel
  have hv : (N:ℝ)^2 ≤ (10:ℝ)^331 * ((w i:ℝ)*w 9) := by exact_mod_cast hw i
  have hh : ((10:ℝ)^331)⁻¹ ≤ square p (i,9) := by
    change _ ≤ (w i:ℝ)/N * ((w 9:ℝ)/N)
    rw [div_mul_div_comm,← pow_two,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,mul_comm _ ((10:ℝ)^331)]
    exact hv
  have hb := log_le_log (by positivity) hh
  rw [log_inv,log_pow] at hb
  push_cast at hb
  linarith

theorem improve {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 11/6) :
    2*(sourceEntropy p - c*peak p x y) + t ≤
      (1+2*t)*(sourceEntropy P - c*peak P X Y) := by
  have h10 : (9:ℝ)/10 ≤ log 10 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  apply gain p hp hn x y 32 38 28 ht _ _ (show 0 ≤ 331*log 10 by linarith) hc hc'
  · exact ⟨(0,9),Or.inr rfl,light 0⟩
  · exact ⟨(18,9),Or.inl rfl,light 18⟩
  · exact ⟨(9,9),rfl,light 9⟩
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · rw [t,log_inv,log_pow]
    push_cast
    linarith

end Erdos650Three.FourSum
#print axioms Erdos650Three.FourSum.improve

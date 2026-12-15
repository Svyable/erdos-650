import Entropy
import LogBound

/-!
# From natural-number weights and log certificates to the projection constant

The binary logarithm appears only via its dyadic bounds. Both entropies
are multiplied by the same positive scale N · 2^k, so the factors of log 2
cancel in the comparison.
-/
set_option autoImplicit false
namespace Erdos650Three.Cert
open Real Finset
variable {α : Type} [Fintype α]

noncomputable def law (w : α → ℕ) (N : ℕ) (i : α) : ℝ := (w i : ℝ) / N

def fiber (w : α → ℕ) (x : α → ℤ) (i : α) : ℕ :=
  ∑ a, if x a = x i then w a else 0

def total (w : α → ℕ) (l : ℕ) (u : α → ℕ) : ℕ := ∑ i, w i * (l - u i)

private theorem sum_law (w : α → ℕ) {N : ℕ} (hN : 0 < N) (hs : ∑ i, w i = N) :
    ∑ i, law w N i = 1 := by
  simp only [law,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,hs,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]

private theorem project_law (w : α → ℕ) (x : α → ℤ) (N : ℕ) (i : α) :
    marginal (law w N) x (x i) = law (fiber w x) N i := by
  simp only [marginal, law, fiber, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, div_eq_mul_inv, sum_mul,
    ite_mul, zero_mul]

noncomputable def value (w v : α → ℕ) (N k : ℕ) : ℝ :=
  ((N:ℝ) * (2:ℝ)^k) * ∑ i, law w N i * (-log (law v N i))

private theorem value_eq (w v : α → ℕ) {N : ℕ} (k : ℕ) (hN : 0 < N)
    (hv : ∀ i, 0 < v i) :
    value w v N k =
      ∑ i, (w i:ℝ) * ((2:ℝ)^k * log N - (2:ℝ)^k * log (v i)) := by
  unfold value
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have h : (N:ℝ) ≠ 0 := by positivity
  have h' : (v i:ℝ) ≠ 0 := by exact_mod_cast (hv i).ne'
  unfold law
  rw [log_div h' h, div_eq_mul_inv]
  calc
    _ = (N * (N:ℝ)⁻¹) * ((w i:ℝ) * ((2:ℝ)^k * log N - (2:ℝ)^k * log (v i))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ h,one_mul]

theorem value_bounds (w v lo hi : α → ℕ) {N : ℕ} (k l u : ℕ) (hN : 0 < N)
    (certN : checkLog N l u k = true)
    (cert : ∀ i, 0 < v i ∧ hi i ≤ l ∧ lo i ≤ u ∧ checkLog (v i) (lo i) (hi i) k = true) :
    (total w l hi : ℝ) * log 2 ≤ value w v N k ∧
      value w v N k ≤ (total w u lo : ℝ) * log 2 := by
  obtain ⟨hl,hu⟩ := binary_log_bounds N l u k certN
  rw [value_eq w v k hN (fun i => (cert i).1)]
  simp only [total,Nat.cast_sum,sum_mul]
  constructor
  · apply sum_le_sum
    intro i _
    rw [Nat.cast_mul,Nat.cast_sub (cert i).2.1,mul_assoc,sub_mul]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub hl (binary_log_bounds _ _ _ _ (cert i).2.2.2).2) (by positivity)
  · apply sum_le_sum
    intro i _
    rw [Nat.cast_mul,Nat.cast_sub (cert i).2.2.1,mul_assoc,sub_mul]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub hu (binary_log_bounds _ _ _ _ (cert i).2.2.2).1) (by positivity)

theorem ratio [DecidableEq α] (w : α → ℕ) (x y : α → ℤ) (N k D M c q : ℕ)
    (hN : 0 < N) (hw : ∀ a, 0 < w a) (ht : ∑ a, w a = N)
    (hi : Function.Injective (fun a => x a - y a))
    (hd : (D:ℝ) * log 2 ≤ value w w N k)
    (hx : value w (fiber w x) N k ≤ (M:ℝ) * log 2)
    (hy : value w (fiber w y) N k ≤ (M:ℝ) * log 2)
    (hs : value w (fiber w (fun a => x a + y a)) N k ≤ (M:ℝ) * log 2)
    (hc : 0 < c) (hcmp : c*M < q*D) :
    kitExponent < (q:ℝ) / c := by
  have ha := entropy_projection (law w N) x y (sum_law w hN ht)
    (fun i => div_pos (by exact_mod_cast hw i) (by positivity)) hi
  let t := (N:ℝ) * (2:ℝ)^k
  have eq (f : α → ℤ) : t * information (law w N) f = value w (fiber w f) N k := by
    simp only [information, surprise, project_law, value, t]
  have scale := mul_le_mul_of_nonneg_left ha (show 0 ≤ t by unfold t; positivity)
  rw [mul_max_of_nonneg _ _ (by unfold t; positivity),mul_max_of_nonneg _ _ (by unfold t; positivity),
    eq,eq,eq,mul_left_comm] at scale
  have pos : 0 < kitExponent := lt_of_lt_of_le (by norm_num) kitExponent_ge
  have h := (mul_le_mul_of_nonneg_left hd pos.le).trans
    (scale.trans (max_le (max_le hx hy) hs))
  rw [← mul_assoc] at h
  have h' := le_of_mul_le_mul_right h (log_pos (by norm_num : (1:ℝ) < 2))
  have dd : 0 < D := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hcmp; omega)
  have hh := (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ c)).trans_lt
    (show (c:ℝ) * M < (q:ℝ)*D by exact_mod_cast hcmp)
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < c)).mpr
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ D)
  linarith only [hh]

end Erdos650Three.Cert
#print axioms Erdos650Three.Cert.value_bounds
#print axioms Erdos650Three.Cert.ratio

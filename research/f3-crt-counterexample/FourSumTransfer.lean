import FourSum
import SupportCheck

/-! Strict comparison against the exact entropy ratio, including the digits
lost when rounding the nineteen-point bound. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Erdos650Three.FourSum
open Real Finset Cert Nineteen Splice Constant3b Filter

noncomputable def oldRatio := sourceEntropy p / peak p x y
noncomputable def newRatio := sourceEntropy P / peak P X Y

private theorem previous :
    0 < sourceEntropy p ∧ path19 * peak p x y < sourceEntropy p := by
  let L := (N:ℝ)*2^k
  have hN : 0 < N := by decide +kernel
  have hL : 0 < L := by unfold L; positivity
  have hf (z : A → ℤ) (i : A) : marginal p z (z i) = law (fiber w z) N i := by
    simp only [p,marginal,law,fiber,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,div_eq_mul_inv,
      sum_mul,ite_mul,zero_mul]
  have eq (z : A → ℤ) : L * information p z = value w (fiber w z) N k := by
    simp only [information,surprise,hf]
    rfl
  have h : L * peak p x y ≤ (M:ℝ)*log 2 := by
    unfold peak
    rw [mul_max_of_nonneg _ _ hL.le,mul_max_of_nonneg _ _ hL.le,eq,eq,eq]
    exact max_le (max_le fstBound sndBound) addBound
  have hd : (D:ℝ)*log 2 ≤ L * sourceEntropy p := srcBound
  have ht : path19 * (M:ℝ) < D := by
    unfold path19
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num)]
    exact_mod_cast (show 17789888414206935498051938874772894751100085774683103512618163097637413010956251806586439824934702447768752707713334117817725712753076366265098152806610836585089843783464952539457960698541979926963259305720567368471162036187718409610618512645357688971697365602346798888639749861240875481063584045 * M < D * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  constructor
  · have hh : 0 < D := by decide +kernel
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hd) hL.le
  · apply lt_of_mul_lt_mul_left _ hL.le
    rw [mul_left_comm]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h path19_pos.le) ?_
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right ht h2).trans_le hd

private theorem start : ∑ i, p i = 1 := by
  have he : ∑ i, w i = N := by decide +kernel
  have h : 0 < N := by decide +kernel
  simp only [p,law,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,he,
    mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]

private theorem pos (i : A) : 0 < p i := by
  have hw : ∀ j, 0 < w j := by decide +kernel
  have h : 0 < N := by decide +kernel
  exact div_pos (by exact_mod_cast hw i) (by positivity)

private theorem baseBound : kitExponent * sourceEntropy p ≤ peak p x y := by
  have h : ∀ i j, x i - y i = x j - y j → i = j := by decide +kernel
  exact entropy_projection p x y start pos (fun {i j} => h i j)

private theorem apos : 0 < kitExponent := lt_of_lt_of_le (by norm_num) kitExponent_ge
private theorem oldpos : 0 < peak p x y := (mul_pos apos previous.1).trans_le baseBound

private theorem old_le : oldRatio ≤ 11/6 := by
  rw [oldRatio,div_le_iff₀ oldpos]
  linarith only [baseBound,mul_le_mul_of_nonneg_right kitExponent_ge previous.1.le]

private theorem better :
    0 < sourceEntropy P ∧ oldRatio * peak P X Y < sourceEntropy P := by
  have ht : 0 < t := by unfold t; positivity
  have h0 : 0 < oldRatio := div_pos previous.1 oldpos
  have hs := improve (c := 0) le_rfl (by norm_num)
  have h := improve h0.le old_le
  rw [show oldRatio * peak p x y = sourceEntropy p from div_mul_cancel₀ _ oldpos.ne',
    sub_self,mul_zero,zero_add] at h
  constructor
  · simp only [zero_mul,sub_zero] at hs
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by have := previous.1; positivity) hs) (by positivity)
  · exact sub_pos.mp (pos_of_mul_pos_right (ht.trans_le h) (by positivity))

private theorem finalBound : kitExponent * sourceEntropy P ≤ peak P X Y :=
  entropy_projection P X Y probability.1 probability.2 distinct

private theorem newpos : 0 < peak P X Y := (mul_pos apos better.1).trans_le finalBound

theorem exact_gain : path19 < oldRatio ∧ oldRatio < newRatio ∧ newRatio ≤ C3b := by
  refine ⟨(lt_div_iff₀ oldpos).mpr previous.2,(lt_div_iff₀ newpos).mpr better.2,?_⟩
  rw [newRatio,sharp_exponent,div_le_div_iff₀ newpos apos,one_mul,mul_comm]
  exact finalBound

private theorem bounded (z : Board A → ℤ) : information P z ≤ 363 := by
  have h : ∀ i, P i * surprise P z i ≤ 1 := by
    intro i
    have hi := probability.2 i
    have hm : P i ≤ marginal P z (z i) := by
      unfold marginal
      have e := single_le_sum (f := fun j => if z j = z i then P j else 0)
        (s := univ) (fun j _ => by split <;> first | exact (probability.2 j).le | exact le_rfl)
        (mem_univ i)
      simpa only [if_true] using e
    have hh := log_le_sub_one_of_pos (inv_pos.mpr hi)
    rw [log_inv] at hh
    have e := mul_le_mul_of_nonneg_left ((neg_le_neg (log_le_log hi hm)).trans hh) hi.le
    rw [mul_sub,mul_inv_cancel₀ hi.ne'] at e
    unfold surprise
    linarith
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans (by simp)

theorem explicit_gain : oldRatio + t/2000 < newRatio := by
  have ht : 0 < t := by unfold t; positivity
  have hsmall : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hbound : peak P X Y ≤ 363 :=
    max_le (max_le (bounded _) (bounded _)) (bounded _)
  have h := improve (c := oldRatio) (div_pos previous.1 oldpos).le old_le
  rw [show oldRatio * peak p x y = sourceEntropy p from div_mul_cancel₀ _ oldpos.ne',
    sub_self,mul_zero,zero_add] at h
  have h3 : t ≤ 3*(sourceEntropy P - oldRatio * peak P X Y) :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr better.2).le)
  rw [newRatio,lt_div_iff₀ newpos]
  linarith only [ht,h3,mul_le_mul_of_nonneg_left hbound ht.le]

noncomputable def threshold := oldRatio + t/2000

theorem transfer : oldRatio < threshold ∧ threshold < C3b ∧
    kitExponent < 1/threshold ∧
    (¬ ∀ m : ℕ, 2 ≤ m → 1/threshold ≤ log (f3 m) / log ((2*m-1 : ℕ) : ℝ)) ∧
    (∀ᶠ m : ℕ in atTop, ∀ c ∈ Set.Ico (3:ℝ) 4,
      log (widthRank c m) / log ((2*m-1 : ℕ) : ℝ) < 1/threshold) := by
  have lo : oldRatio < threshold := lt_add_of_pos_right _ (by unfold t; positivity)
  have hi : threshold < C3b := explicit_gain.trans_le exact_gain.2.2
  have hp := (path19_pos.trans exact_gain.1).trans lo
  have h : kitExponent < 1/threshold := by
    rw [sharp_exponent,lt_div_iff₀ apos] at hi
    rw [lt_div_iff₀ hp,mul_comm]
    exact hi
  refine ⟨lo,hi,h,?_,eventual_failure h⟩
  rw [← projection_iff_signed_matching,projection_iff]
  exact not_le.mpr h

end Erdos650Three.FourSum
#print axioms Erdos650Three.FourSum.exact_gain
#print axioms Erdos650Three.FourSum.explicit_gain
#print axioms Erdos650Three.FourSum.transfer

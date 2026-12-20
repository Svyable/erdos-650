import KakeyaDual

/-! Two rational laws constrain the universal weight from opposite directions.
The numerical input to checkLog can be regenerated with binary_log.interval(n, 40).
Every comparison is checked by the kernel. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Erdos650Three.WeightWindow
open Cert Real Finset
variable {α : Type} [Fintype α]
private theorem sum_law (w : α → ℕ) {N : ℕ} (hN : 0 < N) (hs : ∑ i, w i = N) :
    ∑ i, law w N i = 1 := by
  simp only [law,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,hs,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]

private theorem project_law (w : α → ℕ) (x : α → ℤ) (N : ℕ) (i : α) :
    marginal (law w N) x (x i) = law (fiber w x) N i := by
  simp only [marginal, law, fiber, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, div_eq_mul_inv, sum_mul,
    ite_mul, zero_mul]

private theorem screen [Nonempty α] {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : PartitionBound b t) (w : α → ℕ) (x y : α → ℤ) (N k D U V : ℕ)
    (hN : 0 < N) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = N)
    (hi : Function.Injective (fun i => x i-y i))
    (hd : (D:ℝ) * log 2 ≤ value w w N k)
    (hx : value w (fiber w x) N k ≤ (U:ℝ) * log 2)
    (hy : value w (fiber w y) N k ≤ (U:ℝ) * log 2)
    (hz : value w (fiber w (fun i => x i+y i)) N k ≤ (V:ℝ) * log 2) :
    b * D ≤ t * U + (1-t) * V := by
  have q := (partition_iff_support hb ht).mp h (law w N) x y (sum_law w hN hs)
    (fun i => div_pos (by exact_mod_cast hw i) (by positivity)) hi
  let z := (N:ℝ) * (2:ℝ)^k
  have eq (f : α → ℤ) : z * information (law w N) f = value w (fiber w f) N k := by
    simp only [information,surprise,project_law,value,z]
  have a := mul_le_mul_of_nonneg_left q (show 0 ≤ z by unfold z; positivity)
  have e : z * sourceEntropy (law w N) = value w w N k := rfl
  rw [mul_left_comm z b,e,mul_add,mul_left_comm z t,← mul_div_assoc,
    mul_add,eq,eq,mul_left_comm z (1-t),eq] at a
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
  linarith only [a,mul_le_mul_of_nonneg_left hd hb.le,mul_le_mul_of_nonneg_left hx ht.1,
    mul_le_mul_of_nonneg_left hy ht.1,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2)]

namespace Lower
private def w : Fin 11 → ℕ := ![74, 1969, 19963, 94212, 229840, 307884, 229840, 94212, 19963, 1969, 74]
private def x : Fin 11 → ℤ := ![-2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 3]
private def y : Fin 11 → ℤ := ![3, 3, 2, 2, 1, 1, 0, 0, -1, -1, -2]
private def lo : ℕ → ℕ
  | 74 => 6827366177640
  | 1969 => 12032227757422
  | 2043 => 12090750465391
  | 19963 => 15706568596843
  | 21932 => 15855782040494
  | 94212 => 18167915852922
  | 114175 => 18472770903889
  | 229840 => 19582599368309
  | 307884 => 20046326091611
  | 324052 => 20127512317478
  | 499754 => 20814699142051
  | 500246 => 20816260021990
  | 537724 => 20930860071591
  | _ => 0
private def hi : ℕ → ℕ
  | 74 => 6827366177643
  | 1969 => 12032227757425
  | 2043 => 12090750465394
  | 19963 => 15706568596846
  | 21932 => 15855782040497
  | 94212 => 18167915852925
  | 114175 => 18472770903892
  | 229840 => 19582599368312
  | 307884 => 20046326091614
  | 324052 => 20127512317481
  | 499754 => 20814699142054
  | 500246 => 20816260021993
  | 537724 => 20930860071594
  | _ => 0
private theorem test {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : PartitionBound b t) :
    b * 2642553864196610654 ≤ t * 1655520721186840104 + (1-t) * 1099511435791035006 := by
  have inj : ∀ i j : Fin 11, x i-y i = x j-y j → i = j := by decide +kernel
  have den : checkLog 1000000 21914991401785 21914991401788 40 = true := by decide +kernel
  have hn : 0 < 1000000 := by decide
  apply screen hb ht h w x y 1000000 40 2642553864196610654 1655520721186840104 1099511435791035006 hn
    (by decide +kernel) (by decide +kernel) (fun {i j} => inj i j)
  · have h' := value_bounds w w (lo ∘ w) (hi ∘ w)
      40 21914991401785 21914991401788 hn den (by decide +kernel)
    rw [show total w 21914991401785 (hi ∘ w) = 2642553864196610654 by decide +kernel] at h'
    exact h'.1
  · have h' := value_bounds w (fiber w x) (lo ∘ (fiber w x)) (hi ∘ (fiber w x))
      40 21914991401785 21914991401788 hn den (by decide +kernel)
    rw [show total w 21914991401788 (lo ∘ (fiber w x)) = 1655520721186840104 by decide +kernel] at h'
    exact h'.2
  · have h' := value_bounds w (fiber w y) (lo ∘ (fiber w y)) (hi ∘ (fiber w y))
      40 21914991401785 21914991401788 hn den (by decide +kernel)
    rw [show total w 21914991401788 (lo ∘ (fiber w y)) = 1655520721186840104 by decide +kernel] at h'
    exact h'.2
  · have h' := value_bounds w (fiber w (fun i => x i+y i)) (lo ∘ (fiber w (fun i => x i+y i))) (hi ∘ (fiber w (fun i => x i+y i)))
      40 21914991401785 21914991401788 hn den (by decide +kernel)
    rw [show total w 21914991401788 (lo ∘ (fiber w (fun i => x i+y i))) = 1099511435791035006 by decide +kernel] at h'
    exact h'.2
end Lower

namespace Upper
private def w : Fin 5 → ℕ := ![330, 106683, 785974, 106683, 330]
private def x : Fin 5 → ℤ := ![0, 0, 1, 1, 2]
private def y : Fin 5 → ℤ := ![2, 1, 1, 0, 0]
private def lo : ℕ → ℕ
  | 330 => 9198868556282
  | 106683 => 18365110585068
  | 107013 => 18370009752176
  | 213366 => 19464622212844
  | 785974 => 21532969928485
  | 786634 => 21534301387620
  | 892657 => 21734867028619
  | _ => 0
private def hi : ℕ → ℕ
  | 330 => 9198868556285
  | 106683 => 18365110585071
  | 107013 => 18370009752179
  | 213366 => 19464622212847
  | 785974 => 21532969928488
  | 786634 => 21534301387623
  | 892657 => 21734867028622
  | _ => 0
private theorem test {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : PartitionBound b t) :
    b * 1066075456870165602 ≤ t * 544344724388865969 + (1-t) * 822289180973256016 := by
  have inj : ∀ i j : Fin 5, x i-y i = x j-y j → i = j := by decide +kernel
  have den : checkLog 1000000 21914991401785 21914991401788 40 = true := by decide +kernel
  have hn : 0 < 1000000 := by decide
  apply screen hb ht h w x y 1000000 40 1066075456870165602 544344724388865969 822289180973256016 hn
    (by decide +kernel) (by decide +kernel) (fun {i j} => inj i j)
  · have h' := value_bounds w w (lo ∘ w) (hi ∘ w)
      40 21914991401785 21914991401788 hn den (by decide +kernel)
    rw [show total w 21914991401785 (hi ∘ w) = 1066075456870165602 by decide +kernel] at h'
    exact h'.1
  · have h' := value_bounds w (fiber w x) (lo ∘ (fiber w x)) (hi ∘ (fiber w x))
      40 21914991401785 21914991401788 hn den (by decide +kernel)
    rw [show total w 21914991401788 (lo ∘ (fiber w x)) = 544344724388865969 by decide +kernel] at h'
    exact h'.2
  · have h' := value_bounds w (fiber w y) (lo ∘ (fiber w y)) (hi ∘ (fiber w y))
      40 21914991401785 21914991401788 hn den (by decide +kernel)
    rw [show total w 21914991401788 (lo ∘ (fiber w y)) = 544344724388865969 by decide +kernel] at h'
    exact h'.2
  · have h' := value_bounds w (fiber w (fun i => x i+y i)) (lo ∘ (fiber w (fun i => x i+y i))) (hi ∘ (fiber w (fun i => x i+y i)))
      40 21914991401785 21914991401788 hn den (by decide +kernel)
    rw [show total w 21914991401788 (lo ∘ (fiber w (fun i => x i+y i))) = 822289180973256016 by decide +kernel] at h'
    exact h'.2
end Upper

theorem mandatory {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h : PartitionBound kitExponent t) :
    0.61488 < t ∧ t < 0.86634 := by
  have hb : 0 < kitExponent := by linarith [kitExponent_ge]
  constructor
  · linarith only [Lower.test hb ht h,kitExponent_ge]
  · linarith only [Upper.test hb ht h,kitExponent_ge]

/-- A necessary condition on any proposed partition proof reaching or
improving 1002539/550576. No such certificate is assumed globally. -/
theorem competitive {b t : ℝ} (hb : 550576 / 1002539 ≤ b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (h : PartitionBound b t) :
    0.6325984 < t ∧ t < 0.8520412 := by
  have pos : 0 < b := by linarith
  constructor
  · linarith only [Lower.test pos ht h,hb]
  · linarith only [Upper.test pos ht h,hb]

/-- A restricted search loses nothing at the record or beyond it. -/
theorem record_iff {c : ℝ} (hc : 0 < c) (target : c ≤ 1002539 / 550576) :
    Constant3b.C3b ≤ c ↔ ∃ t ∈ Set.Ioo (0.6325984:ℝ) 0.8520412, PartitionBound (1/c) t := by
  rw [← partition_iff_c3b hc]
  constructor
  · rintro ⟨t,ht,h⟩
    have hb : 550576 / 1002539 ≤ 1/c := by
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 1002539) hc]
      linarith
    exact ⟨t,competitive hb ht h,h⟩
  · rintro ⟨t,⟨lo,hi⟩,h⟩
    exact ⟨t,⟨by linarith,by linarith⟩,h⟩

theorem optimal : ∃ t ∈ Set.Ioo (0.61488:ℝ) 0.86634, PartitionBound kitExponent t := by
  have hb : 0 < kitExponent := by linarith [kitExponent_ge]
  obtain ⟨t,ht,h⟩ := (partition_iff hb).mpr le_rfl
  exact ⟨t,mandatory ht h,h⟩

end Erdos650Three.WeightWindow
#print axioms Erdos650Three.WeightWindow.mandatory
#print axioms Erdos650Three.WeightWindow.competitive
#print axioms Erdos650Three.WeightWindow.record_iff
#print axioms Erdos650Three.WeightWindow.optimal

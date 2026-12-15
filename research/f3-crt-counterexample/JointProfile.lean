import MixedWitness

/-! Two estimates retaining the very same count of middle marks. -/
set_option autoImplicit false
namespace Erdos650Three
open Real Finset Lower

def Paired (s d : ℕ) (x y : ℝ) : Prop :=
  ((s:ℝ)^kitExponent)^22 ≤ max (x^12*(2*y)^10) (x^20*(2*y)^2) ∧
  ((d:ℝ)^kitExponent)^44 ≤ max (x^12*y^32) (x^20*y^24)

private theorem single_raw {m l k r : ℕ} (hm : 0 < m) (h : WindowBound m l r k)
    {x y : ℝ} (hx : 2*x = (l:ℝ)+r) (hy : 2*y = (k:ℝ)) :
    ((m:ℝ)^kitExponent)^22 ≤ max (x^12*(2*y)^10) (x^20*(2*y)^2) := by
  have hp := h.mul h.swap
  rw [mul_comm r l] at hp
  have w := balanced_projection hp (by positivity)
  push_cast at w
  rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg m)] at w
  have hs : (l:ℝ)*r ≤ x^2 := by nlinarith [sq_nonneg ((l:ℝ)-r),congrArg (fun z : ℝ => z^2) hx]
  rw [hy]
  calc
    _ = ((m:ℝ)^kitExponent*m^kitExponent)^11 := by ring
    _ ≤ _ := w
    _ ≤ max ((x^2)^6*((k:ℝ)*k)^5) ((x^2)^10*((k:ℝ)*k)) := by gcongr
    _ = _ := by congr 1 <;> ring

private theorem double_raw {m l a b r : ℕ} (hm : 0 < m)
    (h : WindowBound m l b a) (g : WindowBound m a r b)
    {x y : ℝ} (hx : 2*x = (l:ℝ)+r) (hy : 2*y = (a:ℝ)+b) :
    ((m:ℝ)^kitExponent)^44 ≤ max (x^12*y^32) (x^20*y^24) := by
  have f := h.mul g
  have p := f.mul f.swap
  rw [mul_comm (b*r) (l*a)] at p
  have w := balanced_projection p (by positivity)
  rw [show l*a*(b*r) = l*r*(a*b) by ring] at w
  push_cast at w
  simp only [Real.mul_rpow (by positivity : (0:ℝ) ≤ (m:ℝ)*m) (by positivity : (0:ℝ) ≤ (m:ℝ)*m),
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg m)] at w
  have hs : (l:ℝ)*r ≤ x^2 := by nlinarith [sq_nonneg ((l:ℝ)-r),congrArg (fun z : ℝ => z^2) hx]
  have hd : (a:ℝ)*b ≤ y^2 := by nlinarith [sq_nonneg ((a:ℝ)-b),congrArg (fun z : ℝ => z^2) hy]
  calc
    _ = ((m:ℝ)^kitExponent*m^kitExponent*(m^kitExponent*m^kitExponent))^11 := by ring
    _ ≤ _ := w
    _ ≤ max ((x^2*y^2)^6*(y^2*y^2)^5) ((x^2*y^2)^10*(y^2*y^2)) := by gcongr
    _ = _ := by congr 1 <;> ring

theorem paired_profile
    (z : ℝ) (hz : 0 ≤ z) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cov : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo z (z+3*(N:ℝ)) → a ∣ b → b ∈ T) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 2*x+2*y = T.card ∧
      Paired (singles z N A).card (doubles z N A).card x y := by
  obtain ⟨l,a,b,r,he,hk,h,g⟩ := double_geometry z hz N A T hA cov
  let x := ((l:ℝ)+r)/2
  let y := ((a:ℝ)+b)/2
  have ht : 2*x+2*y = T.card := by rw [he]; unfold x y; push_cast; ring
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  refine ⟨x,y,hx,hy,ht,?_,?_⟩
  · by_cases hn : (singles z N A).Nonempty
    · obtain ⟨i,k,j,he',hk',hs⟩ := single_geometry z hz N (singles z N A) T
        (fun d hd => hA d (mem_filter.mp hd).1)
        (fun d hd => cov d (mem_filter.mp hd).1) (fun _ hd => (mem_filter.mp hd).2) hn
      have hsum : i+j = l+r := by omega
      apply single_raw (card_pos.mpr hn) hs
      · unfold x
        rw [show 2 * (((l:ℝ)+r)/2) = (l:ℝ)+r by ring]
        exact_mod_cast hsum.symm
      · unfold y
        rw [show k = a+b by omega]
        push_cast
        ring
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,
        Real.zero_rpow (by linarith [kitExponent_ge] : kitExponent ≠ 0),zero_pow (by decide : 22 ≠ 0)]
      exact le_max_of_le_left (by positivity)
  · by_cases hn : (doubles z N A).Nonempty
    · exact double_raw (card_pos.mpr hn) h g (by unfold x; ring) (by unfold y; ring)
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,
        Real.zero_rpow (by linarith [kitExponent_ge] : kitExponent ≠ 0),zero_pow (by decide : 44 ≠ 0)]
      exact le_max_of_le_left (by positivity)

end Erdos650Three
#print axioms Erdos650Three.paired_profile

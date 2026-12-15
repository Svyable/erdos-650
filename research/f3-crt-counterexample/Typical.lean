import IID

/-!
# Simultaneous typical sets for four finite statistics

Apply the second-moment inequality once to the sum of all four squared
deviations. The first statistic has a lower cutoff and the others have
upper cutoffs.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset

private theorem half_mass {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : ∑ x, P x = 1) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (t : ℝ) (ht : 0 < t) (hmean : (∑ x, P x * Q x) ≤ t/2) :
    1/2 ≤ ∑ x ∈ univ.filter (fun x => Q x ≤ t), P x := by
  have htail : (∑ x ∈ univ.filter (fun x => ¬ Q x ≤ t), P x) * t ≤ t/2 := by
    rw [sum_mul]
    refine le_trans ?_ hmean
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := univ.filter (fun x => ¬ Q x ≤ t))
      (fun x => mul_nonneg (hp x) (hq x)))
    apply sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_left (lt_of_not_ge (mem_filter.mp hx).2).le (hp x)
  have htotal := sum_filter_add_sum_filter_not univ (fun x => Q x ≤ t) P
  rw [hP] at htotal
  have hu : (∑ x ∈ univ.filter (fun x => ¬ Q x ≤ t), P x) ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [htail]
  linarith only [hu, htotal]

theorem typical {α : Type} [Fintype α] [DecidableEq α]
    (p f g h j : α → ℝ) (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (ε : ℝ) (he : 0 < ε) (B : ℝ) :
    ∃ (n : ℕ) (T : Finset (Fin n → α)), B < (n : ℝ) ∧
      1/2 ≤ (∑ w ∈ T, (∏ i, p (w i))) ∧
      ∀ w ∈ T,
        (n : ℝ) * (∑ a, p a * f a) - n * ε ≤ (∑ i, f (w i)) ∧
        (∑ i, g (w i)) ≤ (n : ℝ) * (∑ a, p a * g a) + n * ε ∧
        (∑ i, h (w i)) ≤ (n : ℝ) * (∑ a, p a * h a) + n * ε ∧
        (∑ i, j (w i)) ≤ (n : ℝ) * (∑ a, p a * j a) + n * ε := by
  let V (u : α → ℝ) := ∑ a, p a * (u a - (∑ b, p b * u b))^2
  let v := V f + V g + V h + V j
  obtain ⟨n, hN⟩ := exists_nat_gt (max B (max 0 (2*v / ε^2)))
  obtain ⟨hB,hN⟩ := max_lt_iff.mp hN
  obtain ⟨hpos,hN⟩ := max_lt_iff.mp hN
  have hscale : 0 < (n : ℝ) * ε := mul_pos hpos he
  have hvar : (n : ℝ) * v ≤ (n * ε)^2/2 := by
    have h' := (div_lt_iff₀ (sq_pos_of_pos he)).mp hN
    linarith only [mul_lt_mul_of_pos_left h' hpos]
  let P (w : Fin n → α) := ∏ i, p (w i)
  let D (u : α → ℝ) (w : Fin n → α) := (∑ i, u (w i)) - (n : ℝ)*(∑ a, p a * u a)
  let Q (w : Fin n → α) := (D f w)^2 + (D g w)^2 + (D h w)^2 + (D j w)^2
  have hm (u : α → ℝ) : ∑ w, P w * (D u w)^2 = (n : ℝ) * V u :=
    iid_moment p u hp n
  have hmean : (∑ w, P w * Q w) ≤ (n * ε)^2/2 := by
    refine le_trans ?_ hvar
    simp only [Q, v, mul_add, sum_add_distrib, hm, le_refl]
  have hq (w) : 0 ≤ Q w := by unfold Q; positivity
  have hmass := half_mass P Q (iid_sum p hp n)
    (fun w => prod_nonneg (fun i _ => (hn (w i)).le)) hq _ (sq_pos_of_pos hscale) hmean
  refine ⟨n, _, hB, hmass, ?_⟩
  intro w hw
  have hb := (mem_filter.mp hw).2
  dsimp only [Q] at hb
  have h1 := sq_nonneg (D f w)
  have h2 := sq_nonneg (D g w)
  have h3 := sq_nonneg (D h w)
  have h4 := sq_nonneg (D j w)
  have bound (u : α → ℝ) (hu : (D u w)^2 ≤ (n * ε)^2) :
      -(n * ε) ≤ D u w ∧ D u w ≤ n * ε := by
    exact abs_le.mp (le_of_sq_le_sq (by rw [sq_abs]; exact hu) hscale.le)
  have a := (bound f (by linarith only [hb,h2,h3,h4])).1
  have b := (bound g (by linarith only [hb,h1,h3,h4])).2
  have c := (bound h (by linarith only [hb,h1,h2,h4])).2
  have d := (bound j (by linarith only [hb,h1,h2,h3])).2
  dsimp only [D] at a b c d
  exact ⟨by linarith only [a], by linarith only [b], by linarith only [c], by linarith only [d]⟩

end Erdos650Three
#print axioms Erdos650Three.typical

import ProjectionExponent

/-!
# The second moment of a finite product distribution

Splitting off the first symbol, the two mixed terms cancel against
centering. All sums are finite, and no measure theory is needed.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset

variable {α : Type} [Fintype α]

theorem iid_sum (p : α → ℝ) (hp : ∑ a, p a = 1) (n : ℕ) :
    ∑ w : Fin n → α, (∏ i, p (w i)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ => p)]
  simp [hp]

private theorem add_one_symbol (p g : α → ℝ)
    (hp : ∑ a, p a = 1) (hg : ∑ a, p a * g a = 0) (q s : ℝ) :
    ∑ a, p a * q * (g a + s)^2 = q * (∑ a, p a * (g a)^2) + q * s^2 := by
  calc
    _ = ∑ a, (q * (p a * (g a)^2) + 2*q*s * (p a * g a) + q*s^2 * p a) := by
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, hp, hg, mul_zero, add_zero, mul_one]

private theorem iid_centered (p g : α → ℝ) (hp : ∑ a, p a = 1)
    (hg : ∑ a, p a * g a = 0) (n : ℕ) :
    (∑ w : Fin n → α, (∏ i, p (w i)) * (∑ i, g (w i))^2)
      = (n : ℝ) * (∑ a, p a * (g a)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ, add_one_symbol p g hp hg]
    rw [sum_add_distrib, ← sum_mul, iid_sum p hp, ih, Nat.cast_succ]
    ring

/-- Variance of the sum of n independent copies of a statistic on a finite alphabet. -/
theorem iid_moment (p f : α → ℝ) (hp : ∑ a, p a = 1) (n : ℕ) :
    (∑ w : Fin n → α, (∏ i, p (w i)) *
        ((∑ i, f (w i)) - (n : ℝ) * (∑ a, p a * f a))^2) =
      (n : ℝ) * (∑ a, p a * (f a - (∑ b, p b * f b))^2) := by
  let g := fun a => f a - ∑ b, p b * f b
  have hg : ∑ a, p a * g a = 0 := by
    simp only [g, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hp, one_mul, sub_self]
  simpa only [g, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    using iid_centered p g hp hg n

end Erdos650Three

#print axioms Erdos650Three.iid_sum
#print axioms Erdos650Three.iid_moment

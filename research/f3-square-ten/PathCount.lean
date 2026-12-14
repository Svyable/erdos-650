import Matching
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sigma

/-! An exact three-link path inequality for arbitrary finite maps.
We use Cauchy–Schwarz with inverse degrees on the two outer links. -/
namespace ThreeCuts
open Fintype Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X A B C : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype C]

abbrev Fiber (f : X → A) (t : A) := {x // f x = t}
abbrev Twins (f : X → A) := Σ a, Fiber f a × Fiber f a
abbrev Arm (g : X → B) (f : X → A) (b : B) :=
  Σ x : Fiber g b, Fiber f (f x.val)
abbrev Paths (f : X → A) (g : X → B) (h : X → C) :=
  Σ b : B, Arm g f b × Arm g h b

theorem twins (f : X → A) :
    Fintype.card X ^ 2 ≤ Fintype.card A * Fintype.card (Twins f) := by
  have cnt := Fintype.sum_fiberwise f (fun _ => (1:ℕ))
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at cnt
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℕ))
    (fun a => Fintype.card (Fiber f a))
  simp only [one_mul,one_pow,sum_const,card_univ,smul_eq_mul,mul_one] at cs
  rw [← cnt]
  simpa only [Twins,Fiber,Fintype.card_sigma,Fintype.card_prod,pow_two] using cs

noncomputable def degree (f : X → A) (x : X) : ℝ := Fintype.card (Fiber f (f x))

omit [Fintype A] in
theorem deg_pos (f : X → A) (x : X) : 0 < degree f x := by
  have hp : 0 < Fintype.card (Fiber f (f x)) := Fintype.card_pos_iff.mpr ⟨⟨x,rfl⟩⟩
  unfold degree
  exact_mod_cast hp

theorem inverse_sum (f : X → A) : ∑ x, (degree f x)⁻¹ ≤ (Fintype.card A : ℝ) := by
  rw [← Fintype.sum_fiberwise f (fun x => (degree f x)⁻¹)]
  have bound (a : A) : ∑ x : Fiber f a, (degree f x.val)⁻¹ ≤ 1 := by
    have eq (x : Fiber f a) : degree f x.val = (Fintype.card (Fiber f a) : ℝ) := by
      unfold degree
      rw [x.property]
    simp only [eq,sum_const,card_univ,nsmul_eq_mul]
    by_cases hn : (Fintype.card (Fiber f a) : ℝ) = 0
    · simp [hn]
    rw [mul_inv_cancel₀ hn]
  simpa using (sum_le_sum (s := univ) (fun a _ => bound a))

omit [Fintype X] in
private lemma root_cs (s : Finset X) (u v : X → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (∑ x ∈ s, Real.sqrt (u x * v x))^2 ≤ (∑ x ∈ s, u x) * (∑ x ∈ s, v x) := by
  simp only [Real.sqrt_mul (hu _)]
  simpa only [Real.sq_sqrt (hu _),Real.sq_sqrt (hv _)] using
    sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (u x)) (fun x => Real.sqrt (v x))

theorem paths (f : X → A) (g : X → B) (h : X → C) :
    Fintype.card X ^ 4 ≤ Fintype.card A * Fintype.card C *
      (Fintype.card B * Fintype.card (Paths f g h)) := by
  let u := fun x => Real.sqrt (degree f x * degree h x)
  let v := fun x => Real.sqrt ((degree f x)⁻¹ * (degree h x)⁻¹)
  have uv (x : X) : Real.sqrt (u x * v x) = 1 := by
    unfold u v
    rw [← Real.sqrt_mul (mul_nonneg (deg_pos f x).le (deg_pos h x).le),
      ← mul_inv, mul_inv_cancel₀ (mul_pos (deg_pos f x) (deg_pos h x)).ne',
      Real.sqrt_one,Real.sqrt_one]
  have core : (Fintype.card X : ℝ)^2 ≤ (∑ x,u x)*(∑ x,v x) := by
    have q := root_cs univ u v (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    simpa only [uv,sum_const,card_univ,nsmul_eq_mul,mul_one] using q
  have low : (∑ x,v x)^2 ≤ (Fintype.card A : ℝ)*Fintype.card C := by
    have q := root_cs univ (fun x => (degree f x)⁻¹) (fun x => (degree h x)⁻¹)
      (fun x => inv_nonneg.mpr (deg_pos f x).le) (fun x => inv_nonneg.mpr (deg_pos h x).le)
    exact q.trans (mul_le_mul (inverse_sum f) (inverse_sum h)
      (sum_nonneg fun x _ => inv_nonneg.mpr (deg_pos h x).le) (by positivity))
  have high : (∑ x,u x)^2 ≤ (Fintype.card B : ℝ)*Fintype.card (Paths f g h) := by
    let w := fun b => ∑ x : Fiber g b, u x.val
    have eq : ∑ b, w b = ∑ x,u x := Fintype.sum_fiberwise g u
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : B => (1:ℝ)) w
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,eq] at cs
    apply cs.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Paths
    rw [Fintype.card_sigma,Nat.cast_sum]
    apply sum_le_sum
    intro b _
    have bound := root_cs univ (fun x : Fiber g b => degree f x.val)
      (fun x : Fiber g b => degree h x.val)
      (fun x => (deg_pos f x.val).le) (fun x => (deg_pos h x.val).le)
    simpa only [w,u,Arm,Fintype.card_prod,Fintype.card_sigma,Nat.cast_mul,Nat.cast_sum,degree] using bound
  have key : (Fintype.card X : ℝ)^4 ≤ (Fintype.card A : ℝ) * Fintype.card C *
      ((Fintype.card B : ℝ)*Fintype.card (Paths f g h)) := by
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul]
    have t := pow_le_pow_left₀ (sq_nonneg _) core 2
    rw [mul_pow,mul_comm] at t
    exact t.trans (mul_le_mul low high (sq_nonneg _) (by positivity))
  exact_mod_cast key


omit [Fintype X] [Fintype A] [Fintype B] [Fintype C] in
lemma path_ext {f : X → A} {g : X → B} {h : X → C} {u v : Paths f g h}
    (e₀ : u.2.1.2.val = v.2.1.2.val) (e₁ : u.2.1.1.val = v.2.1.1.val)
    (e₂ : u.2.2.1.val = v.2.2.1.val) (e₃ : u.2.2.2.val = v.2.2.2.val) : u = v := by
  rcases u with ⟨_,⟨⟨x,rfl⟩,⟨y,hy⟩⟩,⟨z,hz⟩,⟨w,hw⟩⟩
  rcases v with ⟨_,⟨⟨x',rfl⟩,⟨y',hy'⟩⟩,⟨z',hz'⟩,⟨w',hw'⟩⟩
  dsimp only at e₀ e₁ e₂ e₃
  subst x' y' z' w'
  rfl

omit [Fintype X] [Fintype A] in
lemma twins_ext {f : X → A} {u v : Twins f}
    (e₀ : u.2.1.val = v.2.1.val) (e₁ : u.2.2.val = v.2.2.val) : u = v := by
  rcases u with ⟨_,⟨x,rfl⟩,⟨y,hy⟩⟩
  rcases v with ⟨_,⟨x',rfl⟩,⟨y',hy'⟩⟩
  dsimp only at e₀ e₁
  subst x' y'
  rfl

end ThreeCuts
#print axioms ThreeCuts.twins
#print axioms ThreeCuts.paths

import Entropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A quantitative obstruction to finite entropy extremizers. -/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real
variable {A : Type} [Fintype A]

private theorem atom_le (p : A → ℝ) (hn : ∀ a, 0 < p a) (x : A → ℤ) (a : A) :
    p a ≤ marginal p x (x a) := by
  unfold marginal
  have h := single_le_sum (f := fun i => if x i = x a then p i else 0)
    (s := univ) (fun i _ => by split <;> [exact (hn i).le; exact le_rfl]) (mem_univ a)
  simpa only [if_true] using h

private theorem avg_pair (p f g : A → ℝ) (hp : ∑ a, p a = 1) :
    (∑ i : A × A, p i.1 * p i.2 * (f i.1 + g i.2)) =
      (∑ i, p i * f i) + ∑ i, p i * g i := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j, (p i * f i * p j + p i * (p j * g j)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp
      ring
    _ = _ := by simp only [sum_add_distrib,← mul_sum,hp,mul_one,← sum_mul,one_mul]

private theorem info_pair (p : A → ℝ) (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (x y : A → ℤ) (b : ℤ) :
    information (fun i : A × A => p i.1 * p i.2) (fun i => x i.1 + b*y i.2) ≤
      information p x + information p y := by
  unfold information
  rw [← avg_pair _ _ _ hp]
  apply sum_le_sum
  rintro ⟨i,j⟩ _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hn i).le (hn j).le)
  unfold surprise
  rw [← neg_add,← log_mul ((hn i).trans_le (atom_le p hn x i)).ne'
    ((hn j).trans_le (atom_le p hn y j)).ne']
  apply neg_le_neg
  apply log_le_log (mul_pos ((hn i).trans_le (atom_le p hn x i))
    ((hn j).trans_le (atom_le p hn y j)))
  unfold marginal
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  dsimp
  by_cases e : x u = x i
  · by_cases h : y v = y j
    · simp [e,h]
    · rw [if_neg h,mul_zero]
      split <;> first | exact (mul_pos (hn u) (hn v)).le | exact le_rfl
  · rw [if_neg e,zero_mul]
    split <;> first | exact (mul_pos (hn u) (hn v)).le | exact le_rfl

/-- Tensoring with the transpose replaces the separate coordinate costs by their average. -/
theorem balanced_entropy [DecidableEq A] [Nonempty A] (p : A → ℝ) (x y : A → ℤ)
    (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (hi : Function.Injective (fun a => x a - y a)) :
    2 * kitExponent * sourceEntropy p ≤
      max (information p x + information p y) (2 * information p (fun i => x i+y i)) := by
  let d := fun i => x i - y i
  let D := univ.image d
  have ne : D.Nonempty := univ_nonempty.image _
  let b := D.max' ne - D.min' ne + 1
  have bound (i j : A) : d i < d j + b := by
    have := le_max' D _ (mem_image_of_mem d (mem_univ i))
    have := min'_le D _ (mem_image_of_mem d (mem_univ j))
    unfold b
    omega
  let q := fun i : A × A => p i.1 * p i.2
  let X := fun i : A × A => x i.1 + b*y i.2
  let Y := fun i : A × A => y i.1 + b*x i.2
  have hq : ∑ a, q a = 1 := by simp only [q,Fintype.sum_prod_type,← mul_sum,hp,mul_one]
  have inj : Function.Injective (fun i => X i - Y i) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have he : d i - b*d j = d k - b*d l := by
      dsimp [X,Y] at h
      unfold d
      linear_combination h
    have hb : 0 ≤ b := by have := bound i i; omega
    have h₂ : d j = d l := by
      rcases lt_trichotomy (d j) (d l) with h'|h'|h'
      · have := mul_le_mul_of_nonneg_left (show d j + 1 ≤ d l by omega) hb
        rw [mul_add,mul_one] at this
        have := bound k i
        omega
      · exact h'
      · have := mul_le_mul_of_nonneg_left (show d l + 1 ≤ d j by omega) hb
        rw [mul_add,mul_one] at this
        have := bound i k
        omega
    rw [h₂] at he
    exact Prod.ext (hi (sub_left_inj.mp he)) (hi h₂)
  have src : sourceEntropy q = sourceEntropy p + sourceEntropy p := by
    unfold sourceEntropy q
    rw [← avg_pair _ (fun i => -log (p i)) (fun i => -log (p i)) hp]
    exact sum_congr rfl fun i _ => by rw [log_mul (hn _).ne' (hn _).ne',neg_add]
  have e := entropy_projection q X Y hq (fun i => mul_pos (hn _) (hn _)) inj
  rw [src] at e
  rw [show 2 * kitExponent * sourceEntropy p =
    kitExponent * (sourceEntropy p + sourceEntropy p) by ring]
  apply e.trans
  apply max_le
  · apply max_le
    · exact (info_pair p hp hn x y b).trans (le_max_left _ _)
    · exact (info_pair p hp hn y x b).trans (by rw [add_comm]; exact le_max_left _ _)
  · let s := fun i => x i + y i
    rw [show (fun i => X i + Y i) = (fun i : A × A => s i.1 + b*s i.2) by
      funext i; dsimp [X,Y,s]; ring]
    exact (info_pair p hp hn s s b).trans (by rw [← two_mul]; exact le_max_right _ _)

private theorem normalize (p v : A → ℝ) (hn : ∀ a, 0 < v a)
    {w : ℝ} (hw : 0 < w) (hp : ∑ a, p a = w) :
    w * (∑ a, p a / w * -log (v a / w)) = (∑ a, p a * -log (v a)) + w * log w := by
  calc
    _ = ∑ a, (p a * -log (v a) + p a * log w) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [log_div (hn _).ne' hw.ne']
      field_simp
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,hp]

private theorem scaled [DecidableEq A] [Nonempty A] (p : A → ℝ) (x y : A → ℤ)
    {w : ℝ} (hw : 1 ≤ w) (hp : ∑ a, p a = w) (hn : ∀ a, 0 < p a)
    (hi : Function.Injective (fun a => x a - y a)) :
    2 * kitExponent * sourceEntropy p ≤
      max (information p x + information p y) (2 * information p (fun i => x i+y i))
        + 2*w*log w := by
  have pos : 0 < w := by linarith
  let q := fun a => p a / w
  have eq (z : A → ℤ) : w * information q z = information p z + w * log w := by
    have marg (a : A) : marginal q z (z a) = marginal p z (z a) / w := by
      unfold marginal q
      simp only [div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro i _
      split <;> simp
    unfold information surprise
    simp only [marg]
    exact normalize p _ (fun a => (hn a).trans_le (atom_le p hn z a)) pos hp
  have e := mul_le_mul_of_nonneg_left (balanced_entropy q x y
    (by unfold q; simp only [div_eq_mul_inv,← sum_mul,hp,mul_inv_cancel₀ pos.ne']) (fun a => div_pos (hn a) pos) hi) pos.le
  have es : w * sourceEntropy q = sourceEntropy p + w * log w := normalize p p hn pos hp
  rw [mul_left_comm w,mul_max_of_nonneg _ _ pos.le,mul_add,eq,eq,
    mul_left_comm w 2,eq,es] at e
  have k : 0 ≤ kitExponent := by linarith [kitExponent_ge]
  have t := mul_nonneg k (mul_nonneg pos.le (log_nonneg hw))
  rcases le_max_iff.mp e with e|e
  · linarith [le_max_left (information p x + information p y)
      (2 * information p (fun i => x i+y i))]
  · linarith [le_max_right (information p x + information p y)
      (2 * information p (fun i => x i+y i))]

private def extra {B : Type} (f : A → B) (v : B) : A ⊕ Unit → B :=
  Sum.elim f (fun _ => v)

private theorem split_sum (f : A ⊕ Unit → ℝ) :
    ∑ a, f a = (∑ i, f (.inl i)) + f (.inr ()) := by
  rw [Fintype.sum_sum_type]
  simp

private theorem extra_info (p : A → ℝ) (hn : ∀ i, 0 < p i) (x : A → ℤ)
    (u : ℤ) {t : ℝ} (ht : 0 < t) :
    information (extra p t) (extra x u) ≤
      information p x + t * -log (marginal p x u + t) := by
  let q := extra p t
  let X := extra x u
  have base : information q X ≤ information p x + t * -log (marginal q X u) := by
    unfold information
    rw [split_sum]
    apply add_le_add _ (le_refl (t * -log (marginal q X u)))
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hn i).le
    apply neg_le_neg
    apply log_le_log ((hn i).trans_le (atom_le p hn x i))
    unfold marginal
    rw [split_sum]
    exact le_add_of_nonneg_right (by split <;> first | exact ht.le | exact le_rfl)
  have eq : marginal q X u = marginal p x u + t := by
    unfold marginal
    rw [split_sum]
    simp [X,q,extra]
  rw [eq] at base
  exact base

/-- Every missing difference constrains all three marginal masses at once.
The auxiliary mass t can be chosen separately for every candidate pair. -/
theorem missing_difference [DecidableEq A] (p : A → ℝ) (x y : A → ℤ)
    (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (hi : Function.Injective (fun a => x a - y a)) (u v : ℤ)
    (fresh : ∀ a, x a - y a ≠ u - v) {t : ℝ} (ht : 0 < t) (small : t ≤ 1) :
    2 * kitExponent * (sourceEntropy p + t * -log t) ≤
      max (information p x + information p y +
        t * (-log (marginal p x u + t) - log (marginal p y v + t)))
        (2 * (information p (fun a => x a + y a) +
          t * -log (marginal p (fun a => x a + y a) (u+v) + t))) + 4*t := by
  have hq : ∑ a, extra p t a = 1+t := by rw [split_sum]; exact congrArg (· + t) hp
  have inj : Function.Injective (fun a => extra x u a - extra y v a) := by
    rintro (a|⟨⟩) (b|⟨⟩) h
    · exact congrArg Sum.inl (hi h)
    · exact (fresh a h).elim
    · exact (fresh b h.symm).elim
    · rfl
  have e := scaled (extra p t) (extra x u) (extra y v) (by linarith : 1 ≤ 1+t)
    hq (by rintro (a|a); exact hn a; exact ht) inj
  have src : sourceEntropy (extra p t) = sourceEntropy p + t * -log t := by
    unfold sourceEntropy
    rw [split_sum]
    rfl
  let s := fun a => x a + y a
  have es : (fun a => extra x u a + extra y v a) = extra s (u+v) := by
    funext a
    cases a <;> rfl
  rw [src,es] at e
  have norm : 2 * (1+t) * log (1+t) ≤ 4*t := by
    have h := log_le_sub_one_of_pos (by linarith : 0 < 1+t)
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  apply e.trans
  apply add_le_add _ norm
  apply max_le_max
  · linarith only [extra_info p hn x u ht,extra_info p hn y v ht]
  · exact mul_le_mul_of_nonneg_left (extra_info p hn s (u+v) ht) (by norm_num)

private theorem mass_nn (p : A → ℝ) (hn : ∀ a, 0 < p a) (x : A → ℤ) (u : ℤ) :
    0 ≤ marginal p x u :=
  sum_nonneg fun a _ => by split <;> first | exact (hn a).le | exact le_rfl

/-- One extremal difference and one different sum suffice. The gain depends
only on the two indicated masses, regardless of the remaining support. -/
theorem entropy_escape [DecidableEq A] (p : A → ℝ) (x y : A → ℤ)
    (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (hi : Function.Injective (fun a => x a - y a)) (i j : A)
    (top : ∀ a, x a - y a ≤ x i - y i) (diff : x i + y i ≠ x j + y j) :
    kitExponent * sourceEntropy p + exp (-(max (11*(6-log (p i))) (6-2*log (p j)))) ≤
      max ((information p x + information p y)/2) (information p (fun a => x a + y a)) := by
  obtain ⟨u,v,old,add,gt⟩ : ∃ u v : ℤ, (x i = u ∨ y i = v) ∧
      x j + y j = u + v ∧ x i - y i < u - v := by
    rcases lt_or_gt_of_ne diff with h|h
    · exact ⟨x j+y j-y i,y i,Or.inr rfl,by omega,by omega⟩
    · exact ⟨x i,x j+y j-x i,Or.inl rfl,by omega,by omega⟩
  let L := max (11*(6-log (p i))) (6-2*log (p j))
  let t := exp (-L)
  have li : log (p i) ≤ 0 :=
    log_nonpos (hn i).le ((single_le_sum (f := p) (fun a _ => (hn a).le) (mem_univ i)).trans hp.le)
  have l1 : 11*(6-log (p i)) ≤ L := le_max_left _ _
  have l2 : 6-2*log (p j) ≤ L := le_max_right _ _
  have hl : 0 ≤ L := by linarith
  have ht : 0 < t := exp_pos _
  have lt : -log t = L := by rw [show t = exp (-L) from rfl,log_exp,neg_neg]
  have small : t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hl)
  let s := fun a => x a + y a
  have e := missing_difference p x y hp hn hi u v
    (fun a => (lt_of_le_of_lt (top a) gt).ne) ht small
  rw [lt] at e
  have k : 2 * kitExponent * L ≥ L + L/11 := by
    nlinarith [mul_le_mul_of_nonneg_right kitExponent_ge hl]
  have k1 := mul_le_mul_of_nonneg_right
    (show 2 * kitExponent * L ≥ 6-log (p i) + L by linarith) ht.le
  have k2 := mul_le_mul_of_nonneg_right
    (show 2 * kitExponent * L ≥ 6-2*log (p j) by linarith) ht.le
  have free (z : A → ℤ) (a : ℤ) : -log (marginal p z a + t) ≤ L := by
    rw [← lt]
    exact neg_le_neg (log_le_log ht (le_add_of_nonneg_left (mass_nn p hn z a)))
  have oldval (z : A → ℤ) (a : ℤ) (k : A) (h : z k = a) :
      -log (marginal p z a + t) ≤ -log (p k) := by
    rw [← h]
    exact neg_le_neg (log_le_log (hn k) ((atom_le p hn z k).trans (le_add_of_nonneg_right ht.le)))
  rw [← max_add_add_right] at e
  rcases le_max_iff.mp e with h|h
  · apply le_max_of_le_left
    have b : t * (-log (marginal p x u + t) - log (marginal p y v + t)) ≤
        t * (L - log (p i)) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      rcases old with a|a
      · linarith only [oldval x u i a,free y v]
      · linarith only [oldval y v i a,free x u]
    change kitExponent * sourceEntropy p + t ≤ _
    linarith only [h,b,k1]
  · apply le_max_of_le_right
    change kitExponent * sourceEntropy p + t ≤ information p s
    have b := mul_le_mul_of_nonneg_left (oldval s (u+v) j add) ht.le
    change 2 * kitExponent * (sourceEntropy p + t * L) ≤
      2 * (information p s + t * -log (marginal p s (u+v) + t)) + 4*t at h
    linarith only [h,b,k2]


/-- Inverse statement. Every pair passing both mass tests has its difference
represented as soon as the balanced entropy deficit is less than t. -/
theorem heavy_difference [DecidableEq A] (p : A → ℝ) (x y : A → ℤ)
    (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (hi : Function.Injective (fun a => x a - y a)) (u v : ℤ)
    {t : ℝ} (ht : 0 < t) (small : t ≤ 1)
    (near : max ((information p x + information p y)/2)
      (information p (fun a => x a + y a)) < kitExponent * sourceEntropy p + t)
    (xy : exp 6 * t ^ (2 * kitExponent) ≤ (marginal p x u + t) * (marginal p y v + t))
    (ss : exp 6 * t ^ (2 * kitExponent) ≤ (marginal p (fun a => x a + y a) (u+v) + t)^2) :
    ∃ a, x a - y a = u - v := by
  by_contra! fresh
  have e := missing_difference p x y hp hn hi u v fresh ht small
  have px := add_pos_of_nonneg_of_pos (mass_nn p hn x u) ht
  have py := add_pos_of_nonneg_of_pos (mass_nn p hn y v) ht
  have c : 0 < exp 6 * t ^ (2 * kitExponent) :=
    mul_pos (exp_pos _) (rpow_pos_of_pos ht _)
  have a := log_le_log c xy
  have b := log_le_log c ss
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos ht _).ne',log_exp,log_rpow ht,
    log_mul px.ne' py.ne'] at a
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos ht _).ne',log_exp,log_rpow ht,log_pow] at b
  norm_num only [Nat.cast_ofNat] at b
  rw [← max_add_add_right] at e
  rcases max_lt_iff.mp near with ⟨h₁,h₂⟩
  rcases le_max_iff.mp e with h|h
  · linarith only [h,h₁,mul_le_mul_of_nonneg_left a ht.le]
  · linarith only [h,h₂,mul_le_mul_of_nonneg_left b ht.le]

end Erdos650Three
#print axioms Erdos650Three.balanced_entropy
#print axioms Erdos650Three.missing_difference
#print axioms Erdos650Three.entropy_escape
#print axioms Erdos650Three.heavy_difference

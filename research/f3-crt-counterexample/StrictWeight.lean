import WeightWindow
import KitDigits

/-! A fourth-power endpoint mass obstruction for every optimal weighting.
Normalization and insertion calculations adapted from EntropyGap. -/
set_option autoImplicit false
namespace Erdos650Three.StrictWeight
open Real Finset
variable {A : Type} [Fintype A]

private theorem atom_le (p : A → ℝ) (hn : ∀ a, 0 < p a) (x : A → ℤ) (a : A) :
    p a ≤ marginal p x (x a) := by
  unfold marginal
  have h := single_le_sum (f := fun i => if x i = x a then p i else 0)
    (s := univ) (fun i _ => by split <;> [exact (hn i).le; exact le_rfl]) (mem_univ a)
  simpa only [if_true] using h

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

private theorem mass_nn (p : A → ℝ) (hn : ∀ a, 0 < p a) (x : A → ℤ) (u : ℤ) :
    0 ≤ marginal p x u :=
  sum_nonneg fun a _ => by split <;> first | exact (hn a).le | exact le_rfl


private theorem scaled [Nonempty A] {r : ℝ} (support : Supports r)
    (p : A → ℝ) (x y : A → ℤ)
    {w : ℝ} (hw : 1 ≤ w) (hp : ∑ a, p a = w) (hn : ∀ a, 0 < p a)
    (hi : Function.Injective (fun a => x a - y a)) :
    2 * kitExponent * sourceEntropy p ≤
      r * (information p x + information p y) +
      (1-r) * (2 * information p (fun i => x i+y i)) + 2*w*log w := by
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
  have e := mul_le_mul_of_nonneg_left (support q x y
    (by unfold q; simp only [div_eq_mul_inv,← sum_mul,hp,mul_inv_cancel₀ pos.ne']) (fun a => div_pos (hn a) pos) hi) pos.le
  have es : w * sourceEntropy q = sourceEntropy p + w * log w := normalize p p hn pos hp
  rw [mul_left_comm w,mul_add,mul_left_comm w r,← mul_div_assoc,mul_add,
    mul_left_comm w (1-r),eq,eq,eq,es] at e
  have k : 0 ≤ kitExponent := by linarith [kitExponent_ge]
  linarith only [e,mul_nonneg k (mul_nonneg pos.le (log_nonneg hw))]

theorem escape {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (support : Supports r)
    (p : A → ℝ) (x y : A → ℤ)
    (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (hi : Function.Injective (fun a => x a - y a)) (i j : A)
    (top : ∀ a, x a - y a ≤ x i - y i) (diff : x i + y i ≠ x j + y j) :
    kitExponent * sourceEntropy p + exp (-30 + 4*log (p i) + 2*log (p j)) ≤
      r * ((information p x + information p y)/2) +
        (1-r) * information p (fun a => x a + y a) := by
  obtain ⟨u,v,old,add,gt⟩ : ∃ u v : ℤ, (x i = u ∨ y i = v) ∧
      x j + y j = u + v ∧ x i - y i < u - v := by
    rcases lt_or_gt_of_ne diff with h|h
    · exact ⟨x j+y j-y i,y i,Or.inr rfl,by omega,by omega⟩
    · exact ⟨x i,x j+y j-x i,Or.inl rfl,by omega,by omega⟩
  let L := 30 - 4*log (p i) - 2*log (p j)
  let t := exp (-L)
  have lp (a : A) : log (p a) ≤ 0 :=
    log_nonpos (hn a).le ((single_le_sum (f := p) (fun b _ => (hn b).le) (mem_univ a)).trans hp.le)
  have hl : 0 ≤ L := by unfold L; linarith [lp i,lp j]
  have ht : 0 < t := exp_pos _
  have lt : -log t = L := by rw [show t = exp (-L) from rfl,log_exp,neg_neg]
  have small : t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hl)
  have fresh (a : A) : x a - y a ≠ u - v := (lt_of_le_of_lt (top a) gt).ne
  have hq : ∑ a, extra p t a = 1+t := by rw [split_sum]; exact congrArg (· + t) hp
  have inj : Function.Injective (fun a => extra x u a - extra y v a) := by
    rintro (a|⟨⟩) (b|⟨⟩) h
    · exact congrArg Sum.inl (hi h)
    · exact (fresh a h).elim
    · exact (fresh b h.symm).elim
    · rfl
  have e := scaled support (extra p t) (extra x u) (extra y v) (by linarith : 1 ≤ 1+t)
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
  have free (z : A → ℤ) (a : ℤ) : -log (marginal p z a + t) ≤ L := by
    rw [← lt]
    exact neg_le_neg (log_le_log ht (le_add_of_nonneg_left (mass_nn p hn z a)))
  have oldval (z : A → ℤ) (a : ℤ) (k : A) (h : z k = a) :
      -log (marginal p z a + t) ≤ -log (p k) := by
    rw [← h]
    exact neg_le_neg (log_le_log (hn k) ((atom_le p hn z k).trans (le_add_of_nonneg_right ht.le)))
  have b : t * (-log (marginal p x u + t) - log (marginal p y v + t)) ≤
        t * (L - log (p i)) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      rcases old with a|a
      · linarith only [oldval x u i a,free y v]
      · linarith only [oldval y v i a,free x u]

  have bounds := WeightWindow.mandatory hr
    (partition_of_support hr support (by linarith [kitExponent_ge]) le_rfl)
  have margin : r * (L - log (p i)) + (1-r) * (2 * -log (p j)) + 6 ≤
      2 * kitExponent * L := by
    have a := mul_le_mul_of_nonneg_right bounds.2.le
      (show 0 ≤ L - log (p i) + 2 * log (p j) by unfold L; linarith [lp i])
    have c := mul_le_mul_of_nonneg_right kitExponent_ge hl
    unfold L at a c ⊢
    linarith only [a,c,lp i,lp j]
  have ax := extra_info p hn x u ht
  have ay := extra_info p hn y v ht
  have az := extra_info p hn s (u+v) ht
  have xy := mul_le_mul_of_nonneg_left (show
      information (extra p t) (extra x u) + information (extra p t) (extra y v) ≤
      information p x + information p y + t * (L - log (p i)) by
        linarith only [ax,ay,b]) hr.1
  have z := mul_le_mul_of_nonneg_left
    (az.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (oldval s (u+v) j add) ht.le))) (sub_nonneg.mpr hr.2)
  rw [lt] at e
  rw [show -30 + 4*log (p i) + 2*log (p j) = -L by unfold L; ring]
  change kitExponent * sourceEntropy p + t ≤
    r * ((information p x + information p y)/2) + (1-r) * information p s
  linarith only [e,norm,xy,z,mul_le_mul_of_nonneg_right margin ht.le]

private theorem faithful (p : A → ℝ) (x : A → ℤ) (hx : Function.Injective x) :
    information p x = sourceEntropy p := by
  unfold information sourceEntropy surprise marginal
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hji
    exact if_neg (fun e => hji (hx e))
  · exact fun h => (h (mem_univ i)).elim

/-- No positive-entropy law with distinct integer differences attains
any supporting inequality at the sharp exponent. -/
theorem strict [Nonempty A] {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (support : Supports r)
    (p : A → ℝ) (x y : A → ℤ) (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (hi : Function.Injective (fun a => x a - y a)) (positive : 0 < sourceEntropy p) :
    kitExponent * sourceEntropy p <
      r * ((information p x + information p y)/2) +
        (1-r) * information p (fun a => x a + y a) := by
  obtain ⟨i,_,top⟩ := exists_max_image univ (fun a => x a - y a) univ_nonempty
  by_cases h : ∃ j, x i + y i ≠ x j + y j
  · obtain ⟨j,hj⟩ := h
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (exp_pos _))
      (escape hr support p x y hp hn hi i j (fun a => top a (mem_univ a)) hj)
  push Not at h
  have hx : Function.Injective x := by
    intro a b he
    apply hi
    dsimp
    have := (h a).symm.trans (h b)
    omega
  have hy : Function.Injective y := by
    intro a b he
    apply hi
    dsimp
    have := (h a).symm.trans (h b)
    omega
  have hs : information p (fun a => x a + y a) = 0 := by
    rw [show (fun a => x a + y a) = (fun _ : A => x i + y i) from funext fun a => (h a).symm]
    simp [information,surprise,marginal,hp]
  have bounds := WeightWindow.mandatory hr
    (partition_of_support hr support (by linarith [kitExponent_ge]) le_rfl)
  have k : kitExponent < r := by linarith only [bounds.1,kitExponent_le.trans_lt log_ratio_lt]
  rw [faithful p x hx,faithful p y hy,hs]
  linarith only [mul_lt_mul_of_pos_right k positive]

/-- One weight works strictly for all nontrivial finite laws at once. -/
theorem universal_strict :
    ∃ r ∈ Set.Icc (0:ℝ) 1, Supports r ∧
      ∀ {I : Type} [Fintype I] [Nonempty I] (p : I → ℝ) (x y : I → ℤ),
        (∑ i, p i = 1) → (∀ i, 0 < p i) → Function.Injective (fun i => x i-y i) →
        0 < sourceEntropy p →
        kitExponent * sourceEntropy p <
          r * ((information p x + information p y)/2) +
            (1-r) * information p (fun i => x i+y i) := by
  obtain ⟨r,hr,hs⟩ := universal_weight
  refine ⟨r,hr,hs,?_⟩
  intro I f n
  exact strict hr hs

end Erdos650Three.StrictWeight
#print axioms Erdos650Three.StrictWeight.escape
#print axioms Erdos650Three.StrictWeight.strict
#print axioms Erdos650Three.StrictWeight.universal_strict

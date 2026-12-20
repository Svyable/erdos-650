import WeightWindow

/-! Removing a dimension-free constant and identifying the endpoint references. -/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

private theorem removeLoss {b t L : ℝ}
    (h : ∀ u v, Attained b u v → -L ≤ t*u + (1-t)*v) : SupportsAt b t := by
  intro I tI nI p x y hp hn hi
  let u := (information p x + information p y)/2 - b * sourceEntropy p
  let v := information p (fun i => x i+y i) - b * sourceEntropy p
  have base : Attained b u v := ⟨I,tI,nI,p,x,y,hp,hn,hi,le_rfl,le_rfl⟩
  have copies (n : ℕ) : Attained b (((n:ℝ)+1)*u) (((n:ℝ)+1)*v) := by
    induction n with
    | zero => simpa using base
    | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul] using combine ih base
  by_contra! bad
  have pos : 0 < -(t*u + (1-t)*v) := by unfold u v; linarith
  obtain ⟨n,hn'⟩ := exists_nat_gt (L / -(t*u + (1-t)*v))
  rw [div_lt_iff₀ pos] at hn'
  linarith only [pos,hn',h _ _ (copies n)]

/-- Only a single endpoint distribution and one sum distribution are tested. -/
def DiagonalBound (b t K : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (x y : I → ℤ),
    Function.Injective (fun i => x i-y i) →
    ∀ a s : ℤ → ℝ, Budget a → Budget s →
    (∀ i, 0 < a (x i)) → (∀ i, 0 < a (y i)) → (∀ i, 0 < s (x i+y i)) →
    ∑ i, mass b t a a s (x i) (y i) ≤ K

private theorem average_log {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    log u - log 2 ≤ log ((u+v)/2) := by
  rw [← log_div hu.ne' (by norm_num : (2:ℝ) ≠ 0)]
  exact log_le_log (by positivity) (by linarith)

private theorem margNN {I : Type} [Fintype I] (p : I → ℝ) (hn : ∀ i, 0 < p i)
    (x : I → ℤ) (u : ℤ) : 0 ≤ marginal p x u :=
  sum_nonneg fun i _ => by split <;> first | exact (hn i).le | exact le_rfl

theorem diagonal_iff {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∃ K : ℝ, DiagonalBound b t K) ↔ PartitionBound b t := by
  constructor
  · rintro ⟨K,hK⟩
    apply (partition_iff_support hb ht).mpr
    refine removeLoss (L := b * log K + t * log 2) ?_
    rintro u v ⟨I,tI,nI,p,x,y,hp,hn,hi,hu,hv⟩
    let A := marginal p x
    let B := marginal p y
    let s := marginal p (fun i => x i+y i)
    let a := fun z => (A z+B z)/2
    have ha : Budget a := by
      intro S
      unfold a
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
      have ax : ∑ z ∈ S, A z ≤ 1 := marginal_budget p hp hn x S
      have by' : ∑ z ∈ S, B z ≤ 1 := marginal_budget p hp hn y S
      linarith
    have hx (i : I) : 0 < a (x i) :=
      div_pos (add_pos_of_pos_of_nonneg (atom_pos p hn x i) (margNN p hn y _)) (by norm_num)
    have hy (i : I) : 0 < a (y i) :=
      div_pos (add_pos_of_nonneg_of_pos (margNN p hn x _) (atom_pos p hn y i)) (by norm_num)
    have e := hK x y hi a s ha (marginal_budget p hp hn _) hx hy
      (atom_pos p hn (fun i => x i+y i))
    let f := fun i => price t A B s (x i) (y i) / b
    let g := fun i => price t a a s (x i) (y i) / b
    have q := (gibbs_lower p hp hn g).trans e
    have l := log_le_log (exp_pos _) q
    rw [log_exp] at l
    have each (i : I) : f i - t * log 2 / b ≤ g i := by
      have ax : log (A (x i)) - log 2 ≤ log (a (x i)) :=
        average_log (atom_pos p hn x i) (margNN p hn y _)
      have by' : log (B (y i)) - log 2 ≤ log (a (y i)) := by
        unfold a
        rw [add_comm]
        exact average_log (atom_pos p hn y i) (margNN p hn x _)
      unfold f g price
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hb.le
      linarith only [mul_le_mul_of_nonneg_left ax ht.1,mul_le_mul_of_nonneg_left by' ht.1]
    have E := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (hn i).le
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul] at E
    have pr : -weightedDeficit b t p x y / b = sourceEntropy p + ∑ i, p i * f i :=
      price_eq p x y t hb
    have z : (-weightedDeficit b t p x y - t * log 2) / b ≤ log K := by
      rw [sub_div,pr]
      linarith only [E,l]
    rw [div_le_iff₀ hb] at z
    unfold weightedDeficit at z
    linarith only [z,mul_le_mul_of_nonneg_left hu ht.1,
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.2)]
  · intro h
    exact ⟨1,fun x y hi a s ha hs hx hy hz => h x y hi a a s ha ha hs hx hy hz⟩

end Erdos650Three
#print axioms Erdos650Three.diagonal_iff

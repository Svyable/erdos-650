import EntropyCertificate

/-! Two exceptional pairs in an otherwise independent square.
The product, normalization and insertion lemmas adapt EntropyGap.lean
from Svyable/erdos-650 PR 97 (also used by PR 98). -/
set_option autoImplicit false
namespace Erdos650Three.Splice
open Real Finset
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

def extra {B : Type} (f : A → B) (v : B) : A ⊕ Unit → B :=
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

noncomputable def peak (p : A → ℝ) (x y : A → ℤ) :=
  max (max (information p x) (information p y)) (information p (fun i => x i+y i))

abbrev Board (A : Type) := ((A × A) ⊕ Unit) ⊕ Unit

def square (p : A → ℝ) (i : A × A) := p i.1 * p i.2
def digit (B : ℤ) (x : A → ℤ) (i : A × A) := x i.1 + B * x i.2
def extend (B u v : ℤ) (x : A → ℤ) := extra (extra (digit B x) u) v
def raw (p : A → ℝ) (t : ℝ) := extra (extra (square p) t) t
noncomputable def perturbed (p : A → ℝ) (t : ℝ) (i : Board A) :=
  raw p t i / (1+2*t)

theorem raw_sum (p : A → ℝ) (hp : ∑ i, p i = 1) (t : ℝ) :
    ∑ i, raw p t i = 1+2*t := by
  have h : ∑ i, square p i = 1 := by
    simp only [square,Fintype.sum_prod_type,← mul_sum,hp,mul_one]
  unfold raw
  rw [split_sum]
  change (∑ i, extra (square p) t i) + t = _
  rw [split_sum]
  change (∑ i, square p i) + t + t = _
  rw [h]
  ring

omit [Fintype A] in
theorem raw_pos (p : A → ℝ) (hn : ∀ i, 0 < p i) {t : ℝ} (ht : 0 < t) :
    ∀ i, 0 < raw p t i := by
  rintro ((i|i)|i)
  · exact mul_pos (hn _) (hn _)
  · exact ht
  · exact ht

theorem law_ok (p : A → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    {t : ℝ} (ht : 0 < t) :
    (∑ i, perturbed p t i) = 1 ∧ ∀ i, 0 < perturbed p t i := by
  constructor
  · unfold perturbed
    simp only [div_eq_mul_inv,← sum_mul,raw_sum p hp,mul_inv_cancel₀ (by positivity : (1+2*t) ≠ 0)]
  · intro i
    exact div_pos (raw_pos p hn ht _) (by positivity)

private theorem source (p : A → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    {t : ℝ} (ht : 0 < t) :
    (1+2*t)*sourceEntropy (perturbed p t) =
      2*sourceEntropy p + 2*t*(-log t) + (1+2*t)*log (1+2*t) := by
  have h : sourceEntropy (square p) = sourceEntropy p + sourceEntropy p := by
    unfold sourceEntropy square
    rw [← avg_pair _ (fun i => -log (p i)) (fun i => -log (p i)) hp]
    exact sum_congr rfl fun i _ => by rw [log_mul (hn _).ne' (hn _).ne',neg_add]
  have s : sourceEntropy (raw p t) = sourceEntropy (square p) + t*(-log t) + t*(-log t) := by
    unfold sourceEntropy
    rw [split_sum,split_sum]
    rfl
  refine (normalize _ _ (raw_pos p hn ht) (by positivity) (raw_sum p hp t)).trans ?_
  change sourceEntropy (raw p t) + _ = _
  rw [s,h]
  ring

private theorem insert_cost (p : A → ℝ) (hn : ∀ i, 0 < p i)
    (x : A → ℤ) (u v : ℤ) {t : ℝ} (ht : 0 < t) {K : ℝ}
    (hk : ∃ i, (x i = u ∨ x i = v) ∧ -log (p i) ≤ K) :
    information (extra (extra p t) t) (extra (extra x u) v) ≤
      information p x + t*(-log t + K) := by
  have h1 := extra_info p hn x u ht
  have he : ∀ i, 0 < extra p t i := by rintro (i|i); exact hn i; exact ht
  have h2 := extra_info _ he (extra x u) v ht
  have nn (z : ℤ) : 0 ≤ marginal p x z :=
    sum_nonneg fun i _ => by split <;> first | exact (hn i).le | exact le_rfl
  have hv : marginal p x v ≤ marginal (extra p t) (extra x u) v := by
    unfold marginal
    rw [split_sum]
    exact le_add_of_nonneg_right (by split <;> first | exact ht.le | exact le_rfl)
  have hb : -log (marginal p x u + t) +
      -log (marginal (extra p t) (extra x u) v + t) ≤ -log t + K := by
    obtain ⟨i,hi,kk⟩ := hk
    have hh := atom_le p hn x i
    rcases hi with hi|hi
    · rw [hi] at hh
      have a := log_le_log (hn i) (hh.trans (le_add_of_nonneg_right ht.le))
      have b := log_le_log ht (le_add_of_nonneg_left ((nn v).trans hv))
      linarith
    · rw [hi] at hh
      have a := log_le_log ht (le_add_of_nonneg_left (nn u))
      have b := log_le_log (hn i) ((hh.trans hv).trans (le_add_of_nonneg_right ht.le))
      linarith
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hb ht.le]

private theorem cost (p : A → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    (x : A → ℤ) (B u v : ℤ) {t : ℝ} (ht : 0 < t) {K : ℝ}
    (hk : ∃ i, (digit B x i = u ∨ digit B x i = v) ∧ -log (square p i) ≤ K) :
    (1+2*t) * information (perturbed p t) (extend B u v x) ≤
      2*information p x + t*(-log t + K) + (1+2*t)*log (1+2*t) := by
  let z := extend B u v x
  have marg (i : Board A) : marginal (perturbed p t) z (z i) =
      marginal (raw p t) z (z i) / (1+2*t) := by
    unfold marginal perturbed
    simp only [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro j _
    split <;> simp
  change (1+2*t) * information (perturbed p t) z ≤ _
  unfold information surprise
  simp only [marg]
  have e := normalize (raw p t) (fun i => marginal (raw p t) z (z i))
    (fun i => (raw_pos p hn ht i).trans_le (atom_le _ (raw_pos p hn ht) z i))
    (by positivity) (raw_sum p hp t)
  refine e.le.trans (add_le_add ?_ le_rfl)
  have ha := insert_cost (square p) (fun i => mul_pos (hn _) (hn _)) (digit B x) u v ht hk
  exact ha.trans (add_le_add (by rw [two_mul]; exact info_pair p hp hn x x B) le_rfl)

/-- A strict gain against every target up through Katz–Tao. Neither the
weights nor the projections need to be symmetric. Each projection has to
reuse one bin of the square, possibly a different one on each axis. -/
theorem gain (p : A → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    (x y : A → ℤ) (B u v : ℤ) {t K c : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hl : 11*K+72 ≤ -log t)
    (hk : 0 ≤ K) (hc : 0 ≤ c) (hc' : c ≤ 11/6)
    (hx : ∃ i, (digit B x i = u ∨ digit B x i = v) ∧ -log (square p i) ≤ K)
    (hy : ∃ i, (digit B y i = v ∨ digit B y i = u) ∧ -log (square p i) ≤ K)
    (hs : ∃ i, digit B (fun j => x j+y j) i = u+v ∧ -log (square p i) ≤ K) :
    2*(sourceEntropy p - c*peak p x y) + t ≤
      (1+2*t)*(sourceEntropy (perturbed p t) -
        c*peak (perturbed p t) (extend B u v x) (extend B v u y)) := by
  let z := fun j => x j+y j
  have es : (fun i => extend B u v x i + extend B v u y i) =
      extend B (u+v) (u+v) z := by
    funext i
    rcases i with ((i|i)|i) <;> simp [extend,extra,digit,z] <;> ring
  obtain ⟨i,hi,hi'⟩ := hs
  have he : (1+2*t)*peak (perturbed p t) (extend B u v x) (extend B v u y) ≤
      2*peak p x y + t*(-log t + K) + (1+2*t)*log (1+2*t) := by
    have pos : 0 ≤ 1+2*t := by positivity
    unfold peak
    rw [es,mul_max_of_nonneg _ _ pos,mul_max_of_nonneg _ _ pos]
    apply max_le
    · apply max_le
      · exact (cost p hp hn x B u v ht hx).trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) (by norm_num))
          le_rfl) le_rfl)
      · exact (cost p hp hn y B v u ht hy).trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) (by norm_num))
          le_rfl) le_rfl)
    · exact (cost p hp hn z B (u+v) (u+v) ht ⟨i,Or.inl hi,hi'⟩).trans
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
          le_rfl) le_rfl)
  have h0 : 0 ≤ (1+2*t)*log (1+2*t) := mul_nonneg (by positivity) (log_nonneg (by linarith))
  have h6 : (1+2*t)*log (1+2*t) ≤ 6*t := by
    have hh := log_le_sub_one_of_pos (by positivity : 0 < 1+2*t)
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+2*t by positivity)]
  have hcst : c*(-log t+K+6) ≤ 2*(-log t)-1 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hc' (show 0 ≤ -log t+K+6 by linarith)]
  rw [mul_sub (1+2*t),source p hp hn ht,mul_left_comm (1+2*t) c]
  linarith only [h0,mul_le_mul_of_nonneg_left he hc,mul_le_mul_of_nonneg_left h6 hc,
    mul_le_mul_of_nonneg_left hcst ht.le]

end Erdos650Three.Splice
#print axioms Erdos650Three.Splice.gain

import EntropyGap
import WidthExponent
import Constant3b

/-!
# Exact weighted duality for the sum-difference problem

Independent products give an additive family of attainable entropy deficits.
Separation in two dimensions produces a single weight at the true exponent.
Exponential normalization converts this into a mass bound, with a converse
from flat reference measures and simultaneous control of missing differences.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

section Separation

private theorem compatible (F : ℝ → ℝ → Prop)
    (add : ∀ {u v x y}, F u v → F x y → F (u+x) (v+y))
    (ok : ∀ {u v}, F u v → 0 ≤ max u v)
    {u v x y : ℝ} (p : F u v) (q : F x y) (hv : v < 0) (hx : x < 0) :
    -v / (u-v) ≤ y / (y-x) := by
  have hu := (le_max_iff.mp (ok p)).resolve_right (not_le.mpr hv)
  have hy := (le_max_iff.mp (ok q)).resolve_left (not_le.mpr hx)
  have copies {a b} (h : F a b) (n : ℕ) :
      F (((n:ℝ)+1)*a) (((n:ℝ)+1)*b) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      simpa only [Nat.cast_succ,add_mul,one_mul] using add ih h
  rw [div_le_div_iff₀ (by linarith : 0 < u-v) (by linarith : 0 < y-x)]
  by_contra! bad
  have det : 0 < x*v-u*y := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((-x*y)/(x*v-u*y))
  rw [div_lt_iff₀ det] at hm
  let M := (m:ℝ)+1
  have mp : 0 < M := by unfold M; positivity
  let n := ⌊M*u / (-x)⌋₊
  have lo : (n:ℝ) ≤ M*u / (-x) := Nat.floor_le (div_nonneg (mul_nonneg mp.le hu) (neg_nonneg.mpr hx.le))
  have high : M*u / (-x) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by linarith : 0 < -x)] at high
  rw [le_div_iff₀ (by linarith : 0 < -x)] at lo
  have left : M*u + ((n:ℝ)+1)*x < 0 := by linarith
  have right : M*v + ((n:ℝ)+1)*y < 0 := by
    by_contra! nn
    have no := mul_nonneg (neg_nonneg.mpr hx.le) nn
    have gain : -x*y < M*(x*v-u*y) := by unfold M; linarith
    linarith only [mul_le_mul_of_nonneg_right lo hy,gain,no]
  exact (not_lt.mpr (ok (add (copies p m) (copies q n)))) (max_lt left right)

theorem common_line (F : ℝ → ℝ → Prop)
    (add : ∀ {u v x y}, F u v → F x y → F (u+x) (v+y))
    (ok : ∀ {u v}, F u v → 0 ≤ max u v) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ u v, F u v → 0 ≤ t*u + (1-t)*v := by
  let S := {r : ℝ | r = 0 ∨ ∃ u v, F u v ∧ v < 0 ∧ r = -v/(u-v)}
  have zero : (0:ℝ) ∈ S := Or.inl rfl
  have upper : ∀ r ∈ S, r ≤ 1 := by
    rintro r (rfl|⟨u,v,h,hv,rfl⟩)
    · norm_num
    have := (le_max_iff.mp (ok h)).resolve_right (not_le.mpr hv)
    rw [div_le_iff₀ (by linarith : 0 < u-v)]
    linarith
  have hn : S.Nonempty := ⟨0,zero⟩
  have hb : BddAbove S := ⟨1,fun _ => upper _⟩
  have l := le_csSup hb zero
  have r := csSup_le hn upper
  refine ⟨sSup S,⟨l,r⟩,?_⟩
  intro x y h
  by_cases hy : y < 0
  · have hx := (le_max_iff.mp (ok h)).resolve_right (not_le.mpr hy)
    have w := le_csSup hb (show -y/(x-y) ∈ S from Or.inr ⟨x,y,h,hy,rfl⟩)
    rw [div_le_iff₀ (by linarith : 0 < x-y)] at w
    linarith
  by_cases hx : x < 0
  · have w : sSup S ≤ y/(y-x) := by
      apply csSup_le hn
      rintro a (rfl|⟨u,v,p,hv,rfl⟩)
      · exact div_nonneg (by linarith) (by linarith)
      exact compatible F add ok p h hv hx
    rw [le_div_iff₀ (by linarith : 0 < y-x)] at w
    linarith
  exact add_nonneg (mul_nonneg l (le_of_not_gt hx))
    (mul_nonneg (sub_nonneg.mpr r) (le_of_not_gt hy))

end Separation

section Products

variable {A : Type} [Fintype A]

private theorem atom_le (p : A → ℝ) (hn : ∀ a, 0 < p a) (x : A → ℤ) (a : A) :
    p a ≤ marginal p x (x a) := by
  unfold marginal
  have h := single_le_sum (f := fun i => if x i = x a then p i else 0)
    (s := univ) (fun i _ => by split <;> [exact (hn i).le; exact le_rfl]) (mem_univ a)
  simpa only [if_true] using h

variable {B : Type} [Fintype B]

private theorem avg_pair (p : A → ℝ) (q : B → ℝ) (f : A → ℝ) (g : B → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    (∑ i : A × B, p i.1 * q i.2 * (f i.1 + g i.2)) =
      (∑ i, p i * f i) + ∑ i, q i * g i := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j, (p i * f i * q j + p i * (q j * g j)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp
      ring
    _ = _ := by simp only [sum_add_distrib,← mul_sum,hp,hq,mul_one,← sum_mul,one_mul]

private theorem info_pair (p : A → ℝ) (hp : ∑ a, p a = 1) (hn : ∀ a, 0 < p a)
    (q : B → ℝ) (hq : ∑ a, q a = 1) (hm : ∀ a, 0 < q a)
    (x : A → ℤ) (y : B → ℤ) (b : ℤ) :
    information (fun i : A × B => p i.1 * q i.2) (fun i => x i.1 + b*y i.2) ≤
      information p x + information q y := by
  unfold information
  rw [← avg_pair p q _ _ hp hq]
  apply sum_le_sum
  rintro ⟨i,j⟩ _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hn i).le (hm j).le)
  unfold surprise
  rw [← neg_add,← log_mul ((hn i).trans_le (atom_le p hn x i)).ne'
    ((hm j).trans_le (atom_le q hm y j)).ne']
  apply neg_le_neg
  apply log_le_log (mul_pos ((hn i).trans_le (atom_le p hn x i))
    ((hm j).trans_le (atom_le q hm y j)))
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
      split <;> first | exact (mul_pos (hn u) (hm v)).le | exact le_rfl
  · rw [if_neg e,zero_mul]
    split <;> first | exact (mul_pos (hn u) (hm v)).le | exact le_rfl

private def feasible (u v : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → ℝ) (x y : I → ℤ),
    (∑ i, p i = 1) ∧ (∀ i, 0 < p i) ∧ Function.Injective (fun i => x i-y i) ∧
    (information p x + information p y)/2 - kitExponent * sourceEntropy p ≤ u ∧
    information p (fun i => x i+y i) - kitExponent * sourceEntropy p ≤ v

private theorem combine {u v r s : ℝ} (h : feasible u v) (g : feasible r s) :
    feasible (u+r) (v+s) := by
  classical
  obtain ⟨I,tI,nI,p,x,y,hp,hn,hi,ha,hb⟩ := h
  obtain ⟨J,tJ,nJ,q,z,w,hq,hm,hj,hc,hd⟩ := g
  let d := fun i => x i - y i
  let e := fun j => z j - w j
  let D := univ.image d
  have ne : D.Nonempty := univ_nonempty.image _
  let b := D.max' ne - D.min' ne + 1
  have bound (i j : I) : d i < d j + b := by
    have := le_max' D _ (mem_image_of_mem d (mem_univ i))
    have := min'_le D _ (mem_image_of_mem d (mem_univ j))
    unfold b
    omega
  let Q := fun i : I × J => p i.1 * q i.2
  let X := fun i : I × J => x i.1 + b*z i.2
  let Y := fun i : I × J => y i.1 + b*w i.2
  have src : sourceEntropy Q = sourceEntropy p + sourceEntropy q := by
    unfold sourceEntropy Q
    rw [← avg_pair p q (fun i => -log (p i)) (fun i => -log (q i)) hp hq]
    exact sum_congr rfl fun i _ => by rw [log_mul (hn _).ne' (hm _).ne',neg_add]
  refine ⟨I × J,inferInstance,inferInstance,Q,X,Y,?_,fun i => mul_pos (hn _) (hm _),?_,?_,?_⟩
  · simp only [Q,Fintype.sum_prod_type,← mul_sum,hp,hq,mul_one]
  · rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have he : d i + b*e j = d k + b*e l := by
      dsimp [X,Y] at eq
      unfold d e
      linear_combination eq
    have hb' : 0 ≤ b := by have := bound i i; omega
    have h₂ : e j = e l := by
      rcases lt_trichotomy (e j) (e l) with h'|h'|h'
      · have := mul_le_mul_of_nonneg_left (show e j + 1 ≤ e l by omega) hb'
        rw [mul_add,mul_one] at this
        have := bound i k
        omega
      · exact h'
      · have := mul_le_mul_of_nonneg_left (show e l + 1 ≤ e j by omega) hb'
        rw [mul_add,mul_one] at this
        have := bound k i
        omega
    rw [h₂] at he
    exact Prod.ext (hi (add_right_cancel he)) (hj h₂)
  · rw [src]
    have ex : information Q X ≤ information p x + information q z :=
      info_pair p hp hn q hq hm x z b
    have ey : information Q Y ≤ information p y + information q w :=
      info_pair p hp hn q hq hm y w b
    linarith only [ha,hc,ex,ey]
  · rw [src,show (fun i => X i + Y i) =
        (fun i : I × J => (x i.1 + y i.1) + b*(z i.2 + w i.2)) by
          funext i; dsimp [X,Y]; ring]
    unfold Q
    linarith only [hb,hd,info_pair p hp hn q hq hm (fun i => x i+y i) (fun j => z j+w j) b]

def SupportsAt (b t : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (p : I → ℝ) (x y : I → ℤ),
    (∑ i, p i = 1) → (∀ i, 0 < p i) → Function.Injective (fun i => x i-y i) →
    b * sourceEntropy p ≤ t * ((information p x + information p y)/2) +
      (1-t) * information p (fun i => x i+y i)

abbrev Supports := SupportsAt kitExponent

theorem universal_weight : ∃ t ∈ Set.Icc (0:ℝ) 1, Supports t := by
  classical
  have ok : ∀ {u v}, feasible u v → 0 ≤ max u v := by
    rintro u v ⟨I,tI,nI,p,x,y,hp,hn,hi,ha,hb⟩
    rcases le_max_iff.mp (balanced_entropy p x y hp hn hi) with h|h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  obtain ⟨t,ht,line⟩ := common_line feasible combine ok
  refine ⟨t,ht,?_⟩
  intro I tI nI p x y hp hn hi
  have h := line _ _ ⟨I,tI,nI,p,x,y,hp,hn,hi,le_rfl,le_rfl⟩
  linarith

end Products

section Duality

variable {I : Type} [Fintype I]

/-- A subprobability on every finite subset of the integers. -/
def Budget (a : ℤ → ℝ) : Prop :=
  ∀ S : Finset ℤ, ∑ z ∈ S, a z ≤ 1

theorem marginal_budget (p : I → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    (x : I → ℤ) : Budget (marginal p x) := by
  intro S
  unfold marginal
  rw [sum_comm,← hp]
  apply sum_le_sum
  intro i _
  rw [sum_ite_eq]
  split <;> first | exact le_rfl | exact (hn i).le

private theorem atom_pos (p : I → ℝ) (hn : ∀ i, 0 < p i) (x : I → ℤ) (i : I) :
    0 < marginal p x (x i) := by
  unfold marginal
  exact sum_pos' (fun j _ => by split <;> first | exact (hn j).le | exact le_rfl)
    ⟨i,mem_univ _,by simpa using hn i⟩

private theorem cross (p : I → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    (x : I → ℤ) (a : ℤ → ℝ) (ha : Budget a) (pa : ∀ i, 0 < a (x i)) :
    information p x ≤ ∑ i, p i * -log (a (x i)) := by
  let m := marginal p x
  let f := fun z => a z / m z
  have eq : ∑ i, p i * f (x i) = ∑ z ∈ univ.image x, a z := by
    calc
      _ = ∑ z ∈ univ.image x, (m z * f z) := by
        unfold m marginal
        simp only [sum_mul,ite_mul,zero_mul]
        rw [sum_comm (s := univ.image x)]
        apply sum_congr rfl
        intro i _
        rw [sum_ite_eq _ _ (fun z => p i * f z),if_pos (mem_image_of_mem x (mem_univ i))]
      _ = _ := by
        apply sum_congr rfl
        intro z hz
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        exact mul_div_cancel₀ _ (atom_pos p hn x i).ne'
  have t : ∑ i, (p i * f (x i) - p i) ≤ 0 := by
    rw [sum_sub_distrib,eq,hp]
    exact sub_nonpos.mpr (ha _)
  apply le_trans _ (add_le_of_nonpos_right t)
  unfold information
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hm : 0 < m (x i) := atom_pos p hn x i
  have h := log_le_sub_one_of_pos (div_pos (pa i) hm)
  rw [log_div (pa _).ne' hm.ne'] at h
  change p i * -log (m (x i)) ≤ p i * -log (a (x i)) + (p i * (a (x i) / m (x i)) - p i)
  linarith only [mul_le_mul_of_nonneg_left h (hn i).le]

noncomputable def price (t : ℝ) (a d s : ℤ → ℝ) (u v : ℤ) : ℝ :=
  t * ((log (a u) + log (d v))/2) + (1-t)*log (s (u+v))

noncomputable def mass (b t : ℝ) (a d s : ℤ → ℝ) (u v : ℤ) : ℝ :=
  exp (price t a d s u v / b)

def PartitionBound (b t : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (x y : J → ℤ),
    Function.Injective (fun i => x i-y i) →
    ∀ a d s : ℤ → ℝ, Budget a → Budget d → Budget s →
    (∀ i, 0 < a (x i)) → (∀ i, 0 < d (y i)) → (∀ i, 0 < s (x i+y i)) →
    ∑ i, mass b t a d s (x i) (y i) ≤ 1

private theorem priced (p : I → ℝ) (x y : I → ℤ) (a d s : ℤ → ℝ) (t : ℝ) :
    ∑ i, p i * price t a d s (x i) (y i) =
      -(t * (((∑ i, p i * -log (a (x i))) + ∑ i, p i * -log (d (y i))) / 2)
        + (1-t) * ∑ i, p i * -log (s (x i + y i))) := by
  rw [← sum_add_distrib,div_eq_mul_inv,sum_mul,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold price
  ring

theorem partition_of_support {t b c : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : SupportsAt c t) (hb : 0 < b) (hle : b ≤ c) : PartitionBound b t := by
  intro J tJ nJ x y hi a d s ha hd hs pa pd ps
  let w := fun i => mass b t a d s (x i) (y i)
  let W := ∑ i, w i
  have hw (i : J) : 0 < w i := exp_pos _
  have hW : 0 < W := sum_pos (fun i _ => hw i) univ_nonempty
  let p := fun i => w i / W
  have hp : ∑ i, p i = 1 := by
    simp only [p,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hW.ne'
  have hn (i : J) : 0 < p i := div_pos (hw _) hW
  have h0 : 0 ≤ sourceEntropy p := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (hn i).le (neg_nonneg.mpr (log_nonpos (hn i).le
      ((single_le_sum (f := p) (fun j _ => (hn j).le) (mem_univ i)).trans hp.le)))
  have e : b * sourceEntropy p + (∑ i, p i * price t a d s (x i) (y i)) ≤ 0 := by
    rw [priced]
    have hx := cross p hp hn x a ha pa
    have hy := cross p hp hn y d hd pd
    have hz := cross p hp hn (fun i => x i+y i) s hs ps
    linarith only [h p x y hp hn hi,mul_le_mul_of_nonneg_right hle h0,
      mul_le_mul_of_nonneg_left hx ht.1,mul_le_mul_of_nonneg_left hy ht.1,
      mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2)]
  have eq : b * sourceEntropy p + (∑ i, p i * price t a d s (x i) (y i)) =
      (∑ i, p i) * (b * log W) := by
    unfold sourceEntropy
    rw [mul_sum,← sum_add_distrib,sum_mul]
    apply sum_congr rfl
    intro i _
    have es : log (p i) = price t a d s (x i) (y i)/b - log W := by
      unfold p
      rw [log_div (hw _).ne' hW.ne']
      simp only [w,mass,log_exp]
    rw [es]
    field_simp
    ring
  rw [eq,hp,one_mul] at e
  by_contra! bad
  exact (mul_pos hb (log_pos (show 1 < W from bad))).not_ge e

private noncomputable def flat (T : Finset ℤ) (r : ℕ) (z : ℤ) : ℝ :=
  if z ∈ T then (r : ℝ)⁻¹ else 0

private theorem flat_budget {r : ℕ} (hr : 0 < (r : ℝ)) (T : Finset ℤ)
    (ht : T.card ≤ r) : Budget (flat T r) := by
  intro S
  unfold flat
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_inv_le_iff₀ hr,one_mul]
  exact_mod_cast (card_le_card (show S.filter (· ∈ T) ⊆ T from
    fun _ hz => (mem_filter.mp hz).2)).trans ht

theorem projection_of_partition {b t : ℝ} (hb : 0 < b) (h : PartitionBound b t) :
    ProjectionBound b := by
  intro G r hm hx hy hs
  let D := differences G
  have ne : D.Nonempty := card_pos.mp (by omega : 0 < (differences G).card)
  have : Nonempty D := ⟨⟨_,ne.choose_spec⟩⟩
  have sel (i : D) : ∃ z ∈ G, z.1-z.2 = (i:ℤ) := mem_image.mp i.property
  choose f hf he using sel
  have hr : 0 < (r:ℝ) := by
    have : G.Nonempty := Finset.Nonempty.of_image ne
    exact_mod_cast (card_pos.mpr (this.image Prod.fst)).trans_le hx
  have eq (z : ℤ × ℤ → ℤ) (i : D) :
      flat (G.image z) r (z (f i)) = (r:ℝ)⁻¹ := if_pos (mem_image_of_mem z (hf i))
  have pos (z : ℤ × ℤ → ℤ) (i : D) : 0 < flat (G.image z) r (z (f i)) := by
    rw [eq]; exact inv_pos.mpr hr
  let s := fun z : ℤ × ℤ => z.1+z.2
  have inj : Function.Injective (fun i => (f i).1-(f i).2) := by
    intro i j e
    exact Subtype.ext ((he i).symm.trans (e.trans (he j)))
  have e := h (fun i => (f i).1) (fun i => (f i).2) inj _ _ _
    (flat_budget hr _ hx) (flat_budget hr _ hy) (flat_budget hr _ hs)
    (pos Prod.fst) (pos Prod.snd) (pos s)
  have w (i : D) : mass b t (flat (G.image Prod.fst) r) (flat (G.image Prod.snd) r)
      (flat (G.image s) r) (f i).1 (f i).2 = exp (-log r/b) := by
    unfold mass price
    rw [eq Prod.fst,eq Prod.snd,show flat (G.image s) r ((f i).1+(f i).2) = _ from eq s i,
      log_inv]
    congr 2
    ring
  change (∑ i : D, mass b t _ _ (flat (G.image s) r) (f i).1 (f i).2) ≤ 1 at e
  simp only [w,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at e
  have hd : 1 < (D.card:ℝ) := by exact_mod_cast (show 1 < D.card from hm)
  have l := log_le_log (mul_pos (zero_lt_one.trans hd) (exp_pos _)) e
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_one] at l
  apply (le_div_iff₀ (log_pos hd)).mpr
  have z : log D.card ≤ log r / b := by rw [neg_div] at l; linarith
  rw [le_div_iff₀ hb] at z
  rwa [mul_comm]

theorem partition_iff {b : ℝ} (hb : 0 < b) :
    (∃ t ∈ Set.Icc (0:ℝ) 1, PartitionBound b t) ↔ b ≤ kitExponent := by
  constructor
  · rintro ⟨_,_,h⟩
    exact projection_le (projection_of_partition hb h)
  · intro h
    obtain ⟨t,ht,hs⟩ := universal_weight
    exact ⟨t,ht,partition_of_support ht hs hb h⟩

theorem partition_iff_width {b : ℝ} (hb : 0 < b) (w : ℕ → ℝ)
    (hw : ∀ m, w m ∈ Set.Ico (3:ℝ) 4) :
    (∃ t ∈ Set.Icc (0:ℝ) 1, PartitionBound b t) ↔
      ∀ m : ℕ, 2 ≤ m → b ≤ log (widthRank (w m) m) / log ((2*m-1 : ℕ) : ℝ) := by
  rw [partition_iff hb,← projection_iff,projection_iff_width_matching w hw]

theorem partition_iff_c3b {c : ℝ} (hc : 0 < c) :
    (∃ t ∈ Set.Icc (0:ℝ) 1, PartitionBound (1/c) t) ↔ Constant3b.C3b ≤ c := by
  have hk : 0 < kitExponent := by linarith [kitExponent_ge]
  rw [partition_iff (one_div_pos.mpr hc),Constant3b.sharp_exponent,
    div_le_iff₀ hc,div_le_iff₀ hk,mul_comm]

end Duality

section Stability

variable {I J : Type} [Fintype I] [Fintype J]

private theorem gibbs_lower (p : I → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    (f : I → ℝ) :
    exp (sourceEntropy p + ∑ i, p i * f i) ≤ ∑ i, exp (f i) := by
  let L := sourceEntropy p + ∑ i, p i * f i
  have el : 0 < exp L := exp_pos _
  have e (i : I) : p i * (f i - log (p i) - L) ≤ exp (f i) / exp L - p i := by
    have h := log_le_sub_one_of_pos (div_pos (exp_pos (f i)) (mul_pos (hn i) el))
    rw [log_div (exp_pos _).ne' (mul_pos (hn _ ) el).ne',log_mul (hn i).ne' el.ne',
      log_exp,log_exp,← sub_sub] at h
    apply (mul_le_mul_of_nonneg_left h (hn i).le).trans
    have := hn i
    field_simp
    exact le_rfl
  have z := sum_le_sum (s := univ) fun i _ => e i
  have zero : ∑ i, p i * (f i - log (p i) - L) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
    unfold L sourceEntropy
    simp only [mul_neg,sum_neg_distrib]
    ring
  rw [zero,sum_sub_distrib,hp] at z
  simp only [div_eq_mul_inv,← sum_mul] at z
  rw [← div_eq_mul_inv,sub_nonneg,le_div_iff₀ el,one_mul] at z
  exact z

noncomputable def weightedDeficit (b t : ℝ) (p : I → ℝ) (x y : I → ℤ) : ℝ :=
  t * ((information p x + information p y)/2) +
    (1-t) * information p (fun i => x i+y i) - b * sourceEntropy p

private theorem price_eq (p : I → ℝ) (x y : I → ℤ) (t : ℝ) {b : ℝ} (hb : 0 < b) :
    -weightedDeficit b t p x y / b = sourceEntropy p +
      ∑ i, p i * (price t (marginal p x) (marginal p y)
        (marginal p (fun i => x i+y i)) (x i) (y i) / b) := by
  have eq : (∑ i, p i * (price t (marginal p x) (marginal p y)
        (marginal p (fun i => x i+y i)) (x i) (y i) / b)) =
      -(t * ((information p x + information p y)/2) +
        (1-t)*information p (fun i => x i+y i)) / b := by
    simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
    rw [priced]
    simp only [div_eq_mul_inv,← mul_assoc]
    rfl
  rw [eq]
  unfold weightedDeficit
  field_simp
  ring

/-- The weight is held fixed in both directions, even away from the optimal exponent. -/
theorem partition_iff_support {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    PartitionBound b t ↔ SupportsAt b t := by
  refine ⟨?_,fun h => partition_of_support ht h hb le_rfl⟩
  intro h K tK nK p x y hp hn hi
  let s := fun i => x i+y i
  let f := fun i => price t (marginal p x) (marginal p y) (marginal p s) (x i) (y i) / b
  have bound := h x y hi _ _ _ (marginal_budget p hp hn x) (marginal_budget p hp hn y)
    (marginal_budget p hp hn s) (atom_pos p hn x) (atom_pos p hn y) (atom_pos p hn s)
  have q := (gibbs_lower p hp hn f).trans bound
  have e := exp_le_one_iff.mp q
  have eq : -weightedDeficit b t p x y / b ≤ 0 := (price_eq p x y t hb).le.trans e
  rw [div_le_iff₀ hb,zero_mul] at eq
  exact sub_nonneg.mp (neg_nonpos.mp eq)

private theorem affinity (p : I → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    (f : I → ℝ) {L : ℝ} (hl : L ≤ sourceEntropy p + ∑ i, p i * f i) :
    exp L ≤ ∑ i, √(exp L * p i) * √(exp (f i)) := by
  let g := fun i => (L + log (p i) + f i)/2
  have e (i : I) : √(exp L * p i) * √(exp (f i)) = exp (g i) := by
    rw [← Real.sqrt_mul (mul_pos (exp_pos _) (hn i)).le]
    have eq : exp (g i) ^ 2 = exp L * p i * exp (f i) := by
      rw [← exp_nat_mul]
      norm_num
      rw [show 2 * g i = L + log (p i) + f i by unfold g; ring,
        exp_add,exp_add,exp_log (hn i)]
    rw [← eq,Real.sqrt_sq (exp_pos _).le]
  simp only [e]
  apply le_trans _ (gibbs_lower p hp hn g)
  apply exp_le_exp.mpr
  have eq : 2 * (∑ i, p i * g i) =
      L - sourceEntropy p + ∑ i, p i * f i := by
    calc
      _ = ∑ i, (p i * L - p i * -log (p i) + p i * f i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold g
        ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← sum_mul,hp,one_mul]; rfl
  linarith

private theorem joint (p : I → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    (f : I → ℝ) {L z : ℝ} (hl : L ≤ sourceEntropy p + ∑ i, p i * f i)
    (bound : (∑ i, exp (f i)) + z ≤ 1) :
    (∑ i, (√(exp L * p i) - √(exp (f i)))^2) + z ≤ 1 - exp L := by
  have e : (∑ i, (√(exp L * p i) - √(exp (f i)))^2) =
      exp L - 2 * (∑ i, √(exp L * p i) * √(exp (f i))) + ∑ i, exp (f i) := by
    calc
      _ = ∑ i, (exp L * p i - 2 * (√(exp L * p i) * √(exp (f i))) + exp (f i)) := by
        apply sum_congr rfl
        intro i _
        rw [sub_sq,Real.sq_sqrt (mul_pos (exp_pos _) (hn i)).le,Real.sq_sqrt (exp_pos _).le,
          mul_assoc]
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hp,mul_one]
  rw [e]
  linarith only [affinity p hp hn f hl,bound]

noncomputable def predicted (b t : ℝ) (p : I → ℝ) (x y : I → ℤ) (u v : ℤ) : ℝ :=
  mass b t (marginal p x) (marginal p y) (marginal p (fun i => x i+y i)) u v

/-- One budget controls replacement gains, missing mass and the squared distance on the support. -/
theorem replacement_stability {b t : ℝ} (hb : 0 < b)
    (h : PartitionBound b t) [Nonempty I]
    (p : I → ℝ) (x y : I → ℤ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    (hi : Function.Injective (fun i => x i-y i))
    (r l : I → ℤ) (same : ∀ i, r i-l i = x i-y i)
    (pr : ∀ i, 0 < marginal p x (r i)) (pl : ∀ i, 0 < marginal p y (l i))
    (pc : ∀ i, 0 < marginal p (fun k => x k+y k) (r i+l i))
    (u v : J → ℤ) (hj : Function.Injective (fun j => u j-v j))
    (miss : ∀ i j, x i-y i ≠ u j-v j)
    (px : ∀ j, 0 < marginal p x (u j)) (py : ∀ j, 0 < marginal p y (v j))
    (ps : ∀ j, 0 < marginal p (fun i => x i+y i) (u j+v j)) :
    (∑ i, (√(exp (-weightedDeficit b t p x y / b) * p i) -
        √(predicted b t p x y (x i) (y i)))^2) +
      ((∑ i, (predicted b t p x y (r i) (l i) - predicted b t p x y (x i) (y i))) +
       ∑ j, predicted b t p x y (u j) (v j)) ≤
      1 - exp (-weightedDeficit b t p x y / b) := by
  let a := marginal p x
  let d := marginal p y
  let s := marginal p (fun i => x i+y i)
  let X := Sum.elim r u
  let Y := Sum.elim l v
  have inj : Function.Injective (fun i => X i-Y i) := by
    rintro (i|j) (k|l) e
    · exact congrArg Sum.inl (hi ((same i).symm.trans (e.trans (same k))))
    · exact (miss i l ((same i).symm.trans e)).elim
    · exact (miss k j ((same k).symm.trans e.symm)).elim
    · exact congrArg Sum.inr (hj e)
  have bound := h X Y inj a d s (marginal_budget p hp hn x) (marginal_budget p hp hn y)
    (marginal_budget p hp hn _)
    (by rintro (i|j); exact pr i; exact px j)
    (by rintro (i|j); exact pl i; exact py j)
    (by rintro (i|j); exact pc i; exact ps j)
  rw [Fintype.sum_sum_type] at bound
  let f := fun i => price t a d s (x i) (y i) / b
  change (∑ i, predicted b t p x y (r i) (l i)) + (∑ j, predicted b t p x y (u j) (v j)) ≤ 1 at bound
  apply joint p hp hn f
  case bound =>
    change (∑ i, predicted b t p x y (x i) (y i)) + _ ≤ 1
    rw [sum_sub_distrib]
    linarith only [bound]
  exact (price_eq p x y t hb).le

/-- One budget controls the missing mass and the squared distance on the support. -/
theorem joint_stability {b t : ℝ} (hb : 0 < b)
    (h : PartitionBound b t) [Nonempty I]
    (p : I → ℝ) (x y : I → ℤ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < p i)
    (hi : Function.Injective (fun i => x i-y i))
    (u v : J → ℤ) (hj : Function.Injective (fun j => u j-v j))
    (miss : ∀ i j, x i-y i ≠ u j-v j)
    (px : ∀ j, 0 < marginal p x (u j)) (py : ∀ j, 0 < marginal p y (v j))
    (ps : ∀ j, 0 < marginal p (fun i => x i+y i) (u j+v j)) :
    (∑ i, (√(exp (-weightedDeficit b t p x y / b) * p i) -
        √(predicted b t p x y (x i) (y i)))^2) +
      (∑ j, predicted b t p x y (u j) (v j)) ≤
      1 - exp (-weightedDeficit b t p x y / b) := by
  have h' := replacement_stability hb h p x y hp hn hi x y (fun _ => rfl)
    (atom_pos p hn x) (atom_pos p hn y) (atom_pos p hn (fun i => x i+y i))
    u v hj miss px py ps
  simpa only [sub_self,sum_const_zero,zero_add] using h'

end Stability

end Erdos650Three
#print axioms Erdos650Three.common_line
#print axioms Erdos650Three.universal_weight
#print axioms Erdos650Three.partition_of_support
#print axioms Erdos650Three.projection_of_partition
#print axioms Erdos650Three.partition_iff
#print axioms Erdos650Three.partition_iff_width
#print axioms Erdos650Three.partition_iff_c3b
#print axioms Erdos650Three.joint_stability
#print axioms Erdos650Three.replacement_stability
#print axioms Erdos650Three.partition_iff_support

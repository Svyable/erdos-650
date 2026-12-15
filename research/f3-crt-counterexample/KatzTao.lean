import LowerDirections
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Katz–Tao arithmetic projections

We prove the three-projection estimate of Katz and Tao, *A new bound on
partial sum-sets and difference-sets, and applications to the Kakeya conjecture*,
arXiv:math/9906097, Theorem 1.1 (4). The encoding is their §3. For the length-three case of their
Lemma 2.1 we use reciprocal fiber weights and Cauchy–Schwarz directly, avoiding
a tensor-power limit. The final statement discharges the exact open premise in
`LowerDirections`.
-/
set_option autoImplicit false
namespace Erdos650Three.Lower.KT
open Finset

section Counts
variable {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

def pairs (X : Finset α) (f : α → β) : Finset (α × α) :=
  (X ×ˢ X).filter fun e => f e.1 = f e.2

lemma mem_pairs {X : Finset α} {f : α → β} {e : α × α} :
    e ∈ pairs X f ↔ (e.1 ∈ X ∧ e.2 ∈ X) ∧ f e.1 = f e.2 := by
  simp only [pairs, mem_filter, mem_product]

omit [DecidableEq γ] in
private lemma join_count (U : Finset α) (V : Finset γ) (f : α → β) (g : γ → β)
    (B : Finset β) (hf : ∀ a ∈ U, f a ∈ B) :
    ((U ×ˢ V).filter fun e => f e.1 = g e.2).card =
      ∑ b ∈ B, (U.filter fun a => f a = b).card * (V.filter fun c => g c = b).card := by
  let P := (U ×ˢ V).filter fun e => f e.1 = g e.2
  have hm : Set.MapsTo (fun e : α × γ => f e.1) (↑P) (↑B) :=
    fun _ he => hf _ (mem_product.mp (mem_filter.mp he).1).1
  refine (card_eq_sum_card_fiberwise hm).trans (sum_congr rfl fun b _ => ?_)
  rw [← card_product]
  apply congrArg Finset.card
  ext e
  simp only [P, mem_product, mem_filter]
  constructor
  · rintro ⟨⟨⟨u,v⟩,e⟩,w⟩
    exact ⟨⟨u,w⟩,v,e.symm.trans w⟩
  · rintro ⟨⟨u,w⟩,v,z⟩
    exact ⟨⟨⟨u,v⟩,w.trans z.symm⟩,w⟩

theorem pairs_bound (X : Finset α) (f : α → β) :
    X.card ^ 2 ≤ (X.image f).card * (pairs X f).card := by
  let n := fun b => (X.filter fun a => f a = b).card
  have hp : (pairs X f).card = ∑ b ∈ X.image f, n b ^ 2 := by
    simpa only [n, sq, pairs] using join_count X X f f (X.image f) (fun _ => mem_image_of_mem _)
  rw [hp]
  have h := sum_mul_sq_le_sq_mul_sq (X.image f) (fun _ => (1 : ℕ)) n
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, n,
    ← card_eq_sum_card_image] using h

private noncomputable def wt (X : Finset α) (f : α → β) (x : α) : ℝ :=
  (X.filter fun a => f a = f x).card

private lemma wt_pos {X : Finset α} (f : α → β) {x : α} (hx : x ∈ X) :
    0 < wt X f x := by
  unfold wt
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

private lemma reciprocal (X : Finset α) (f : α → β) :
    (∑ x ∈ X, (wt X f x)⁻¹) = (X.image f).card := by
  have h : Set.MapsTo f (↑X) (↑(X.image f)) := fun _ => mem_image_of_mem _
  rw [← sum_fiberwise_of_maps_to h]
  have hc : (∑ _ ∈ X.image f, (1 : ℝ)) = (X.image f).card := by simp
  refine Eq.trans (sum_congr rfl ?_) hc
  intro b hb
  let U := X.filter fun a => f a = b
  have hu : 0 < (U.card : ℝ) := by
    obtain ⟨a,ha,he⟩ := mem_image.mp hb
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩⟩)
  calc
    _ = ∑ _ ∈ U, (U.card : ℝ)⁻¹ := by
      refine sum_congr rfl fun x hx => ?_
      simp only [wt, (mem_filter.mp hx).2, U]
    _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hu.ne']

private lemma ends (X : Finset α) (f : α → β) (h : α → δ) :
    (X.card : ℝ)^4 ≤
      (X.image f).card * (X.image h).card *
        (∑ x ∈ X, Real.sqrt (wt X f x * wt X h x))^2 := by
  let u (x : α) := Real.sqrt (wt X f x * wt X h x)
  have he (x : α) (hx : x ∈ X) : (u x)^2 = wt X f x * wt X h x :=
    Real.sq_sqrt (mul_pos (wt_pos f hx) (wt_pos h hx)).le
  have hi := sum_sq_le_sum_mul_sum_of_sq_le_mul X (r := fun x => (u x)⁻¹)
    (f := fun x => (wt X f x)⁻¹) (g := fun x => (wt X h x)⁻¹)
    (fun _ hx => (inv_pos.mpr (wt_pos f hx)).le)
    (fun _ hx => (inv_pos.mpr (wt_pos h hx)).le)
    (by intro x hx; rw [inv_pow, he x hx, mul_inv])
  rw [reciprocal,reciprocal] at hi
  have hu (x : α) (hx : x ∈ X) : 0 < u x :=
    Real.sqrt_pos.mpr (mul_pos (wt_pos f hx) (wt_pos h hx))
  have hj := sum_sq_le_sum_mul_sum_of_sq_le_mul X (r := fun _ => (1 : ℝ))
    (f := fun x => (u x)⁻¹) (g := u) (fun _ hx => (inv_pos.mpr (hu _ hx)).le)
    (fun _ hx => (hu _ hx).le)
    (by intro x hx; rw [inv_mul_cancel₀ (hu _ hx).ne',one_pow])
  simp only [sum_const, nsmul_eq_mul, mul_one] at hj
  have hk := pow_le_pow_left₀ (sq_nonneg _) hj 2
  rw [← pow_mul, mul_pow] at hk
  exact hk.trans (mul_le_mul_of_nonneg_right hi (sq_nonneg _))

variable [DecidableEq α]

private lemma end_count (X : Finset α) (f : α → β) (g : α → γ) (c : γ) :
    (((pairs X f).filter fun p => g p.2 = c).card : ℝ) =
      ∑ x ∈ X with g x = c, wt X f x := by
  let U := (pairs X f).filter fun p => g p.2 = c
  have h : Set.MapsTo (fun p : α × α => p.2) (↑U) (↑(X.filter fun x => g x = c) : Set α) := by
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_pairs.mp hp).1.2,hc⟩
  rw [card_eq_sum_card_fiberwise h, Nat.cast_sum]
  refine sum_congr rfl fun x hx => ?_
  have e : (U.filter fun p => p.2 = x) = (X.filter fun y => f y = f x) ×ˢ {x} := by
    ext ⟨a,b⟩
    simp only [U, mem_filter, mem_pairs, mem_product, mem_singleton]
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    constructor
    · rintro ⟨⟨⟨⟨ha,_⟩,he⟩,_⟩,rfl⟩
      exact ⟨⟨ha,he⟩,rfl⟩
    · rintro ⟨⟨ha,he⟩,rfl⟩
      exact ⟨⟨⟨⟨ha,hx⟩,he⟩,hc⟩,rfl⟩
  simp only [e, card_product, card_singleton, mul_one, wt]

/-- The right edge is stored in reverse order. -/
def paths (X : Finset α) (f : α → β) (g : α → γ) (h : α → δ) :=
  (pairs X f ×ˢ pairs X h).filter fun e => g e.1.2 = g e.2.2

theorem paths_bound (X : Finset α) (f : α → β) (g : α → γ) (h : α → δ) :
    X.card ^ 4 ≤ (X.image f).card * (X.image h).card *
      ((X.image g).card * (paths X f g h).card) := by
  let Y := X.image g
  let w (x : α) := Real.sqrt (wt X f x * wt X h x)
  let s (c : γ) := ∑ x ∈ X with g x = c, w x
  have hg : Set.MapsTo g (↑X) (↑Y) := fun _ => mem_image_of_mem _
  have hj : (paths X f g h).card =
      ∑ c ∈ Y, ((pairs X f).filter fun p => g p.2 = c).card *
        ((pairs X h).filter fun p => g p.2 = c).card :=
    join_count (pairs X f) (pairs X h) (fun p => g p.2) (fun p => g p.2) Y
      (fun p hp => hg (mem_pairs.mp hp).1.2)
  have hs : (∑ c ∈ Y, (s c)^2) ≤ ((paths X f g h).card : ℝ) := by
    rw [hj,Nat.cast_sum]
    refine sum_le_sum fun c _ => ?_
    rw [Nat.cast_mul, end_count, end_count]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x hx => (wt_pos f (mem_filter.mp hx).1).le)
      (fun x hx => (wt_pos h (mem_filter.mp hx).1).le) ?_
    intro x hx
    exact (Real.sq_sqrt (mul_pos (wt_pos f (mem_filter.mp hx).1)
      (wt_pos h (mem_filter.mp hx).1)).le).le
  have hc := sum_mul_sq_le_sq_mul_sq Y (fun _ => (1 : ℝ)) s
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  have hd : (∑ c ∈ Y, s c) = ∑ x ∈ X, w x := sum_fiberwise_of_maps_to hg w
  rw [hd] at hc
  have hlast := hc.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  have hm := (ends X f h).trans (mul_le_mul_of_nonneg_left hlast (by positivity))
  exact_mod_cast hm

end Counts

abbrev Edge := ℤ × ℤ
abbrev Vertex := Edge × Edge
abbrev Chain := (Vertex × Vertex) × (Vertex × Vertex)

def F (v : Vertex) := (v.1.1 + v.1.2, v.2.1 + v.2.2)
def J (v : Vertex) := (v.1.2, v.2.2)
def H (v : Vertex) := (v.1.1 + v.1.2, v.2.2)

def encode (p : Chain) := (p.1.1, p.2.2.1.1, p.2.1.1.2)

private lemma decode {G : Finset Edge} {p : Chain}
    (hp : p ∈ paths (pairs G Prod.fst) F J H) :
    p.2.1.2.1 - p.2.1.2.2 = p.2.2.1.1 - p.2.1.1.2 + p.1.1.1.2 - p.1.1.2.2 := by
  simp only [paths,mem_filter,mem_product,mem_pairs,F,J,H,Prod.mk.injEq] at hp
  omega

private lemma encode_inj (G : Finset Edge)
    (hinj : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (↑G)) :
    Set.InjOn encode (↑(paths (pairs G Prod.fst) F J H)) := by
  intro p hp q hq he
  have d : p.2.1.2 = q.2.1.2 := by
    apply hinj
    · exact (mem_pairs.mp (mem_pairs.mp
        (mem_product.mp (mem_filter.mp hp).1).2).1.1).1.2
    · exact (mem_pairs.mp (mem_pairs.mp
        (mem_product.mp (mem_filter.mp hq).1).2).1.1).1.2
    have := congrArg (fun z : Vertex × ℤ × ℤ => z.2.1 - z.2.2 + z.1.1.2 - z.1.2.2) he
    exact (decode hp).trans (this.trans (decode hq).symm)
  change p ∈ paths (pairs G Prod.fst) F J H at hp
  change q ∈ paths (pairs G Prod.fst) F J H at hq
  simp only [paths,mem_filter,mem_product,mem_pairs,F,J,H,Prod.mk.injEq] at hp hq
  simp only [encode,Prod.mk.injEq] at he
  have he' := Prod.ext_iff.mp he.1
  have h1 := Prod.ext_iff.mp he'.1
  have h2 := Prod.ext_iff.mp he'.2
  have h3 := Prod.ext_iff.mp d
  simp only [Prod.ext_iff]
  omega

private lemma finish {m v B : ℕ} (hv : m^2 ≤ B*v)
    (hs : v^4 ≤ B^2*B^2*(B^2*(v*(B*B)))) : m^6 ≤ B^11 := by
  have h : v^3 ≤ B^8 := by
    by_cases h0 : v = 0
    · simp [h0]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h0)
    calc
      v * v^3 = v^4 := by ring
      _ ≤ _ := hs
      _ = v * B^8 := by ring
  calc
    m^6 = (m^2)^3 := by ring
    _ ≤ (B*v)^3 := Nat.pow_le_pow_left hv _
    _ = B^3*v^3 := mul_pow _ _ _
    _ ≤ B^3*B^8 := Nat.mul_le_mul_left _ h
    _ = B^11 := by ring

/-- The constant-one three-projection theorem in the matching package. -/
theorem sumDifferenceBound : SumDifferenceBound := by
  intro G B ha hb hc hinj
  let A := G.image Prod.fst
  let D := G.image Prod.snd
  let C := G.image (fun p => p.1+p.2)
  let V := pairs G Prod.fst
  have hu : (V.image F).card ≤ B^2 := by
    have hm : V.image F ⊆ C ×ˢ C := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨x,y⟩,_⟩ := mem_pairs.mp hp
      unfold F; exact mem_product.mpr ⟨mem_image.mpr ⟨p.1,x,rfl⟩,mem_image.mpr ⟨p.2,y,rfl⟩⟩
    exact (card_le_card hm).trans (by rw [card_product,sq]; exact Nat.mul_le_mul hc hc)
  have hj : (V.image J).card ≤ B^2 := by
    have hm : V.image J ⊆ D ×ˢ D := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨x,y⟩,_⟩ := mem_pairs.mp hp
      unfold J; exact mem_product.mpr ⟨mem_image.mpr ⟨p.1,x,rfl⟩,mem_image.mpr ⟨p.2,y,rfl⟩⟩
    exact (card_le_card hm).trans (by rw [card_product,sq]; exact Nat.mul_le_mul hb hb)
  have hh : (V.image H).card ≤ B^2 := by
    have hm : V.image H ⊆ C ×ˢ D := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨x,y⟩,_⟩ := mem_pairs.mp hp
      unfold H; exact mem_product.mpr ⟨mem_image.mpr ⟨p.1,x,rfl⟩,mem_image.mpr ⟨p.2,y,rfl⟩⟩
    exact (card_le_card hm).trans (by rw [card_product,sq]; exact Nat.mul_le_mul hc hb)
  have hs : (paths V F J H).card ≤ V.card * (B * B) := by
    have hm : (paths V F J H).image encode ⊆ V ×ˢ (A ×ˢ D) := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨⟨s,t⟩,_⟩ := mem_pairs.mp r
      unfold encode
      exact mem_product.mpr ⟨(mem_pairs.mp l).1.1,mem_product.mpr
        ⟨mem_image.mpr ⟨p.2.2.1,(mem_pairs.mp t).1.1,rfl⟩,mem_image.mpr ⟨p.2.1.1,(mem_pairs.mp s).1.1,rfl⟩⟩⟩
    rw [← card_image_of_injOn (s := paths V F J H) (encode_inj G hinj)]
    exact (card_le_card hm).trans (by
      rw [card_product,card_product]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb))
  exact finish ((pairs_bound G Prod.fst).trans (Nat.mul_le_mul_right _ ha))
    ((paths_bound V F J H).trans (Nat.mul_le_mul (Nat.mul_le_mul hu hh) (Nat.mul_le_mul hj hs)))

end Erdos650Three.Lower.KT

#print axioms Erdos650Three.Lower.KT.pairs_bound
#print axioms Erdos650Three.Lower.KT.paths_bound
#print axioms Erdos650Three.Lower.KT.sumDifferenceBound

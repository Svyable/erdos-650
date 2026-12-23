module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
open Finset
namespace Phase

/-- Membership in the doubly infinite progression of phase p and step d. -/
def Hit (p d y : ℝ) : Prop := ∃ z : ℤ, y = p + z * d

/-- Universal existence of distinct representatives in an open window of length 3N. -/
def Good (m : ℕ) : Prop :=
  ∀ (x N : ℝ), 0 < N → ∀ p d : Fin m → ℝ, Function.Injective d →
  (∀ i, 0 < d i ∧ d i ≤ N) →
  ∃ f : Fin m → ℝ, Function.Injective f ∧
    ∀ i, x < f i ∧ f i < x + 3*N ∧ Hit (p i) (d i) (f i)

def prev (p d t : ℝ) : ℝ := p + ⌊(t-p)/d⌋ * d

theorem cross (p d t : ℝ) (hd : 0 < d) :
    prev p d t ≤ t ∧ t < prev p d t + d ∧
    Hit p d (prev p d t) ∧ Hit p d (prev p d t + d) := by
  unfold prev
  have h := (le_div_iff₀ hd).mp (Int.floor_le ((t-p)/d))
  have g := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((t-p)/d))
  refine ⟨by linarith, by linarith, ⟨_,rfl⟩, ⟨⌊(t-p)/d⌋+1, ?_⟩⟩
  push_cast
  ring

variable {ι : Type} (x N : ℝ) (p d : ι → ℝ)

def edge (t : ℝ) (i : ι) := (prev (p i) (d i) t, prev (p i) (d i) t + d i)

theorem edge_inj (hd : Function.Injective d) (t : ℝ) :
    Function.Injective (edge p d t) := by
  intro i j e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [edge] at a b
  apply hd
  linarith

def menu (i : ι) : Finset ℝ :=
  let a := edge p d (x+N) i
  let b := edge p d (x+2*N) i
  ({a.1,a.2,b.1,b.2} : Finset ℝ).filter (· < x+3*N)

theorem sound (h : ∀ i, 0 < d i ∧ d i ≤ N) (i : ι) (y : ℝ)
    (hy : y ∈ menu x N p d i) :
    x < y ∧ y < x+3*N ∧ Hit (p i) (d i) y := by
  obtain ⟨a,b⟩ := h i
  obtain ⟨_,u,v,w⟩ := cross (p i) (d i) (x+N) a
  obtain ⟨_,r,s,t⟩ := cross (p i) (d i) (x+2*N) a
  obtain ⟨e,lt⟩ := mem_filter.mp hy
  simp only [edge, mem_insert, mem_singleton] at e
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨by linarith,lt,v⟩
  · exact ⟨by linarith,lt,w⟩
  · exact ⟨by linarith,lt,s⟩
  · exact ⟨by linarith,lt,t⟩
end Phase
end


noncomputable section
open Finset
namespace Phase
variable {ι : Type} {L M R : Finset ℝ} {V : Finset ι} {e f : ι → ℝ × ℝ}

/-- The leftmost and rightmost fibres share at most their common midpoint. -/
theorem fibres (a z : ℝ) (ha : a ∈ L) (hz : z ∈ R)
    (lm : ∀ l ∈ L, a ≤ l) (rm : ∀ r ∈ R, r ≤ z)
    (P : Finset ℝ) (sub : P ⊆ M)
    (le : Set.MapsTo e ↑V ↑(L ×ˢ P)) (re : Set.MapsTo f ↑V ↑(M ×ˢ R))
    (ie : Function.Injective e) (if' : Function.Injective f)
    (order : ∀ i ∈ V, (e i).2 ≤ (f i).1)
    (dif : ∀ i ∈ V, (e i).2 - (e i).1 = (f i).2 - (f i).1) :
    2*V.card ≤ (L.card-1)*P.card + M.card*(R.card-1) + M.card + 1 := by
  let X := M.filter (fun u => 2*u ≤ a+z)
  let Y := M.filter (fun u => a+z ≤ 2*u)
  have together : X.card + Y.card ≤ M.card + 1 := by
    have q : X ∪ Y ⊆ M := union_subset (filter_subset _ _) (filter_subset _ _)
    have small : (X ∩ Y).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨u1,u2⟩ := mem_inter.mp hu
      obtain ⟨v1,v2⟩ := mem_inter.mp hv
      linarith [(mem_filter.mp u1).2,(mem_filter.mp u2).2,(mem_filter.mp v1).2,(mem_filter.mp v2).2]
    have := card_union_add_card_inter X Y
    have := card_le_card q
    omega
  have l : V.card ≤ (L.card-1)*P.card + X.card := by
    have land : Set.MapsTo e ↑V ↑(((L.erase a) ×ˢ P) ∪ (({a} : Finset ℝ) ×ˢ X)) := by
      intro i hi
      obtain ⟨u,v⟩ := mem_product.mp (le hi)
      by_cases eq : (e i).1 = a
      · have hi' := rm _ (mem_product.mp (re hi)).2
        exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr eq,
          mem_filter.mpr ⟨sub v,by linarith [order i hi,dif i hi]⟩⟩)
      exact mem_union_left _ (mem_product.mpr ⟨mem_erase.mpr ⟨eq,u⟩,v⟩)
    have q := (card_le_card_of_injOn e land ie.injOn).trans (card_union_le _ _)
    simpa only [card_product,card_erase_of_mem ha,card_singleton,one_mul] using q
  have r : V.card ≤ M.card*(R.card-1) + Y.card := by
    have land : Set.MapsTo f ↑V ↑((M ×ˢ (R.erase z)) ∪ (Y ×ˢ ({z} : Finset ℝ))) := by
      intro i hi
      obtain ⟨u,v⟩ := mem_product.mp (re hi)
      by_cases eq : (f i).2 = z
      · have hi' := lm _ (mem_product.mp (le hi)).1
        exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr
          ⟨u,by linarith [order i hi,dif i hi]⟩,mem_singleton.mpr eq⟩)
      exact mem_union_left _ (mem_product.mpr ⟨u,mem_erase.mpr ⟨eq,v⟩⟩)
    have q := (card_le_card_of_injOn f land if'.injOn).trans (card_union_le _ _)
    simpa only [card_product,card_erase_of_mem hz,card_singleton,mul_one] using q
  omega
end Phase
end

noncomputable section
open Finset
namespace Phase
variable {ι : Type} {L M R : Finset ℝ} {V : Finset ι} {e f : ι → ℝ × ℝ}

def row (V : Finset ι) (e : ι → ℝ × ℝ) (a : ℝ) :=
  (V.filter (fun i => (e i).1 = a)).image (fun i => (e i).2)

theorem used {a u : ℝ} (h : u ∈ row V e a) :
    ∃ i ∈ V, (e i).1 = a ∧ (e i).2 = u := by
  obtain ⟨i,t,rfl⟩ := mem_image.mp h
  exact ⟨i,(mem_filter.mp t).1,(mem_filter.mp t).2,rfl⟩

theorem rowSub (le : Set.MapsTo e ↑V ↑(L ×ˢ M)) (a : ℝ) : row V e a ⊆ M := by
  intro y hy
  obtain ⟨i,hi,_,rfl⟩ := used hy
  exact (mem_product.mp (le hi)).2

theorem splitTwo (le : Set.MapsTo e ↑V ↑(L ×ˢ M)) (inj : Function.Injective e)
    {a b : ℝ} (ha : a ∈ L) (hb : b ∈ L.erase a) :
    V.card ≤ (L.card-2)*M.card + (row V e a).card + (row V e b).card := by
  let X := (L.erase a).erase b ×ˢ M
  let Y := ({a} : Finset ℝ) ×ˢ row V e a
  let Z := ({b} : Finset ℝ) ×ˢ row V e b
  have into : Set.MapsTo e ↑V ↑(X ∪ Y ∪ Z) := by
    intro i hi
    obtain ⟨l,m⟩ := mem_product.mp (le hi)
    by_cases q : (e i).1 = b
    · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr q,
        mem_image_of_mem (fun j => (e j).2) (mem_filter.mpr ⟨hi,q⟩)⟩)
    apply mem_union_left
    by_cases t : (e i).1 = a
    · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr t,
        mem_image_of_mem (fun j => (e j).2) (mem_filter.mpr ⟨hi,t⟩)⟩)
    exact mem_union_left _ (mem_product.mpr
      ⟨mem_erase.mpr ⟨q,mem_erase.mpr ⟨t,l⟩⟩,m⟩)
  have q := (card_le_card_of_injOn e into inj.injOn).trans (card_union_le _ _)
  have u := q.trans (Nat.add_le_add_right (card_union_le X Y) Z.card)
  simpa only [X,Y,Z,card_product,card_erase_of_mem hb,card_erase_of_mem ha,
    card_singleton,one_mul,Nat.sub_sub] using u

theorem extremes (le : Set.MapsTo e ↑V ↑(L ×ˢ M)) (re : Set.MapsTo f ↑V ↑(R ×ˢ M))
    (ie : Function.Injective e) (ir : Function.Injective f)
    (ll : 2 ≤ L.card) (rr : 2 ≤ R.card)
    (lm : ∀ a ∈ L, ∀ m ∈ M, a < m) (mr : ∀ m ∈ M, ∀ r ∈ R, m < r)
    (ord : ∀ i ∈ V, (e i).2 ≤ (f i).2)
    (dif : ∀ i ∈ V, (e i).2 - (e i).1 = (f i).1 - (f i).2)
    (jump : ∀ i ∈ V, (e i).2 < (f i).2 → 2*(e i).2 - (e i).1 ≤ (f i).2) :
    2*V.card ≤ (L.card-2)*M.card + (R.card-2)*M.card + 2*M.card + 4 := by
  have ln := card_pos.mp (show 0 < L.card by omega)
  have rn := card_pos.mp (show 0 < R.card by omega)
  let a := L.min' ln
  let z := R.max' rn
  have ha : a ∈ L := min'_mem _ _
  have hz : z ∈ R := max'_mem _ _
  have ln' : (L.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have rn' : (R.erase z).Nonempty := card_pos.mp (by rw [card_erase_of_mem hz]; omega)
  let b := (L.erase a).min' ln'
  let y := (R.erase z).max' rn'
  have hb : b ∈ L.erase a := min'_mem _ _
  have hy : y ∈ R.erase z := max'_mem _ _
  have one : (row V e a ∩ row V f y).card ≤ 2 := by
    have land : Set.MapsTo (fun u => 2*u-a) ↑(row V e a ∩ row V f y) ↑({y,z} : Finset ℝ) := by
      intro u hu
      obtain ⟨i,hi,ia,iu⟩ := used (mem_inter.mp hu).1
      obtain ⟨j,hj,jy,ju⟩ := used (mem_inter.mp hu).2
      have lo : a ≤ (e j).1 := min'_le _ _ (mem_product.mp (le hj)).1
      have q : y ≤ 2*u-a := by linarith [dif j hj,ord j hj]
      have w := mr _ (mem_product.mp (re hi)).2 y (mem_erase.mp hy).2
      have same : (e i).2 = (f i).2 := (ord i hi).eq_or_lt.resolve_right
        (fun ne => by linarith [jump i hi ne])
      have fe : 2*u-a = (f i).1 := by linarith [dif i hi]
      simp only [SetLike.mem_coe,mem_insert,mem_singleton]
      by_cases last : (f i).1 = z
      · exact Or.inr (fe.trans last)
      have := le_max' _ _ (mem_erase.mpr ⟨last,(mem_product.mp (re hi)).1⟩ : (f i).1 ∈ R.erase z)
      change (f i).1 ≤ y at this
      exact Or.inl (by linarith)
    have h := card_le_card_of_injOn _ land (by intro i _ j _ e'; dsimp at e'; linarith)
    have := card_insert_le y ({z} : Finset ℝ)
    rw [card_singleton] at this
    exact h.trans this
  have two : (row V e b ∩ row V f z).card ≤ 2 := by
    have land : Set.MapsTo (fun u => 2*u-z) ↑(row V e b ∩ row V f z) ↑({b,a} : Finset ℝ) := by
      intro u hu
      obtain ⟨i,hi,ib,iu⟩ := used (mem_inter.mp hu).1
      obtain ⟨j,hj,jz,ju⟩ := used (mem_inter.mp hu).2
      have up : (f i).1 ≤ z := le_max' _ _ (mem_product.mp (re hi)).1
      have q : 2*u-z ≤ b := by linarith [dif i hi,ord i hi]
      have w := lm b (mem_erase.mp hb).2 _ (mem_product.mp (le hj)).2
      have same : (e j).2 = (f j).2 := (ord j hj).eq_or_lt.resolve_right
        (fun ne => by linarith [jump j hj ne,dif j hj])
      have fe : 2*u-z = (e j).1 := by linarith [dif j hj]
      simp only [SetLike.mem_coe,mem_insert,mem_singleton]
      by_cases first : (e j).1 = a
      · exact Or.inr (fe.trans first)
      have := min'_le _ _ (mem_erase.mpr ⟨first,(mem_product.mp (le hj)).1⟩ : (e j).1 ∈ L.erase a)
      change b ≤ (e j).1 at this
      exact Or.inl (by linarith)
    have h := card_le_card_of_injOn _ land (by intro i _ j _ e'; dsimp at e'; linarith)
    have := card_insert_le b ({a} : Finset ℝ)
    rw [card_singleton] at this
    exact h.trans this
  have pairs (u v : ℝ) : (row V e u).card + (row V f v).card ≤
      M.card + (row V e u ∩ row V f v).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (card_le_card (union_subset (rowSub le _) (rowSub re _))) _
  have := splitTwo le ie ha hb
  have := splitTwo re ir hz hy
  have := pairs a y
  have := pairs b z
  omega
end Phase
end

section
namespace Phase
theorem budget (l m r k v p : ℕ)
    (lp : 0 < l) (rp : 0 < r) (gap : l+m+r < k)
    (left : k ≤ l*m) (right : v ≤ m*r) (one : k ≤ v+1)
    (active : v ≤ l*p) (sub : p ≤ m) (exc : v < k → p < m)
    (pair : 2*v ≤ (l-1)*p + m*(r-1) + m + 1) :
    8*k ≤ (l+m+r-1)^2+4 := by
  have ll : 2 ≤ l := by
    by_contra! e
    rw [show l = 1 by omega,one_mul] at left
    omega
  have rr : 2 ≤ r := by
    by_contra! e
    rw [show r = 1 by omega,mul_one] at right
    omega
  have am : 4*(l*m+m*r) ≤ (l+m+r)^2 := by
    suffices (4:ℤ)*(l*m+m*r) ≤ ((l:ℤ)+m+r)^2 by exact_mod_cast this
    nlinarith [sq_nonneg ((l : ℤ) + r - m)]
  have wide : 9 ≤ l+m+r := by
    have base : 8*k ≤ (l+m+r)^2+4 := by omega
    by_contra! e
    generalize l+m+r = b at base gap e
    interval_cases b <;> norm_num at base <;> omega
  have lift : 4*((l-1)*m+m*(r-1)+m) ≤ (l+m+r-1)^2 := by
    generalize ha : l-1 = a, hb : r-1 = b
    have la : l = a+1 := by omega
    have rb : r = b+1 := by omega
    rw [show l+m+r-1 = a+b+1+m by omega]
    suffices (4:ℤ)*(a*m+m*b+m) ≤ ((a:ℤ)+b+1+m)^2 by exact_mod_cast this
    nlinarith [sq_nonneg ((a:ℤ)+b+1-m)]
  by_cases t : v < k
  · have pm := exc t
    by_cases small : l = 2
    · subst l
      have big : 11 ≤ k := by omega
      by_cases e : r = 2
      · subst r
        norm_num at pair
        have w : 2*k+7 ≤ 3*(2+m+2-1) := by omega
        have sq := Nat.pow_le_pow_left w 2
        nlinarith [Nat.mul_le_mul_right k big]
      have w : k+9 ≤ 2*(2+m+r-1) := by omega
      have sq := Nat.pow_le_pow_left w 2
      nlinarith [Nat.mul_le_mul_right k big]
    have u := Nat.mul_le_mul_left (l-1) (show p+1 ≤ m from pm)
    rw [Nat.mul_add,mul_one] at u
    omega
  have u := Nat.mul_le_mul_left (l-1) sub
  omega
end Phase
end


noncomputable section
open Finset
namespace Phase
variable {ι : Type} (x N : ℝ) (p d : ι → ℝ)

theorem cut_both (hd : Function.Injective d) (h : ∀ i, 0 < d i ∧ d i ≤ N)
    (U : Finset ι) :
    (U.biUnion (menu x N p d)).card < U.card →
    8 * U.card ≤ ((U.biUnion (menu x N p d)).card - 1)^2+4 ∧
    8 * U.card ≤ ((U.biUnion (menu x N p d)).card - 2)^2+24 := by
  let A := U.biUnion (menu x N p d)
  let L := A.filter (· ≤ x+N)
  let B := A.filter (fun y => ¬ y ≤ x+N)
  let M := B.filter (· ≤ x+2*N)
  let R := B.filter (fun y => ¬ y ≤ x+2*N)
  have count : L.card + M.card + R.card = A.card := by
    have t : L.card + B.card = A.card := card_filter_add_card_filter_not _
    have u : M.card + R.card = B.card := card_filter_add_card_filter_not _
    omega
  have maps : Set.MapsTo (edge p d (x+N)) ↑U ↑(L ×ˢ M) := by
    intro i hi
    obtain ⟨a,b⟩ := h i
    obtain ⟨l,r,_⟩ := cross (p i) (d i) (x+N) a
    let e := edge p d (x+N) i
    have v : e.1 ≤ x+N := l
    have w : x+N < e.2 := r
    have z : e.2 ≤ x+2*N := by change prev _ _ _ + _ ≤ _; linarith
    have first : e.1 ∈ A := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
      ⟨by simp [e],show e.1 < x+3*N by linarith⟩⟩
    have second : e.2 ∈ A := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
      ⟨by simp [e],show e.2 < x+3*N by linarith⟩⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨first,v⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨second,not_le.mpr w⟩,z⟩⟩
  have left : U.card ≤ L.card * M.card := by
    rw [← card_product]
    exact card_le_card_of_injOn _ maps (edge_inj p d hd _).injOn
  let e := edge p d (x+N)
  let f := edge p d (x+2*N)
  let P := M.filter (· < x+2*N)
  let V := U.filter (fun i => (f i).2 < x+3*N)
  have second (i : ι) (hi : i ∈ U) : (f i).1 ∈ M ∧ x+2*N < (f i).2 := by
    obtain ⟨a,b⟩ := h i
    obtain ⟨l,r,_⟩ := cross (p i) (d i) (x+2*N) a
    have low : x+N < (f i).1 := by simp only [f,edge]; linarith
    have mem : (f i).1 ∈ A := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
      ⟨by simp [f,edge],show (f i).1 < x+3*N by simp only [f,edge]; linarith⟩⟩
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem,not_le.mpr low⟩,l⟩,r⟩
  have last (i : ι) (hi : i ∈ U) (bad : ¬ (f i).2 < x+3*N) :
      d i = N ∧ (f i).1 = x+2*N := by
    have v := (mem_filter.mp (second i hi).1).2
    have q : (f i).2 = (f i).1 + d i := rfl
    constructor <;> linarith [(h i).2]
  have one : U.card ≤ V.card+1 := by
    have z : (U.filter (fun i => ¬ (f i).2 < x+3*N)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨c,g⟩ := mem_filter.mp hj
      exact hd ((last i a b).1.trans (last j c g).1.symm)
    have t := card_filter_add_card_filter_not (s := U) (fun i => (f i).2 < x+3*N)
    dsimp [V]
    omega
  have exc (lt : V.card < U.card) : P.card < M.card := by
    have miss : ∃ i ∈ U, ¬ (f i).2 < x+3*N := by
      by_contra! allIn
      have su : U ⊆ V := fun i hi => mem_filter.mpr ⟨hi,allIn _ hi⟩
      exact lt.not_ge (card_le_card su)
    obtain ⟨i,ui,bad⟩ := miss
    apply card_lt_card
    refine ⟨filter_subset _ _,fun q => ?_⟩
    have := (mem_filter.mp (q (second i ui).1)).2
    exact this.ne (last i ui bad).2
  have order : ∀ i ∈ V, (e i).2 ≤ (f i).1 := by
    intro i hi
    have q := (mem_filter.mp (mem_product.mp (maps (mem_filter.mp hi).1)).2).2
    obtain ⟨j,hj⟩ := (cross (p i) (d i) (x+N) (h i).1).2.2.2
    change prev (p i) (d i) (x+N) + d i ≤ x+2*N at q
    have g : j ≤ ⌊(x+2*N-p i)/d i⌋ :=
      Int.le_floor.mpr ((le_div_iff₀ (h i).1).mpr (by linarith))
    change prev (p i) (d i) (x+N) + d i ≤ prev (p i) (d i) (x+2*N)
    rw [hj]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Int.cast_le.mpr g) (h i).1.le) _
  have le : Set.MapsTo e ↑V ↑(L ×ˢ P) := by
    intro i hi
    obtain ⟨ui,top⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := mem_product.mp (maps ui)
    have l : (e i).1 ≤ x+N := (mem_filter.mp a).2
    have q : (e i).2 = (e i).1+d i := rfl
    have w : (f i).2 = (f i).1+d i := rfl
    exact mem_product.mpr ⟨a,mem_filter.mpr ⟨b,show (e i).2 < x+2*N by linarith [order i hi]⟩⟩
  have re : Set.MapsTo f ↑V ↑(M ×ˢ R) := by
    intro i hi
    obtain ⟨ui,top⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := second i ui
    have mem : (f i).2 ∈ A := mem_biUnion.mpr ⟨i,ui,mem_filter.mpr ⟨by simp [f,edge],top⟩⟩
    exact mem_product.mpr ⟨a,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem,not_le.mpr (by linarith [(h i).1,(h i).2])⟩,not_le.mpr b⟩⟩
  have right := card_le_card_of_injOn f re (edge_inj p d hd _).injOn
  have active := card_le_card_of_injOn e le (edge_inj p d hd _).injOn
  rw [card_product] at right active
  change A.card < U.card → 8*U.card ≤ (A.card-1)^2+4 ∧ 8*U.card ≤ (A.card-2)^2+24
  rw [← count]
  intro gap
  have lp : 0 < L.card := by
    by_contra! g
    rw [show L.card = 0 by omega,zero_mul] at left
    omega
  have rp : 0 < R.card := by
    by_contra! g
    rw [show R.card = 0 by omega,mul_zero] at right
    omega
  have ln := card_pos.mp lp
  have rn := card_pos.mp rp
  constructor
  ·
    apply budget _ _ _ _ _ _ lp rp gap left right one active (card_le_card (filter_subset _ _)) exc
    exact fibres _ _ (min'_mem L ln) (max'_mem R rn)
      (fun l hl => min'_le L l hl) (fun r hr => le_max' R r hr)
      P (filter_subset _ _) le re (edge_inj p d hd _) (edge_inj p d hd _) order
      (by intro i _; simp [e,f,edge])
  
  have ll : 2 ≤ L.card := by
    by_contra! small
    rw [show L.card = 1 by omega,one_mul] at left
    omega
  have rr : 2 ≤ R.card := by
    by_contra! small
    rw [show R.card = 1 by omega,mul_one] at right
    omega
  have le' : Set.MapsTo e ↑V ↑(L ×ˢ M) := fun i hi => maps (mem_filter.mp hi).1
  have re' : Set.MapsTo (Prod.swap ∘ f) ↑V ↑(R ×ˢ M) := by
    intro i hi
    obtain ⟨m,r⟩ := mem_product.mp (re hi)
    exact mem_product.mpr ⟨r,m⟩
  have lm (a : ℝ) (ha : a ∈ L) (u : ℝ) (hu : u ∈ M) : a < u :=
    lt_of_le_of_lt (mem_filter.mp ha).2 (not_le.mp (mem_filter.mp (mem_filter.mp hu).1).2)
  have mr (u : ℝ) (hu : u ∈ M) (r : ℝ) (hr : r ∈ R) : u < r :=
    lt_of_le_of_lt (mem_filter.mp hu).2 (not_le.mp (mem_filter.mp hr).2)
  have jump (i : ι) (_hi : i ∈ V) (lt : (e i).2 < (f i).1) :
      2*(e i).2 - (e i).1 ≤ (f i).1 := by
    obtain ⟨j,hj⟩ := (cross (p i) (d i) (x+N) (h i).1).2.2.2
    obtain ⟨k,hk⟩ := (cross (p i) (d i) (x+2*N) (h i).1).2.2.1
    change prev (p i) (d i) (x+N) + d i = _ at hj
    change prev (p i) (d i) (x+2*N) = _ at hk
    change prev (p i) (d i) (x+N) + d i < prev (p i) (d i) (x+2*N) at lt
    have jk : j < k := by
      by_contra! bad
      have q := mul_le_mul_of_nonneg_right (Int.cast_le.mpr bad : (k:ℝ) ≤ _) (h i).1.le
      linarith
    have lt' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
    simp only [e,f,edge]
    linarith [mul_le_mul_of_nonneg_right lt' (h i).1.le]
  have cap := extremes le' re' (edge_inj p d hd _)
    (Prod.swap_injective.comp (edge_inj p d hd _)) ll rr lm mr order
    (by intro i _; simp [e,f,edge]) jump
  have est (l m r : ℕ) (hl : 2 ≤ l) (hr : 2 ≤ r) :
      4*((l-2)*m+(r-2)*m+2*m) ≤ (l+m+r-2)^2 := by
    generalize ha : l-2 = a, hb : r-2 = b
    rw [show l+m+r-2 = a+b+2+m by omega]
    suffices (4:ℤ)*(a*m+b*m+2*m) ≤ ((a:ℤ)+b+2+m)^2 by exact_mod_cast this
    nlinarith [sq_nonneg ((a:ℤ)+b+2-m)]
  have := est _ M.card _ ll rr
  omega

theorem cut_pair (hd : Function.Injective d) (h : ∀ i, 0 < d i ∧ d i ≤ N)
    (U : Finset ι) (gap : (U.biUnion (menu x N p d)).card < U.card) :
    8 * U.card ≤ ((U.biUnion (menu x N p d)).card - 1)^2+4 :=
  (cut_both x N p d hd h U gap).1

theorem through_eleven (m : ℕ) (hm : m ≤ 11) : Good m := by

  intro x N _ p d hd h
  suffices hh : ∃ f, Function.Injective f ∧ ∀ i, f i ∈ menu x N p d i by
    obtain ⟨f,hf,mem⟩ := hh
    exact ⟨f,hf,fun i => sound x N p d h i _ (mem i)⟩
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro U
  have u : U.card ≤ m := by simpa using card_le_univ U
  by_contra! lt
  have b := cut_pair x N p d hd h U lt
  generalize (U.biUnion (menu x N p d)).card = n at b lt
  have : n ≤ 10 := by omega
  interval_cases n <;> norm_num at b <;> omega

end Phase
end

noncomputable section
open Finset
namespace Phase

def stepZ (i : Fin 17) : ℤ :=
  [274,277,278,281,282,284,285,287,288,289,291,292,294,295,298,299,302][i.val]!

def startZ (i : Fin 17) : ℤ :=
  [271,265,271,271,263,265,257,265,257,263,251,257,251,257,251,243,243][i.val]!

def pool : Finset ℤ := {243,251,257,263,265,271,542,545,549,552,819,827,833,839,841,847}

set_option maxHeartbeats 4000000 in
theorem tables :
    (∀ i j, stepZ i = stepZ j → i = j) ∧
    pool.card = 16 ∧
    ∀ i, 0 < stepZ i ∧ stepZ i ≤ 302 ∧ startZ i ≤ stepZ i ∧
      906 ≤ startZ i + 3 * stepZ i ∧
      startZ i ∈ pool ∧ startZ i + stepZ i ∈ pool ∧ startZ i + 2*stepZ i ∈ pool := by
  decide +kernel

theorem seventeen : ¬ Good 17 := by
  intro h
  obtain ⟨inj,size,b⟩ := tables
  obtain ⟨f,hf,hit⟩ := h 0 302 (by norm_num) (fun i => (startZ i : ℝ))
    (fun i => (stepZ i : ℝ)) (by
      intro i j e
      exact inj i j (Int.cast_injective (α := ℝ) e)) (by
      intro i
      exact ⟨by exact_mod_cast (b i).1,by exact_mod_cast (b i).2.1⟩)
  have sub : univ.image f ⊆ pool.image (fun a : ℤ => (a : ℝ)) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨lo,hi,z,e⟩ := hit i
    obtain ⟨pos,_,a,c,m0,m1,m2⟩ := b i
    rw [e] at lo hi
    norm_num at hi
    have low : 0 < startZ i + z * stepZ i := by exact_mod_cast lo
    have high : startZ i + z * stepZ i < 906 := by exact_mod_cast hi
    have z0 : 0 ≤ z := by
      by_contra! hz
      have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) pos.le
      linarith
    have z2 : z ≤ 2 := by
      by_contra! hz
      have := mul_le_mul_of_nonneg_right (show 3 ≤ z by omega) pos.le
      linarith
    refine mem_image.mpr ⟨startZ i + z * stepZ i,?_,by push_cast; exact e.symm⟩
    interval_cases z
    · simpa using m0
    · simpa using m1
    · exact m2
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin,size] at le
  omega

end Phase
end

noncomputable section
open Finset
namespace Phase

theorem deficiency (m r k b : ℕ) (hr : r ≤ m)
    (h : (r-2)^2+4 < 8*m ∨ (r-3)^2+24 < 8*m) (u : k ≤ m) (v : b < k → 8*k ≤ (b-1)^2+4 ∧ 8*k ≤ (b-2)^2+24) :
    k ≤ b + (m-r) := by
  by_contra! small
  specialize v (by omega)
  obtain ⟨v,w⟩ := v
  have big : 8 ≤ b := by
    by_contra! e
    interval_cases b <;> norm_num at v <;> omega
  have a : b-1 + (m-k) ≤ r-2 := by omega
  have sq := Nat.pow_le_pow_left a 2
  have mk : m = k + (m-k) := by omega
  rcases h with h|h
  · nlinarith [Nat.mul_le_mul_right (m-k) (show 4 ≤ b-1 by omega)]
  have a' : b-2 + (m-k) ≤ r-3 := by omega
  have sq' := Nat.pow_le_pow_left a' 2
  nlinarith [Nat.mul_le_mul_right (m-k) (show 4 ≤ b-2 by omega)]

/-- A partial transversal represented by the indices which receive real points. -/
theorem rank_bound (m r : ℕ) (hr : r ≤ m) (h : (r-2)^2+4 < 8*m ∨ (r-3)^2+24 < 8*m)
    (x N : ℝ) (p d : Fin m → ℝ) (hd : Function.Injective d)
    (step : ∀ i, 0 < d i ∧ d i ≤ N) :
    ∃ (S : Finset (Fin m)) (f : Fin m → ℝ), r ≤ S.card ∧ Set.InjOn f S ∧
      ∀ i ∈ S, x < f i ∧ f i < x+3*N ∧ Hit (p i) (d i) (f i) := by
  classical
  let T := menu x N p d
  let D : Finset (ℝ ⊕ Fin (m-r)) := univ.image Sum.inr
  let F (i : Fin m) : Finset (ℝ ⊕ Fin (m-r)) := (T i).image Sum.inl ∪ D
  have dc : D.card = m-r := by
    unfold D
    rw [card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]
  have hall (U : Finset (Fin m)) : U.card ≤ (U.biUnion F).card := by
    rcases U.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    let B := U.biUnion T
    let C : Finset (ℝ ⊕ Fin (m-r)) := B.image Sum.inl
    have dis : Disjoint C D := by
      apply disjoint_left.mpr
      intro z hz zz
      obtain ⟨b,_,rfl⟩ := mem_image.mp hz
      simp [D] at zz
    have sub : C ∪ D ⊆ U.biUnion F := by
      intro z hz
      rcases mem_union.mp hz with c|e
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp c
        obtain ⟨i,hi,t⟩ := mem_biUnion.mp hb
        exact mem_biUnion.mpr ⟨i,hi,mem_union_left _ (mem_image_of_mem _ t)⟩
      · exact mem_biUnion.mpr ⟨a,ha,mem_union_right _ e⟩
    apply le_trans _ (card_le_card sub)
    rw [card_union_of_disjoint dis,dc,show C.card = B.card from
      card_image_of_injective _ Sum.inl_injective]
    exact deficiency m r _ _ hr h (by simpa using card_le_univ U) (cut_both x N p d hd step U)
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  let S := univ.filter (fun i => g i ∉ D)
  let f (i : Fin m) := Sum.elim id (fun _ => (0:ℝ)) (g i)
  have val (i : Fin m) (hi : i ∈ S) : g i = Sum.inl (f i) ∧ f i ∈ T i := by
    have t := (mem_union.mp (mem i)).resolve_right (mem_filter.mp hi).2
    obtain ⟨b,hb,e⟩ := mem_image.mp t
    simp [f,← e,hb]
  refine ⟨S,f,?_,?_,fun i hi => sound x N p d step i _ (val i hi).2⟩
  · have le : (univ \ S).card ≤ D.card := by
      apply card_le_card_of_injOn g _ inj.injOn
      intro i hi
      by_contra z
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,z⟩)
    have a := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ,Fintype.card_fin] at a
    omega
  · intro i hi j hj eq
    apply inj
    rw [(val i hi).1,(val j hj).1,eq]

theorem eighty_two (x N : ℝ) (p d : Fin 82 → ℝ) (hd : Function.Injective d)
    (step : ∀ i, 0 < d i ∧ d i ≤ N) :
    ∃ (S : Finset (Fin 82)) (f : Fin 82 → ℝ), 28 ≤ S.card ∧ Set.InjOn f S ∧
      ∀ i ∈ S, x < f i ∧ f i < x+3*N ∧ Hit (p i) (d i) (f i) :=
  rank_bound 82 28 (by decide) (Or.inr (by decide)) x N p d hd step
end Phase
end

noncomputable section
open Finset
namespace Phase

/-- A small set covering *every* eligible point of a subfamily. -/
def Obstruction (m : ℕ) : Prop :=
  ∃ (x N : ℝ) (p d : Fin m → ℝ) (U : Finset (Fin m)) (A : Finset ℝ),
    0 < N ∧ Function.Injective d ∧ (∀ i, 0 < d i ∧ d i ≤ N) ∧
    12 ≤ U.card ∧ A.card + 1 = U.card ∧ 8 * U.card ≤ (A.card-1) ^ 2 + 4 ∧
    ∀ i ∈ U, ∀ y, x < y → y < x + 3*N → Hit (p i) (d i) y → y ∈ A

theorem exact_obstruction (m : ℕ) : ¬ Good m ↔ Obstruction m := by
  classical
  constructor
  · intro bad
    by_contra no
    apply bad
    intro x N hN p d hd h
    let ok (i : Fin m) (y : ℝ) := x < y ∧ y < x+3*N ∧ Hit (p i) (d i) y
    have witnesses (U : Finset (Fin m)) :
        ∃ A : Finset ℝ, U.card ≤ A.card ∧ ∀ y ∈ A, ∃ i ∈ U, ok i y := by
      let B := U.biUnion (menu x N p d)
      have inside : ∀ y ∈ B, ∃ i ∈ U, ok i y := by
        intro y hy
        obtain ⟨i,hi,t⟩ := mem_biUnion.mp hy
        exact ⟨i,hi,sound x N p d h i y t⟩
      by_cases le : U.card ≤ B.card
      · exact ⟨B,le,inside⟩
      have bound : 8 * U.card ≤ (B.card-1)^2+4 := cut_pair x N p d hd h U (by exact lt_of_not_ge le)
      have lower : 11 ≤ B.card := by
        by_contra! e
        generalize B.card = n at e bound le
        interval_cases n <;> norm_num at bound <;> omega
      suffices extend : ∀ t : ℕ, B.card ≤ t → t ≤ U.card →
          ∃ A : Finset ℝ, A.card = t ∧ ∀ y ∈ A, ∃ i ∈ U, ok i y by
        obtain ⟨A,e,v⟩ := extend U.card (by omega) le_rfl
        exact ⟨A,e.ge,v⟩
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => ⟨B,rfl,inside⟩
      | succ t ht ih =>
        intro lt
        obtain ⟨A,sz,sub⟩ := ih (by omega)
        have extra : ∃ y, y ∉ A ∧ ∃ i ∈ U, ok i y := by
          by_contra! none
          obtain ⟨V,hV,v⟩ := exists_subset_card_eq (show t+1 ≤ U.card from lt)
          have sq : 8 * V.card ≤ (A.card-1) ^ 2 + 4 := by
            have : (B.card-1) ^ 2 ≤ (A.card-1) ^ 2 := Nat.pow_le_pow_left (by omega) _
            omega
          have large : 12 ≤ V.card := by omega
          apply no
          refine ⟨x,N,p,d,V,A,hN,hd,h,large,by omega,sq,?_⟩
          intro i hi y a b c
          by_contra hy
          exact none y hy i (hV hi) ⟨a,b,c⟩
        obtain ⟨y,hy,w⟩ := extra
        refine ⟨insert y A,by rw [card_insert_of_notMem hy,sz],?_⟩
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact w
        · exact sub z hz
    choose W size sub using witnesses
    let S := univ.biUnion W
    let T (i : Fin m) := S.filter (ok i)
    have hall (U : Finset (Fin m)) : U.card ≤ (U.biUnion T).card := by
      apply (size U).trans
      apply card_le_card
      intro y hy
      obtain ⟨i,hi,v⟩ := sub U y hy
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_biUnion.mpr ⟨U,mem_univ _,hy⟩,v⟩⟩
    obtain ⟨f,inj,v⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
    exact ⟨f,inj,fun i => (mem_filter.mp (v i)).2⟩
  · rintro ⟨x,N,p,d,U,A,hN,hd,h,_,sz,_,cover⟩ good
    obtain ⟨f,inj,hf⟩ := good x N hN p d hd h
    have le : U.card ≤ A.card :=
      card_le_card_of_injOn f (fun i hi => cover i hi _ (hf i).1 (hf i).2.1 (hf i).2.2) inj.injOn
    omega
end Phase
end


/-- Arbitrary real phases and pairwise distinct positive steps at most N. -/
theorem Phase.bounds : (∀ m ≤ 11, Phase.Good m) ∧ ¬ Phase.Good 17 :=
  ⟨Phase.through_eleven, Phase.seventeen⟩

#print axioms Phase.bounds
#print axioms Phase.rank_bound
#print axioms Phase.eighty_two
#print axioms Phase.exact_obstruction

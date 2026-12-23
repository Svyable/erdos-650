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
variable {ι : Type} (x N : ℝ) (p d : ι → ℝ)

theorem cut_pair (hd : Function.Injective d) (h : ∀ i, 0 < d i ∧ d i ≤ N)
    (U : Finset ι) :
    8 * U.card ≤ (U.biUnion (menu x N p d)).card ^ 2 + 4 ∧
    (U.card = 10 → 10 ≤ (U.biUnion (menu x N p d)).card) := by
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
  let V := U.filter (fun i => d i < N)
  have one : U.card ≤ V.card + 1 := by
    have z : (U.filter (fun i => ¬ d i < N)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact hd (((h i).2.antisymm (not_lt.mp (mem_filter.mp hi).2)).trans
        ((h j).2.antisymm (not_lt.mp (mem_filter.mp hj).2)).symm)
    have t := card_filter_add_card_filter_not (s := U) (fun i => d i < N)
    dsimp [V]
    omega
  have right : V.card ≤ M.card * R.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (edge p d (x+2*N)) _ (edge_inj p d hd _).injOn
    intro i hi
    obtain ⟨ui,b⟩ := mem_filter.mp hi
    obtain ⟨l,r,_⟩ := cross (p i) (d i) (x+2*N) (h i).1
    let e := edge p d (x+2*N) i
    have v : e.1 ≤ x+2*N := l
    have w : x+2*N < e.2 := r
    have z : x+N < e.1 := by change _ < prev _ _ _; linarith
    have t : e.2 < x+3*N := by change prev _ _ _ + _ < _; linarith
    have first : e.1 ∈ A := mem_biUnion.mpr ⟨i,ui,mem_filter.mpr
      ⟨by simp [e],show e.1 < x+3*N by linarith⟩⟩
    have second : e.2 ∈ A := mem_biUnion.mpr ⟨i,ui,mem_filter.mpr ⟨by simp [e],t⟩⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨first,not_le.mpr z⟩,v⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨second,not_le.mpr (by change x+N < e.2; linarith)⟩,
        not_le.mpr w⟩⟩
  constructor
  ·
    change 8 * U.card ≤ A.card ^ 2 + 4
    rw [← count]
    have am (l m r : ℕ) : 4*(l*m+m*r) ≤ (l+m+r)^2 := by
      suffices (4:ℤ)*(l*m+m*r) ≤ ((l:ℤ)+m+r)^2 by exact_mod_cast this
      nlinarith [sq_nonneg ((l : ℤ) + r - m)]
    have := am L.card M.card R.card
    omega
  
  intro ten
  change 10 ≤ A.card
  by_contra! few
  have sizes : L.card = 2 ∧ M.card = 5 ∧ R.card = 2 := by
    generalize M.card = m at count left right ⊢
    have mm : m ≤ 9 := by omega
    interval_cases m <;> omega
  obtain ⟨lc,mc,rc⟩ := sizes
  have full : U.image (edge p d (x+N)) = L ×ˢ M := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr maps)
    rw [card_product,card_image_of_injective _ (edge_inj p d hd _),ten,lc,mc]
  have grid (l : ℝ) (hl : l ∈ L) (m : ℝ) (hm : m ∈ M) :
      ∃ i ∈ U, Hit (p i) (d i) m ∧ d i = m-l := by
    have g : (l,m) ∈ L ×ˢ M := mem_product.mpr ⟨hl,hm⟩
    rw [← full] at g
    obtain ⟨i,hi,e⟩ := mem_image.mp g
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp only [edge] at a b
    refine ⟨i,hi,?_,by linarith⟩
    rw [← b]
    exact (cross (p i) (d i) (x+N) (h i).1).2.2.2
  have ln : L.Nonempty := card_pos.mp (by omega)
  have mn : M.Nonempty := card_pos.mp (by omega)
  let t := M.max' mn
  let b := L.max' ln
  have ht : t ∈ M := max'_mem _ _
  have hb : b ∈ L := max'_mem _ _
  have below (S : Finset ℝ) (z : ℝ) (hz : z ∈ S) (size : 2 ≤ S.card) :
      ∃ y ∈ S, y ≠ z := by
    by_contra! e
    have sub : S ⊆ {z} := fun y hy => mem_singleton.mpr (e y hy)
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨a,ha,na⟩ := below L b hb lc.ge
  have ab : a < b := lt_of_le_of_ne (le_max' _ _ ha) na
  have bl := (mem_filter.mp hb).2
  obtain ⟨i,_,_,eq⟩ := grid a ha t ht
  have strict : t < x+2*N := by linarith [(h i).2]
  have next (l : ℝ) (hl : l ∈ L) (m : ℝ) (hm : m ∈ M) :
      ∃ y ∈ R, m+(m-l) ≤ y ∧ y ≤ t+(m-l) := by
    obtain ⟨j,hj,hit,e⟩ := grid l hl m hm
    obtain ⟨pos,up⟩ := h j
    obtain ⟨lo,hi,_⟩ := cross (p j) (d j) (x+2*N) pos
    let u := prev (p j) (d j) (x+2*N)
    have low : x+N < u := by unfold u; linarith
    have mid : u ∈ M := by
      have ua : u ∈ A := mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
        ⟨by simp [edge,u],show u < x+3*N by unfold u; linarith⟩⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ua,not_le.mpr low⟩,lo⟩
    have ut : u ≤ t := le_max' _ _ mid
    have mu : m ≤ u := by
      obtain ⟨z,hz⟩ := hit
      have mz := (mem_filter.mp hm).2
      have q : z ≤ ⌊(x+2*N-p j)/d j⌋ :=
        Int.le_floor.mpr ((le_div_iff₀ pos).mpr (by linarith))
      unfold u prev
      linarith [mul_le_mul_of_nonneg_right (Int.cast_le.mpr q : (z : ℝ) ≤ _) pos.le]
    have top : u+d j < x+3*N := by linarith
    have ya : u+d j ∈ A := mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
      ⟨by simp [edge,u],top⟩⟩
    have yr : u+d j ∈ R := mem_filter.mpr
      ⟨mem_filter.mpr ⟨ya,not_le.mpr (by linarith)⟩,not_le.mpr hi⟩
    exact ⟨_,yr,by linarith,by linarith⟩
  obtain ⟨v,hv,nv⟩ := below M t ht (by omega)
  have vt : v < t := lt_of_le_of_ne (le_max' _ _ hv) nv
  obtain ⟨u,hu,lu,uu⟩ := next b hb v hv
  obtain ⟨w,hw,lw,uw⟩ := next b hb t ht
  obtain ⟨z,hz,lz,uz⟩ := next a ha t ht
  have uw' : u < w := by linarith
  have wz : w < z := by linarith
  have sub : ({u,w,z} : Finset ℝ) ⊆ R := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  have c := card_le_card sub
  simp [uw'.ne,wz.ne,(uw'.trans wz).ne,rc] at c

theorem two_cuts (hd : Function.Injective d) (h : ∀ i, 0 < d i ∧ d i ≤ N)
    (U : Finset ι) :
    8 * U.card ≤ (U.biUnion (menu x N p d)).card ^ 2 + 4 :=
  (cut_pair x N p d hd h U).1

theorem through_ten (m : ℕ) (hm : m ≤ 10) : Good m := by
  intro x N _ p d hd h
  suffices hh : ∃ f, Function.Injective f ∧ ∀ i, f i ∈ menu x N p d i by
    obtain ⟨f,hf,mem⟩ := hh
    exact ⟨f,hf,fun i => sound x N p d h i _ (mem i)⟩
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro U
  have b := two_cuts x N p d hd h U
  have u : U.card ≤ m := by simpa using card_le_univ U
  by_contra! lt
  have small : U.card ≤ 9 := by
    have := (cut_pair x N p d hd h U).2
    omega
  generalize (U.biUnion (menu x N p d)).card = n at b lt
  have : n ≤ 8 := by omega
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
    (h : (r-1)^2+4 < 8*m) (u : k ≤ m) (v : 8*k ≤ b^2+4) :
    k ≤ b + (m-r) := by
  by_contra! small
  have big : 8 ≤ b := by
    by_contra! e
    interval_cases b <;> norm_num at v <;> omega
  have a : b + (m-k) ≤ r-1 := by omega
  have sq := Nat.pow_le_pow_left a 2
  have mk : m = k + (m-k) := by omega
  nlinarith [Nat.mul_le_mul_right (m-k) big]

/-- A partial transversal represented by the indices which receive real points. -/
theorem rank_bound (m r : ℕ) (hr : r ≤ m) (h : (r-1)^2+4 < 8*m)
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
    exact deficiency m r _ _ hr h (by simpa using card_le_univ U) (two_cuts x N p d hd step U)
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
end Phase
end

noncomputable section
open Finset
namespace Phase

/-- A small set covering *every* eligible point of a subfamily. -/
def Obstruction (m : ℕ) : Prop :=
  ∃ (x N : ℝ) (p d : Fin m → ℝ) (U : Finset (Fin m)) (A : Finset ℝ),
    0 < N ∧ Function.Injective d ∧ (∀ i, 0 < d i ∧ d i ≤ N) ∧
    11 ≤ U.card ∧ A.card + 1 = U.card ∧ 8 * U.card ≤ A.card ^ 2 + 4 ∧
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
      have bound := two_cuts x N p d hd h U
      change 8 * U.card ≤ B.card ^ 2 + 4 at bound
      by_cases le : U.card ≤ B.card
      · exact ⟨B,le,inside⟩
      have big : 10 ≤ U.card := by
        by_contra! v
        generalize B.card = n at le bound
        have : n ≤ 8 := by omega
        interval_cases n <;> norm_num at bound <;> omega
      have lower : 10 ≤ B.card := by
        by_cases eq : U.card = 10
        · exact (cut_pair x N p d hd h U).2 eq
        have up : 11 ≤ U.card := by omega
        by_contra! e
        generalize B.card = n at e bound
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
          have sq : 8 * V.card ≤ A.card ^ 2 + 4 := by
            have : B.card ^ 2 ≤ A.card ^ 2 := Nat.pow_le_pow_left (by omega) _
            omega
          have large : 11 ≤ V.card := by omega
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
theorem Phase.bounds : (∀ m ≤ 10, Phase.Good m) ∧ ¬ Phase.Good 17 :=
  ⟨Phase.through_ten, Phase.seventeen⟩

#print axioms Phase.bounds
#print axioms Phase.rank_bound
#print axioms Phase.exact_obstruction

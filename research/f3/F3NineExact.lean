import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace Erdos650Three

open Finset
open scoped BigOperators

def first (t a : ℕ) := (t/a+1)*a

theorem first_bounds {t a : ℕ} (ha : 0<a) :
    t < first t a ∧ first t a ≤ t+a := by
  have h := Nat.mod_add_div t a
  have hlt := Nat.mod_lt t ha
  unfold first
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (t/a) a]
  omega

def good (t N a : ℕ) : Prop :=
  N<2*a ∧ a<N ∧ t+3*N≤first t a+3*a

instance (t N a : ℕ) : Decidable (good t N a) := by
  unfold good
  infer_instance

def count (t N a : ℕ) : ℕ :=
  if a=N then 2
  else if 2*a<N then 6
  else if 2*a=N then 5
  else if first t a+3*a<t+3*N then 4 else 3

def cost (t N a : ℕ) :=
  count t N a-1 + if N<2*a then count t N a-2 else 0

theorem count_spec {t N a : ℕ} (ha : 0<a) (haN : a≤N) :
    2≤count t N a ∧ count t N a≤6 ∧
    first t a+(count t N a-1)*a<t+3*N := by
  have hb := first_bounds (t:=t) ha
  unfold count
  split_ifs <;> simp_all <;> omega

theorem cost_lower {t N a : ℕ} (ha : 0<a) (_haN : a≤N) :
    3 ≤ cost t N a + (if a=N then 2 else 0) := by
  unfold cost count
  split_ifs <;> omega

theorem cost_refined {t N a : ℕ} (ha : 0<a) (_haN : a≤N) :
    3 + (if good t N a then 0 else 2) ≤
      cost t N a+(if a=N then 4 else 0)+(if 2*a=N then 1 else 0) := by
  unfold cost count good
  split_ifs <;> omega

def edge (t N a j : ℕ) : ℕ × ℕ :=
  if j<count t N a-1 then (first t a+j*a, first t a+(j+1)*a)
  else let i:=j-(count t N a-1)
       (first t a+i*a, first t a+(i+2)*a)

theorem edge_spec {t N a j : ℕ} (ha : 0<a) (haN : a≤N)
    (hj : j<cost t N a) :
    let e := edge t N a j
    t<e.1 ∧ e.1<e.2 ∧ e.2<t+3*N ∧ a∣e.1 ∧ a∣e.2 ∧
      (if j<count t N a-1 then e.2-e.1=a else N<2*a ∧ e.2-e.1=2*a) := by
  have hb := first_bounds (t:=t) ha
  obtain ⟨hc,hc6,hend⟩ := count_spec (t:=t) ha haN
  have hdiv : a∣first t a := Nat.dvd_mul_left _ _
  unfold edge
  split_ifs with h
  · have hle := Nat.mul_le_mul_right a (show j+1≤count t N a-1 by omega)
    have hp := Nat.mul_lt_mul_of_pos_right (show j<j+1 by omega) ha
    have hgap : (j+1)*a=j*a+a := by rw [Nat.add_mul,Nat.one_mul]
    exact ⟨by omega,by omega,by omega,Nat.dvd_add hdiv (Nat.dvd_mul_left _ _),
      Nat.dvd_add hdiv (Nat.dvd_mul_left _ _),by omega⟩
  · have hw : N<2*a := by
      by_contra hn
      simp [cost,hn] at hj
      omega
    have hj' : j-(count t N a-1)+2≤count t N a-1 := by
      simp [cost,hw] at hj
      omega
    have hle := Nat.mul_le_mul_right a hj'
    have hp := Nat.mul_lt_mul_of_pos_right
      (show j-(count t N a-1)<j-(count t N a-1)+2 by omega) ha
    have hgap : (j-(count t N a-1)+2)*a=(j-(count t N a-1))*a+2*a := by
      rw [Nat.add_mul]
    dsimp
    exact ⟨by omega,by omega,by omega,Nat.dvd_add hdiv (Nat.dvd_mul_left _ _),
      Nat.dvd_add hdiv (Nat.dvd_mul_left _ _),hw,by omega⟩

theorem edge_inj {t N a b i j : ℕ} (ha : 0<a) (hb : 0<b)
    (haN : a≤N) (hbN : b≤N) (hi : i<cost t N a) (hj : j<cost t N b)
    (h : edge t N a i=edge t N b j) : a=b ∧ i=j := by
  have hA := (edge_spec ha haN hi).2.2.2.2.2
  have hB := (edge_spec hb hbN hj).2.2.2.2.2
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  by_cases hia : i<count t N a-1 <;> by_cases hjb : j<count t N b-1
  · simp [hia,hjb] at hA hB
    have hab : a=b := by omega
    have hf : first t a+i*a=first t b+j*b := by
      simpa [edge,hia,hjb] using h1
    rw [←hab] at hf
    exact ⟨hab,Nat.eq_of_mul_eq_mul_right ha (by omega)⟩
  · simp [hia,hjb] at hA hB
    omega
  · simp [hia,hjb] at hA hB
    omega
  · simp [hia,hjb] at hA hB
    have hab : a=b := by omega
    have hf : first t a+(i-(count t N a-1))*a=
        first t b+(j-(count t N b-1))*b := by
      simpa [edge,hia,hjb] using h1
    rw [←hab] at hf hjb
    have hsub := Nat.eq_of_mul_eq_mul_right ha (show
      (i-(count t N a-1))*a=(j-(count t N a-1))*a by omega)
    exact ⟨hab,by omega⟩

def neighbors (t N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun a => (Ioo t (t+3*N)).filter (fun b => a∣b)

theorem pair_budget (t N : ℕ) (S : Finset ℕ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) :
    (∑ a∈S,cost t N a) ≤ (neighbors t N S).card.choose 2 := by
  let E := fun a => (range (cost t N a)).image (edge t N a)
  have hcard : ∀ a∈S, (E a).card=cost t N a := by
    intro a ha
    dsimp [E]
    rw [card_image_of_injOn]
    · simp
    · intro i hi j hj he
      exact (edge_inj (hS a ha).1 (hS a ha).1 (hS a ha).2 (hS a ha).2
        (mem_range.mp hi) (mem_range.mp hj) he).2
  have hdisj : (↑S : Set ℕ).PairwiseDisjoint E := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e he hbe
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,heq⟩ := mem_image.mp hbe
    exact hab (edge_inj (hS a ha).1 (hS b hb).1 (hS a ha).2 (hS b hb).2
      (mem_range.mp hi) (mem_range.mp hj) heq.symm).1
  have hsub : S.biUnion E ⊆
      ((neighbors t N S) ×ˢ (neighbors t N S)).filter (fun e => e.1<e.2) := by
    intro e he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := edge_spec (hS a ha).1 (hS a ha).2 (mem_range.mp hj)
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_,?_⟩,h2⟩
    · exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_Ioo.mpr ⟨h1,by omega⟩,h4⟩⟩
    · exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,h3⟩,h5⟩⟩
  have hle := card_le_card hsub
  rw [card_biUnion hdisj,card_product_filter_lt] at hle
  simpa only [Finset.sum_congr rfl hcard] using hle

theorem good_thirds {t N a : ℕ} (ha : 0<a) (hg : good t N a) :
    t<first t a ∧ first t a≤t+N ∧
    t+N<first t a+a ∧ first t a+a≤t+2*N ∧
    t+2*N<first t a+2*a ∧ first t a+2*a<t+3*N := by
  obtain ⟨hwide,haN,hout⟩ := hg
  have hb := first_bounds (t:=t) ha
  omega

#print axioms first_bounds
#print axioms count_spec
#print axioms cost_lower
#print axioms cost_refined
#print axioms edge_spec
#print axioms edge_inj
#print axioms pair_budget
#print axioms good_thirds


theorem indicator_sum (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    (∑ a∈S, if p a then k else 0) = (S.filter p).card*k := by
  rw [← Finset.sum_filter]
  simp

theorem one_filter (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h : ∀ a b, p a → p b → a=b) : (S.filter p).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem budget_basic (t N : ℕ) (S : Finset ℕ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) :
    3*S.card ≤ (neighbors t N S).card.choose 2+2 := by
  have h := Finset.sum_le_sum (fun a ha => cost_lower (t:=t) (hS a ha).1 (hS a ha).2)
  have hpen := one_filter S (fun a => a=N) (by intro a b ha hb; omega)
  rw [Finset.sum_const,Finset.sum_add_distrib,indicator_sum] at h
  simp at h
  have hb := pair_budget t N S hS
  omega

theorem budget_refined (t N : ℕ) (S : Finset ℕ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) :
    3*S.card+2*(S.filter (fun a => ¬good t N a)).card ≤
      (neighbors t N S).card.choose 2+5 := by
  have h := Finset.sum_le_sum (fun a ha => cost_refined (t:=t) (hS a ha).1 (hS a ha).2)
  have hN := one_filter S (fun a => a=N) (by intro a b ha hb; omega)
  have hhalf := one_filter S (fun a => 2*a=N) (by intro a b ha hb; omega)
  have he : ∀ a : ℕ, (if good t N a then 0 else 2) = if ¬good t N a then 2 else 0 := by
    intro a
    by_cases h : good t N a <;> simp [h]
  simp_rw [he] at h
  rw [Finset.sum_add_distrib,Finset.sum_const,indicator_sum,
    Finset.sum_add_distrib,Finset.sum_add_distrib,indicator_sum,indicator_sum] at h
  simp at h
  have hb := pair_budget t N S hS
  omega

theorem small_thirds {l m r : ℕ} (ht : l+m+r≤8)
    (h1 : 6≤l*m) (h2 : 6≤m*r) (h3 : 6≤l*r) :
    (l=2 ∧ m=3 ∧ r=3) ∨ (l=3 ∧ m=2 ∧ r=3) ∨
      (l=3 ∧ m=3 ∧ r=2) := by
  have hl : l≤8 := by omega
  have hm : m≤8 := by omega
  interval_cases l <;> interval_cases m <;> omega

theorem four_le {C : Finset ℤ} {x y z w : ℤ}
    (hx : x∈C) (hy : y∈C) (hz : z∈C) (hw : w∈C)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) : 4≤C.card := by
  have hsub : ({x,y,z,w}:Finset ℤ)⊆C := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have hcard : ({x,y,z,w}:Finset ℤ).card=4 := by
    have h1 : x≠y := by omega
    have h2 : x≠z := by omega
    have h3 : x≠w := by omega
    have h4 : y≠z := by omega
    have h5 : y≠w := by omega
    have h6 : z≠w := by omega
    simp [h1,h2,h3,h4,h5,h6]
  simpa [hcard] using card_le_card hsub

theorem grid_four {X Y Z : Finset ℤ}
    (hsize : (X.card=2 ∧ Y.card=3) ∨ (X.card=3 ∧ Y.card=2))
    (hall : ∀ x∈X, ∀ y∈Y, 2*y-x∈Z) : 4≤Z.card := by
  rcases hsize with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · let x := X.orderEmbOfFin hx
    let y := Y.orderEmbOfFin hy
    have hx0 := X.orderEmbOfFin_mem hx 0
    have hx1 := X.orderEmbOfFin_mem hx 1
    have hy0 := Y.orderEmbOfFin_mem hy 0
    have hy1 := Y.orderEmbOfFin_mem hy 1
    have hy2 := Y.orderEmbOfFin_mem hy 2
    have hxx : x 0<x 1 := x.strictMono (by decide)
    have hyy : y 0<y 1 := y.strictMono (by decide)
    have hzz : y 1<y 2 := y.strictMono (by decide)
    exact four_le (hall _ hx1 _ hy0) (hall _ hx0 _ hy0) (hall _ hx0 _ hy1)
      (hall _ hx0 _ hy2) (by change 2*y 0-x 1<2*y 0-x 0; omega)
      (by change 2*y 0-x 0<2*y 1-x 0; omega)
      (by change 2*y 1-x 0<2*y 2-x 0; omega)
  · let x := X.orderEmbOfFin hx
    let y := Y.orderEmbOfFin hy
    have hx0 := X.orderEmbOfFin_mem hx 0
    have hx1 := X.orderEmbOfFin_mem hx 1
    have hx2 := X.orderEmbOfFin_mem hx 2
    have hy0 := Y.orderEmbOfFin_mem hy 0
    have hy1 := Y.orderEmbOfFin_mem hy 1
    have hxx : x 0<x 1 := x.strictMono (by decide)
    have hyy : x 1<x 2 := x.strictMono (by decide)
    have hzz : y 0<y 1 := y.strictMono (by decide)
    exact four_le (hall _ hx2 _ hy0) (hall _ hx1 _ hy0) (hall _ hx0 _ hy0)
      (hall _ hx0 _ hy1) (by change 2*y 0-x 2<2*y 0-x 1; omega)
      (by change 2*y 0-x 1<2*y 0-x 0; omega)
      (by change 2*y 0-x 0<2*y 1-x 0; omega)

theorem ap_grid {X Y Z : Finset ℤ} {G : Finset ℕ}
    (l m r : ℕ→ℤ) (hG : 6≤G.card)
    (hsize : X.card+Y.card+Z.card≤8)
    (hmem : ∀ a∈G, l a∈X ∧ m a∈Y ∧ r a∈Z ∧
      m a=l a+(a:ℤ) ∧ r a=m a+(a:ℤ)) : False := by
  classical
  have hLM : Set.InjOn (fun a => (l a,m a)) ↑G := by
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have h3 := (hmem a ha).2.2.2.1
    have h4 := (hmem b hb).2.2.2.1
    dsimp at h1 h2
    omega
  have hRM : Set.InjOn (fun a => (r a,m a)) ↑G := by
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have h3 := (hmem a ha).2.2.2.2
    have h4 := (hmem b hb).2.2.2.2
    dsimp at h1 h2
    omega
  have hLR : Set.InjOn (fun a => (l a,r a)) ↑G := by
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have h3 := hmem a ha
    have h4 := hmem b hb
    dsimp at h1 h2
    omega
  have hsLM : G.image (fun a => (l a,m a)) ⊆ X×ˢY := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨(hmem a ha).1,(hmem a ha).2.1⟩
  have hsRM : G.image (fun a => (r a,m a)) ⊆ Z×ˢY := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨(hmem a ha).2.2.1,(hmem a ha).2.1⟩
  have hsLR : G.image (fun a => (l a,r a)) ⊆ X×ˢZ := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨(hmem a ha).1,(hmem a ha).2.2.1⟩
  have hcLM := card_le_card hsLM
  have hcRM := card_le_card hsRM
  have hcLR := card_le_card hsLR
  rw [card_image_of_injOn hLM,card_product] at hcLM
  rw [card_image_of_injOn hRM,card_product,Nat.mul_comm Z.card Y.card] at hcRM
  rw [card_image_of_injOn hLR,card_product] at hcLR
  have hs := small_thirds hsize (hG.trans hcLM) (hG.trans hcRM) (hG.trans hcLR)
  have hleft (hh : (X.card=2 ∧ Y.card=3) ∨ (X.card=3 ∧ Y.card=2))
      (hz : Z.card=3) : False := by
    have hprod : X.card*Y.card=6 := by rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2]
    have heq : G.image (fun a => (l a,m a))=X×ˢY := by
      apply eq_of_subset_of_card_le hsLM
      rw [card_image_of_injOn hLM,card_product,hprod]
      exact hG
    have hall : ∀ x∈X, ∀ y∈Y, 2*y-x∈Z := by
      intro x hx y hy
      have hm : (x,y)∈G.image (fun a => (l a,m a)) := by
        rw [heq]
        exact mem_product.mpr ⟨hx,hy⟩
      obtain ⟨a,ha,he⟩ := mem_image.mp hm
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp at h1 h2
      have hR := hmem a ha
      have : 2*y-x=r a := by omega
      rw [this]
      exact hR.2.2.1
    have := grid_four hh hall
    omega
  rcases hs with ⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩
  · exact hleft (Or.inl ⟨hx,hy⟩) hz
  · exact hleft (Or.inr ⟨hx,hy⟩) hz
  · have heq : G.image (fun a => (r a,m a))=Z×ˢY := by
      apply eq_of_subset_of_card_le hsRM
      rw [card_image_of_injOn hRM,card_product,hz,hy]
      exact hG
    have hall : ∀ z∈Z, ∀ y∈Y, 2*y-z∈X := by
      intro z hz' y hy'
      have hm : (z,y)∈G.image (fun a => (r a,m a)) := by
        rw [heq]
        exact mem_product.mpr ⟨hz',hy'⟩
      obtain ⟨a,ha,he⟩ := mem_image.mp hm
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp at h1 h2
      have hR := hmem a ha
      have : 2*y-z=l a := by omega
      rw [this]
      exact hR.1
    have := grid_four (Or.inl ⟨hz,hy⟩) hall
    omega

#print axioms indicator_sum
#print axioms one_filter
#print axioms budget_basic
#print axioms budget_refined
#print axioms small_thirds
#print axioms four_le
#print axioms grid_four
#print axioms ap_grid



theorem obstruction_nine {s g : ℕ} (hs : s≤9) (hbad : g<s)
    (hb : 3*s≤g.choose 2+2) : s=9 ∧ g=8 := by
  have hg : g≤8 := by omega
  interval_cases g <;> norm_num [Nat.choose_two_right] at * <;> omega

theorem neighbor_hall (t N : ℕ) (S : Finset ℕ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hs : S.card≤9) :
    S.card≤(neighbors t N S).card := by
  by_contra hbad
  let H := neighbors t N S
  have hb := budget_basic t N S hS
  change ¬S.card≤H.card at hbad
  change 3*S.card≤H.card.choose 2+2 at hb
  have hh : H.card<S.card := by omega
  obtain ⟨hs9,hH⟩ := obstruction_nine hs hh hb
  have hr := budget_refined t N S hS
  change 3*S.card+2*(S.filter (fun a => ¬good t N a)).card≤H.card.choose 2+5 at hr
  rw [hs9,hH] at hr
  norm_num [Nat.choose_two_right] at hr
  let G := S.filter (good t N)
  have hcount := Finset.card_filter_add_card_filter_not (s:=S) (good t N)
  have hG : 6≤G.card := by
    change G.card+(S.filter (fun a => ¬good t N a)).card=S.card at hcount
    rw [hs9] at hcount
    omega
  let X0 := H.filter (fun b => b≤t+N)
  let T0 := H.filter (fun b => ¬b≤t+N)
  let Y0 := T0.filter (fun b => b≤t+2*N)
  let Z0 := T0.filter (fun b => ¬b≤t+2*N)
  let X := X0.image (fun b : ℕ => (b:ℤ))
  let Y := Y0.image (fun b : ℕ => (b:ℤ))
  let Z := Z0.image (fun b : ℕ => (b:ℤ))
  have h1 : X0.card+T0.card=H.card := Finset.card_filter_add_card_filter_not _
  have h2 : Y0.card+Z0.card=T0.card := Finset.card_filter_add_card_filter_not _
  have hinj : Function.Injective (fun b : ℕ => (b:ℤ)) := by
    intro a b h
    exact Int.ofNat.inj h
  have hx : X.card=X0.card := card_image_of_injective _ hinj
  have hy : Y.card=Y0.card := card_image_of_injective _ hinj
  have hz : Z.card=Z0.card := card_image_of_injective _ hinj
  have hsize : X.card+Y.card+Z.card≤8 := by omega
  apply ap_grid (X:=X) (Y:=Y) (Z:=Z) (G:=G)
    (fun a => (first t a:ℤ)) (fun a => ((first t a+a:ℕ):ℤ))
    (fun a => ((first t a+2*a:ℕ):ℤ)) hG hsize
  intro a ha
  obtain ⟨haS,hgood⟩ := mem_filter.mp ha
  obtain ⟨hlo,hx1,hy0,hy1,hz0,hhi⟩ := good_thirds (hS a haS).1 hgood
  have hdiv : a∣first t a := Nat.dvd_mul_left _ _
  have hmem (b : ℕ) (hl : t<b) (hu : b<t+3*N) (hd : a∣b) : b∈H :=
    mem_biUnion.mpr ⟨a,haS,mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,hu⟩,hd⟩⟩
  have hX : first t a∈X0 := mem_filter.mpr ⟨hmem _ hlo (by omega) hdiv,hx1⟩
  have hY : first t a+a∈Y0 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hmem _ (by omega) (by omega)
      (Nat.dvd_add hdiv (Nat.dvd_refl _)),by omega⟩,hy1⟩
  have hZ : first t a+2*a∈Z0 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hmem _ (by omega) hhi
      (Nat.dvd_add hdiv (Nat.dvd_mul_left _ _)),by omega⟩,by omega⟩
  exact ⟨mem_image.mpr ⟨_,hX,rfl⟩,mem_image.mpr ⟨_,hY,rfl⟩,
    mem_image.mpr ⟨_,hZ,rfl⟩,by simp,by simp [Nat.cast_add, Nat.cast_mul]; omega⟩

theorem perfect_match_discrete (t N : ℕ) (A : Finset ℕ)
    (hA : ∀ a∈A, 0<a ∧ a≤N) (hm : A.card≤9) :
    ∃ f : (↥A)→ℕ, Function.Injective f ∧
      ∀ a, a.val∣f a ∧ t<f a ∧ f a<t+3*N := by
  let T : (↥A)→Finset ℕ := fun a =>
    (Ioo t (t+3*N)).filter (fun b => a.val∣b)
  have hhall : ∀ S : Finset (↥A), S.card≤(S.biUnion T).card := by
    intro S
    let S' := S.image (fun a => a.val)
    have hcard : S'.card=S.card := card_image_of_injective _ Subtype.val_injective
    have hsub : S'⊆A := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact b.property
    have hS' : S'.card≤9 := (card_le_card hsub).trans hm
    have hc := neighbor_hall t N S' (fun a ha => hA a (hsub ha)) hS'
    have he : neighbors t N S'=S.biUnion T := by
      ext b
      constructor
      · intro hb
        obtain ⟨a,ha,hb⟩ := mem_biUnion.mp hb
        obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
        exact mem_biUnion.mpr ⟨a',ha',hb⟩
      · intro hb
        obtain ⟨a,ha,hb⟩ := mem_biUnion.mp hb
        exact mem_biUnion.mpr ⟨a.val,mem_image.mpr ⟨a,ha,rfl⟩,hb⟩
    rw [he,hcard] at hc
    exact hc
  obtain ⟨f,hinj,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hhall
  refine ⟨f,hinj,?_⟩
  intro a
  obtain ⟨hi,hd⟩ := mem_filter.mp (hmem a)
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
  exact ⟨hd,hl,hu⟩

#print axioms obstruction_nine
#print axioms neighbor_hall
#print axioms perfect_match_discrete



def Matching3 (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card=m → ∀ x : ℝ, 1≤x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i∈A) ∧ (∀ i, (b i:ℝ)∈Set.Ioo x (x+3*(N:ℝ))) ∧
      (∀ i, a i∣b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Matching3 m r}

theorem matching3_full {m : ℕ} (hm : m≤9) : Matching3 m m := by
  intro N A hA hc x hx
  have hA' : ∀ a∈A, 0<a ∧ a≤N := by
    intro a ha
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (hA ha)
    exact ⟨by omega,h2⟩
  let t := ⌊x⌋₊
  obtain ⟨f,hf,hmem⟩ := perfect_match_discrete t N A hA' (hc ▸ hm)
  let e : Fin m ≃ ↥A := Fintype.equivOfCardEq (by simp [hc])
  refine ⟨fun i => (e i).val,fun i => f (e i),
    Subtype.val_injective.comp e.injective,hf.comp e.injective,
    fun i => (e i).property,?_,fun i => (hmem (e i)).1⟩
  intro i
  have ht1 : (t:ℝ)≤x := Nat.floor_le (by linarith)
  have ht2 : x<(t:ℝ)+1 := Nat.lt_floor_add_one x
  have h1 : t+1≤f (e i) := by have := (hmem (e i)).2.1; omega
  have h1' : (t:ℝ)+1≤(f (e i):ℝ) := by exact_mod_cast h1
  have h2 : (f (e i):ℝ)<(t:ℝ)+3*(N:ℝ) := by exact_mod_cast (hmem (e i)).2.2
  exact ⟨by linarith,by linarith⟩

theorem matching3_le {m r : ℕ} (hr : Matching3 m r) : r≤m := by
  obtain ⟨a,b,ha,hb,haA,_,_⟩ := hr m (Finset.Icc 1 m) (by simp)
    (by simp) 1 (by norm_num)
  let f : Fin r → ↥(Finset.Icc 1 m) := fun i => ⟨a i,haA i⟩
  have hinj : Function.Injective f := by
    intro i j h
    exact ha (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

theorem f3_eq_self {m : ℕ} (hm : m≤9) : f3 m=m := by
  unfold f3
  apply le_antisymm
  · exact csSup_le' (fun r hr => matching3_le hr)
  · exact le_csSup ⟨m,fun r hr => matching3_le hr⟩ (matching3_full hm)

theorem f3_nine : f3 9=9 := f3_eq_self (by decide)

#print axioms matching3_full
#print axioms matching3_le
#print axioms f3_eq_self
#print axioms f3_nine

end Erdos650Three

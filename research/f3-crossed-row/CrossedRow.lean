import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650CrossedRow
open Finset
open scoped BigOperators

/-- A collision between the sums of two rows consumes an absent crossed cell
if the selected differences are distinct. The count is over actual sets. -/
theorem row_budget (B C U V : Finset ℤ) (a b : ℤ)
    (hU : U ⊆ B) (hV : V ⊆ B)
    (hu : ∀ u ∈ U, a+u ∈ C) (hv : ∀ v ∈ V, b+v ∈ C)
    (hd : ∀ u ∈ U, ∀ v ∈ V, a-u ≠ b-v) :
    2 * (U.card + V.card) ≤ C.card + 2 * B.card := by
  classical
  let X := U.image (fun u => a+u)
  let Y := V.image (fun v => b+v)
  let D := (B \ U).image (fun v => b+v)
  let E := (B \ V).image (fun u => a+u)
  have hx : X.card = U.card :=
    Finset.card_image_of_injective _ (by intro u v h; change a+u=a+v at h; omega)
  have hy : Y.card = V.card :=
    Finset.card_image_of_injective _ (by intro u v h; change b+u=b+v at h; omega)
  have hsX : X ⊆ C := by
    intro z hz
    obtain ⟨u,hm,rfl⟩ := Finset.mem_image.mp hz
    exact hu u hm
  have hsY : Y ⊆ C := by
    intro z hz
    obtain ⟨v,hm,rfl⟩ := Finset.mem_image.mp hz
    exact hv v hm
  have hcross : X ∩ Y ⊆ D ∪ E := by
    intro z hz
    obtain ⟨u,hu',he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
    obtain ⟨v,hv',hf⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
    by_cases h : v ∈ U
    · have hn : u ∉ V := by
        intro hm
        exact hd v h u hm (by omega)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨u,Finset.mem_sdiff.mpr ⟨hU hu',hn⟩,he⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨v,Finset.mem_sdiff.mpr ⟨hV hv',h⟩,hf⟩))
  have huc := Finset.card_le_card (Finset.union_subset hsX hsY)
  have hic := (Finset.card_le_card hcross).trans (Finset.card_union_le D E)
  have hD : D.card ≤ (B \ U).card := Finset.card_image_le
  have hE : E.card ≤ (B \ V).card := Finset.card_image_le
  have hdU := Finset.card_sdiff_add_card_eq_card hU
  have hdV := Finset.card_sdiff_add_card_eq_card hV
  have hp := Finset.card_union_add_card_inter X Y
  omega

/-- The general two-row restriction for a restricted sum/difference grid. -/
theorem grid_row_budget (A B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (_hsub : P ⊆ A ×ˢ B)
    (hsum : ∀ p ∈ P, p.1+p.2 ∈ C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ)))
    (a b : ℤ) (hab : a ≠ b) :
    2 * ((B.filter fun y => (a,y) ∈ P).card +
         (B.filter fun y => (b,y) ∈ P).card) ≤ C.card+2*B.card := by
  apply row_budget B C _ _ a b (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · intro u hu
    exact hsum (a,u) (Finset.mem_filter.mp hu).2
  · intro v hv
    exact hsum (b,v) (Finset.mem_filter.mp hv).2
  · intro u hu v hv he
    have hh := hdiff (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      (show (a,u).1-(a,u).2=(b,v).1-(b,v).2 from he)
    exact hab (congrArg Prod.fst hh)

/-- All row sums inject into the output set. -/
theorem grid_row_cap (B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hsum : ∀ p ∈ P, p.1+p.2 ∈ C) (a : ℤ) :
    (B.filter fun y => (a,y) ∈ P).card ≤ C.card := by
  let U := B.filter fun y => (a,y) ∈ P
  have he : U.image (fun y => a+y) ⊆ C := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hsum (a,y) (Finset.mem_filter.mp hy).2
  have hh := Finset.card_le_card he
  rw [Finset.card_image_of_injective _ (by intro u v h; change a+u=a+v at h; omega)] at hh
  exact hh

theorem grid_card_le_rows (A B : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hsub : P ⊆ A ×ˢ B) :
    P.card ≤ ∑ a ∈ A, (B.filter fun y => (a,y) ∈ P).card := by
  classical
  let row (a : ℤ) := B.filter fun y => (a,y) ∈ P
  have hcov : P ⊆ A.biUnion (fun a => (row a).image (fun y => (a,y))) := by
    intro p hp
    have hh := Finset.mem_product.mp (hsub hp)
    exact Finset.mem_biUnion.mpr ⟨p.1,hh.1,Finset.mem_image.mpr
      ⟨p.2,Finset.mem_filter.mpr ⟨hh.2,hp⟩,Prod.eta _⟩⟩
  apply (Finset.card_le_card hcov).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro a _
  exact Finset.card_image_le

/-- Three rows with four columns and four possible sums: at most nine cells. -/
theorem grid_three_four_four (A B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (ha : A.card=3) (hb : B.card=4) (hc : C.card=4)
    (hsub : P ⊆ A ×ˢ B)
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    P.card ≤ 9 := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hA⟩ := Finset.card_eq_three.mp ha
  have h1 := grid_row_budget A B C P hsub hsum hdiff a b hab
  have h2 := grid_row_budget A B C P hsub hsum hdiff a c hac
  have h3 := grid_row_budget A B C P hsub hsum hdiff b c hbc
  have hs := grid_card_le_rows A B P hsub
  rw [hA] at hs
  simp [hab,hac,hbc] at hs
  omega

/-- Four rows and columns, with three sums: no two rows can both have
three cells; the row caps therefore give nine. -/
theorem grid_four_four_three (A B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (ha : A.card=4) (hb : B.card=4) (hc : C.card=3)
    (hsub : P ⊆ A ×ˢ B)
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    P.card ≤ 9 := by
  classical
  let row (a : ℤ) := (B.filter fun y => (a,y) ∈ P).card
  have hr (a : ℤ) : row a ≤ 3 := by
    have hh := grid_row_cap B C P hsum a
    change row a ≤ C.card at hh
    omega
  have hs : P.card ≤ ∑ a ∈ A, row a := grid_card_le_rows A B P hsub
  by_cases hex : ∃ a∈A, row a=3
  · obtain ⟨a,ha',hrow⟩ := hex
    have ho (b : ℤ) (hb' : b∈A.erase a) : row b ≤ 2 := by
      have hne := (Finset.mem_erase.mp hb').1
      have hh := grid_row_budget A B C P hsub hsum hdiff a b (Ne.symm hne)
      change 2*(row a+row b) ≤ C.card+2*B.card at hh
      omega
    have hsum' : (∑ b ∈ A.erase a, row b) ≤ (A.erase a).card*2 := by
      calc
        _ ≤ ∑ b ∈ A.erase a, 2 := Finset.sum_le_sum ho
        _ = _ := by simp
    have hcard := Finset.card_erase_of_mem ha'
    have heq := Finset.sum_erase_add (s:=A) row ha'
    omega
  · have ho (a : ℤ) (ha' : a∈A) : row a ≤ 2 := by
      have hh := hr a
      by_contra! hn
      exact hex ⟨a,ha',by omega⟩
    have hsum' : (∑ a ∈ A, row a) ≤ A.card*2 := by
      calc
        _ ≤ ∑ a ∈ A, 2 := Finset.sum_le_sum ho
        _ = _ := by simp
    omega

#print axioms row_budget
#print axioms grid_row_budget
#print axioms grid_row_cap
#print axioms grid_card_le_rows
#print axioms grid_three_four_four
#print axioms grid_four_four_three

/-- Endpoint-pair coordinates convert APs to a restricted sum/difference grid:
sum = twice midpoint, difference = twice the signed step. -/
theorem ap_eleven_capacity (X Y Z : Finset ℤ) (P : Finset (ℤ × ℤ))
    (htotal : X.card+Y.card+Z.card≤11)
    (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p∈P, 2*p.2-p.1∈Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ))) :
    P.card≤9 := by
  classical
  let f (p : ℤ × ℤ) := (p.1,2*p.2-p.1)
  let g (p : ℤ × ℤ) := (p.2,2*p.2-p.1)
  have hf : Function.Injective f := by
    intro p q he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [f] at h1 h2
    exact Prod.ext h1 (by omega)
  have hg : Function.Injective g := by
    intro p q he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [g] at h1 h2
    exact Prod.ext (by omega) h1
  have hfs : P.image f ⊆ X ×ˢ Z := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).1,hAP p hp⟩
  have hgs : P.image g ⊆ Y ×ˢ Z := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).2,hAP p hp⟩
  have hXY : P.card≤X.card*Y.card := by
    simpa using Finset.card_le_card hsub
  have hXZ : P.card≤X.card*Z.card := by
    have hh := Finset.card_le_card hfs
    rwa [Finset.card_image_of_injective _ hf,Finset.card_product] at hh
  have hYZ : P.card≤Y.card*Z.card := by
    have hh := Finset.card_le_card hgs
    rwa [Finset.card_image_of_injective _ hg,Finset.card_product] at hh
  let Q := P.image f
  let C := Y.image (fun y => 2*y)
  have hC : C.card=Y.card :=
    Finset.card_image_of_injective _ (by intro u v h; change 2*u=2*v at h; omega)
  have hQ : Q.card=P.card := Finset.card_image_of_injective _ hf
  have hs : ∀ q∈Q, q.1+q.2∈C := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨p.2,(Finset.mem_product.mp (hsub hp)).2,by dsimp [f]; omega⟩
  have hd : Set.InjOn (fun q : ℤ × ℤ => q.1-q.2) (Q : Set (ℤ × ℤ)) := by
    intro q hq r hr he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    have hpq : p=u := hgap hp hu (by
      change p.2-p.1=u.2-u.1
      dsimp [f] at he
      omega)
    exact congrArg f hpq
  by_contra! hbad
  have hx : X.card≤11 := by omega
  have hy : Y.card≤11 := by omega
  have hcases : (X.card=3 ∧ Y.card=4 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=3 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=4 ∧ Z.card=3) := by
    interval_cases X.card <;> interval_cases Y.card <;> omega
  rcases hcases with h|h|h
  · have hh := grid_three_four_four X Z C Q h.1 h.2.2 (by omega) hfs hs hd
    omega
  · have hh := grid_four_four_three X Z C Q h.1 h.2.2 (by omega) hfs hs hd
    omega
  · let R := Q.image Prod.swap
    have hR : R.card=Q.card := Finset.card_image_of_injective _ (by
      intro p q he
      have hh := congrArg Prod.swap he
      simpa using hh)
    have hRs : R ⊆ Z ×ˢ X := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      have hh := Finset.mem_product.mp (hfs hq)
      exact Finset.mem_product.mpr ⟨hh.2,hh.1⟩
    have hsum : ∀ r∈R, r.1+r.2∈C := by
      intro r hr
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
      simpa [add_comm] using hs q hq
    have hdiff : Set.InjOn (fun q : ℤ × ℤ => q.1-q.2) (R : Set (ℤ × ℤ)) := by
      intro q hq r hr he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
      have hpq : p=u := hd hp hu (by
        change p.1-p.2=u.1-u.2
        change p.2-p.1=u.2-u.1 at he
        omega)
      exact congrArg Prod.swap hpq
    have hh := grid_three_four_four Z X C R h.2.2 h.1 (by omega) hRs hsum hdiff
    omega

/-- Twelve labels, eleven actual neighbors: this scalar gate combines
the new AP bound with the inherited slot identity. It states precisely
the extra pair bound still needed. -/
theorem twelve_cost_gate (P t r h : ℕ)
    (hr : r≤1) (hh : h≤1)
    (ht0 : r=0 → t≤9) (ht1 : r=1 → t≤6)
    (hp0 : r=0 → P≤40) (hp1 : r=1 → P≤42) :
    P+2*t+4*r+h≤59 := by
  by_cases he : r=0
  · have ht := ht0 he
    have hp := hp0 he
    omega
  · have he' : r=1 := by omega
    have ht := ht1 he'
    have hp := hp1 he'
    omega

#print axioms ap_eleven_capacity
#print axioms twelve_cost_gate

/-- Every fully selected rectangle has injective sums, since a collision
would give equal differences on the two crossed cells. -/
theorem full_rectangle_sum_injective (A B : Finset ℤ)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2)
      ((A ×ˢ B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) :
    Set.InjOn (fun p : ℤ × ℤ => p.1+p.2)
      ((A ×ˢ B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  intro p hp q hq he
  have hp' := Finset.mem_product.mp (show p∈A ×ˢ B from hp)
  have hq' := Finset.mem_product.mp (show q∈A ×ˢ B from hq)
  have h1 : (p.1,q.2)∈A ×ˢ B := Finset.mem_product.mpr ⟨hp'.1,hq'.2⟩
  have h2 : (q.1,p.2)∈A ×ˢ B := Finset.mem_product.mpr ⟨hq'.1,hp'.2⟩
  change p.1+p.2=q.1+q.2 at he
  have hcross : (p.1,q.2)=(q.1,p.2) := hdiff h1 h2 (by
    change p.1-q.2=q.1-p.2
    omega)
  have hfst := congrArg Prod.fst hcross
  have hsnd := congrArg Prod.snd hcross
  exact Prod.ext hfst hsnd.symm

/-- A restricted sum/difference grid cannot contain a full rectangle
whose area exceeds the entire permitted sum set. -/
theorem rectangle_capacity (A B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hrect : A ×ˢ B ⊆ P)
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    A.card*B.card≤C.card := by
  have hinj := full_rectangle_sum_injective A B (fun _ hu _ hv => hdiff (hrect hu) (hrect hv))
  have hsub : (A ×ˢ B).image (fun p => p.1+p.2) ⊆ C := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact hsum p (hrect hp)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj,Finset.card_product] at hc

/-- Common columns of two distinct rows are a full rectangle. -/
theorem common_column_capacity (B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ)))
    (a b : ℤ) (hab : a≠b) :
    2*((B.filter fun y => (a,y)∈P) ∩ (B.filter fun y => (b,y)∈P)).card ≤ C.card := by
  classical
  let U := (B.filter fun y => (a,y)∈P) ∩ (B.filter fun y => (b,y)∈P)
  have hr : ({a,b} : Finset ℤ) ×ˢ U ⊆ P := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases p with ⟨u,v⟩
    change u=a ∨ u=b at h1
    rcases h1 with rfl|rfl
    · exact (Finset.mem_filter.mp ha).2
    · exact (Finset.mem_filter.mp hb).2
  have hc := rectangle_capacity {a,b} U C P hr hsum hdiff
  have hcard : ({a,b} : Finset ℤ).card=2 := by simp [hab]
  rw [hcard] at hc
  exact hc

/-- Two full rows on {0,1} show why distinct differences are essential. -/
theorem rectangle_hypothesis_falsifier :
    let A : Finset ℤ := {0,1}
    let B : Finset ℤ := {0,1}
    let C : Finset ℤ := {0,1,2}
    A.card*B.card > C.card ∧
      (∀ p∈A ×ˢ B, p.1+p.2∈C) ∧
      (0,0)∈A ×ˢ B ∧ (1,1)∈A ×ˢ B ∧
      ((0,0) : ℤ × ℤ) ≠ (1,1) ∧ (0:ℤ)-0=1-1 := by decide

#print axioms full_rectangle_sum_injective
#print axioms rectangle_capacity
#print axioms common_column_capacity
#print axioms rectangle_hypothesis_falsifier
end Erdos650CrossedRow

import RankGrid
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin

set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650RankAdapter
open Finset Erdos650.RankGrid
open scoped BigOperators

noncomputable def coord (A : Finset ℤ) {k : ℕ} (h : A.card=k) (i : ℕ) : ℤ :=
  if hi : i<k then (A.orderEmbOfFin h) ⟨i,hi⟩ else 0

theorem coord_fin (A : Finset ℤ) {k : ℕ} (h : A.card=k) (i : Fin k) :
    coord A h i.val = (A.orderEmbOfFin h) i := by simp [coord,i.isLt]

theorem coord_lt {A : Finset ℤ} {k : ℕ} (h : A.card=k)
    {i j : ℕ} (hij : i<j) (hj : j<k) : coord A h i < coord A h j := by
  rw [coord, dite_eq_left (by omega : i<k),coord,dite_eq_left hj]
  exact (A.orderEmbOfFin h).strictMono (show (⟨i,by omega⟩:Fin k)<⟨j,hj⟩ from hij)

theorem coord_inj {A : Finset ℤ} {k : ℕ} (h : A.card=k)
    {i j : ℕ} (hi : i<k) (hj : j<k) (he : coord A h i=coord A h j) : i=j := by
  rw [coord,dite_eq_left hi,coord,dite_eq_left hj] at he
  exact congrArg Fin.val ((A.orderEmbOfFin h).injective he)

noncomputable def color (C : Finset ℤ) {m : ℕ} (hc : C.card=m)
    (P : Finset (ℤ×ℤ)) (a b : ℤ) : ℕ :=
  if h : (a,b)∈P ∧ a+b∈C then ((C.orderIsoOfFin hc).symm ⟨a+b,h.2⟩).val+1 else 0

theorem color_bound {C : Finset ℤ} {m : ℕ} (hc : C.card=m) (P : Finset (ℤ×ℤ)) (a b : ℤ) :
    color C hc P a b≤m := by
  unfold color
  split
  · rename_i h
    have := ((C.orderIsoOfFin hc).symm ⟨a+b,h.2⟩).isLt
    omega
  · omega

theorem color_pos {C : Finset ℤ} {m : ℕ} (hc : C.card=m) (P : Finset (ℤ×ℤ)) (a b : ℤ)
    (hs : ∀ p∈P,p.1+p.2∈C) : 0<color C hc P a b ↔ (a,b)∈P := by
  unfold color
  split
  · rename_i h
    exact ⟨fun _ => h.1,fun _ => by omega⟩
  · rename_i h
    constructor
    · omega
    · intro hp
      exact False.elim (h ⟨hp,hs (a,b) hp⟩)

theorem color_realizes {C : Finset ℤ} {m : ℕ} (hc : C.card=m) (P : Finset (ℤ×ℤ)) (a b : ℤ)
    (hpos : 0<color C hc P a b) :
    a+b=coord C hc (color C hc P a b-1) := by
  by_cases h : (a,b)∈P ∧ a+b∈C
  · simp only [color,dite_eq_left h]
    let i := (C.orderIsoOfFin hc).symm ⟨a+b,h.2⟩
    change a+b=coord C hc (i.val+1-1)
    rw [Nat.add_sub_cancel,coord_fin,←Finset.coe_orderIsoOfFin_apply]
    simp [i]
  · simp [color,h] at hpos

noncomputable def rowOf (A B C : Finset ℤ) {k m : ℕ}
    (ha : A.card=k) (hb : B.card=4) (hc : C.card=m)
    (P : Finset (ℤ×ℤ)) (i : ℕ) : Row :=
  (color C hc P (coord A ha i) (coord B hb 0),
   color C hc P (coord A ha i) (coord B hb 1),
   color C hc P (coord A ha i) (coord B hb 2),
   color C hc P (coord A ha i) (coord B hb 3))

theorem row_cell (A B C : Finset ℤ) {k m : ℕ}
    (ha : A.card=k) (hb : B.card=4) (hc : C.card=m)
    (P : Finset (ℤ×ℤ)) (i j : ℕ) (hj : j<4) :
    cell (rowOf A B C ha hb hc P i) j =
      color C hc P (coord A ha i) (coord B hb j) := by
  interval_cases j <;> rfl

theorem model_transport (A B C : Finset ℤ) {k m : ℕ}
    (ha : A.card=k) (hb : B.card=4) (hc : C.card=m)
    (P : Finset (ℤ×ℤ))
    (hs : ∀ p∈P,p.1+p.2∈C)
    (hd : Set.InjOn (fun p : ℤ×ℤ => p.1-p.2) (P:Set (ℤ×ℤ)))
    (g : List Row) (hg : g.length=k)
    (hrow : ∀ i j, i<k → j<4 → value g i j =
      color C hc P (coord A ha i) (coord B hb j)) :
    RankModel g (coord A ha) (coord B hb) (coord C hc) m := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j hi hj
    rw [hrow i j (by omega) hj]
    exact color_bound hc P _ _
  · intro i j hij hj
    exact coord_lt ha hij (by omega)
  · exact fun _ _ h1 h2 => coord_lt hb h1 h2
  · exact fun _ _ h1 h2 => coord_lt hc h1 h2
  · intro i j hi hj hpos
    rw [hrow i j (by omega) hj] at hpos ⊢
    exact color_realizes hc P _ _ hpos
  · intro i j a b hi ha' hj hb' hpos hpos' he
    rw [hrow i j (by omega) hj] at hpos
    rw [hrow a b (by omega) hb'] at hpos'
    have h1 := (color_pos hc P _ _ hs).mp hpos
    have h2 := (color_pos hc P _ _ hs).mp hpos'
    have hp := hd h1 h2 he
    exact ⟨coord_inj ha (by omega) (by omega) (congrArg Prod.fst hp),
      coord_inj hb hj hb' (congrArg Prod.snd hp)⟩

theorem coord_image (A : Finset ℤ) {k : ℕ} (ha : A.card=k) :
    (Finset.univ : Finset (Fin k)).image (fun i => coord A ha i.val)=A := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [coord_fin]
    exact A.orderEmbOfFin_mem ha i
  · intro hx
    let i := (A.orderIsoOfFin ha).symm ⟨x,hx⟩
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    rw [coord_fin,←Finset.coe_orderIsoOfFin_apply]
    simp [i]

theorem coord_sum (A : Finset ℤ) {k : ℕ} (ha : A.card=k) (f : ℤ→ℕ) :
    (∑ a∈A,f a)=∑ i:Fin k,f (coord A ha i.val) := by
  calc
    _ = ∑ a∈(Finset.univ : Finset (Fin k)).image (fun i => coord A ha i.val), f a :=
      congrArg (fun T : Finset ℤ => ∑ a∈T,f a) (coord_image A ha).symm
    _ = _ := by
      rw [Finset.sum_image]
      intro i _ j _ he
      exact Fin.ext (coord_inj ha i.isLt j.isLt he)

theorem degree_eq (A B C : Finset ℤ) {k m : ℕ}
    (ha : A.card=k) (hb : B.card=4) (hc : C.card=m)
    (P : Finset (ℤ×ℤ)) (hs : ∀ p∈P,p.1+p.2∈C) (i : ℕ) :
    degree (rowOf A B C ha hb hc P i)=
      (B.filter fun b => (coord A ha i,b)∈P).card := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,coord_sum B hb,Fin.sum_univ_four]
  have h0 := color_pos hc P (coord A ha i) (coord B hb 0) hs
  have h1 := color_pos hc P (coord A ha i) (coord B hb 1) hs
  have h2 := color_pos hc P (coord A ha i) (coord B hb 2) hs
  have h3 := color_pos hc P (coord A ha i) (coord B hb 3) hs
  unfold degree
  rw [show cols=[0,1,2,3] by decide]
  simp only [row_cell A B C ha hb hc P i 0 (by decide),
    row_cell A B C ha hb hc P i 1 (by decide),
    row_cell A B C ha hb hc P i 2 (by decide),
    row_cell A B C ha hb hc P i 3 (by decide),List.filter_cons]
  simp only [decide_eq_true_eq,h0,h1,h2,h3,Fin.val_zero,Fin.val_one]
  change _ = (if (coord A ha i,coord B hb 0)∈P then 1 else 0) +
    (if (coord A ha i,coord B hb 1)∈P then 1 else 0) +
    (if (coord A ha i,coord B hb 2)∈P then 1 else 0) +
    (if (coord A ha i,coord B hb 3)∈P then 1 else 0)
  split_ifs <;> simp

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

theorem grid_three_four_four_sharp (A B C : Finset ℤ) (P : Finset (ℤ×ℤ))
    (ha : A.card=3) (hb : B.card=4) (hc : C.card=4)
    (hsub : P⊆A×ˢB) (hs : ∀ p∈P,p.1+p.2∈C)
    (hd : Set.InjOn (fun p : ℤ×ℤ => p.1-p.2) (P:Set (ℤ×ℤ))) : P.card≤8 := by
  let row := rowOf A B C ha hb hc P
  have hM := model_transport A B C ha hb hc P hs hd [row 0,row 1,row 2] rfl (by
    intro i j hi hj
    interval_cases i <;> exact row_cell A B C ha hb hc P _ j hj)
  have hcap := rank_three_four_capacity (row 0) (row 1) (row 2) _ _ _ hM
  have hh := grid_card_le_rows A B P hsub
  rw [coord_sum A ha,Fin.sum_univ_three] at hh
  change P.card ≤ (B.filter fun y => (coord A ha 0,y)∈P).card +
    (B.filter fun y => (coord A ha 1,y)∈P).card +
    (B.filter fun y => (coord A ha 2,y)∈P).card at hh
  rw [←degree_eq A B C ha hb hc P hs 0,←degree_eq A B C ha hb hc P hs 1,
      ←degree_eq A B C ha hb hc P hs 2] at hh
  exact hh.trans hcap

theorem grid_four_four_three_sharp (A B C : Finset ℤ) (P : Finset (ℤ×ℤ))
    (ha : A.card=4) (hb : B.card=4) (hc : C.card=3)
    (hsub : P⊆A×ˢB) (hs : ∀ p∈P,p.1+p.2∈C)
    (hd : Set.InjOn (fun p : ℤ×ℤ => p.1-p.2) (P:Set (ℤ×ℤ))) : P.card≤8 := by
  let row := rowOf A B C ha hb hc P
  have hM := model_transport A B C ha hb hc P hs hd [row 0,row 1,row 2,row 3] rfl (by
    intro i j hi hj
    interval_cases i <;> exact row_cell A B C ha hb hc P _ j hj)
  have hcap := rank_four_four_capacity (row 0) (row 1) (row 2) (row 3) _ _ _ hM
  have hh := grid_card_le_rows A B P hsub
  rw [coord_sum A ha,Fin.sum_univ_four] at hh
  change P.card ≤ (B.filter fun y => (coord A ha 0,y)∈P).card +
    (B.filter fun y => (coord A ha 1,y)∈P).card +
    (B.filter fun y => (coord A ha 2,y)∈P).card +
    (B.filter fun y => (coord A ha 3,y)∈P).card at hh
  rw [←degree_eq A B C ha hb hc P hs 0,←degree_eq A B C ha hb hc P hs 1,
      ←degree_eq A B C ha hb hc P hs 2,←degree_eq A B C ha hb hc P hs 3] at hh
  exact hh.trans hcap

/-- Five strictly increasing points exhaust any inventory of at most
five points. Every rank is determined; this lets different monotone
grid paths be compared without an inverse-additive theorem. -/
theorem chain5_coords (Z : Finset ℤ) (hZ : Z.card≤5)
    (a b c d e : ℤ) (ha : a∈Z) (hb : b∈Z) (hc : c∈Z)
    (hd : d∈Z) (he : e∈Z)
    (h1 : a<b) (h2 : b<c) (h3 : c<d) (h4 : d<e) :
    coord Z rfl 0=a ∧ coord Z rfl 1=b ∧ coord Z rfl 2=c ∧
      coord Z rfl 3=d ∧ coord Z rfl 4=e := by
  let iso := Z.orderIsoOfFin (rfl : Z.card=Z.card)
  let i := iso.symm ⟨a,ha⟩
  let j := iso.symm ⟨b,hb⟩
  let k := iso.symm ⟨c,hc⟩
  let l := iso.symm ⟨d,hd⟩
  let m := iso.symm ⟨e,he⟩
  have hij : i.val<j.val := iso.symm.strictMono (show (⟨a,ha⟩:↥Z)<⟨b,hb⟩ from h1)
  have hjk : j.val<k.val := iso.symm.strictMono (show (⟨b,hb⟩:↥Z)<⟨c,hc⟩ from h2)
  have hkl : k.val<l.val := iso.symm.strictMono (show (⟨c,hc⟩:↥Z)<⟨d,hd⟩ from h3)
  have hlm : l.val<m.val := iso.symm.strictMono (show (⟨d,hd⟩:↥Z)<⟨e,he⟩ from h4)
  have hm := m.isLt
  have hi0 : i.val=0 := by omega
  have hj1 : j.val=1 := by omega
  have hk2 : k.val=2 := by omega
  have hl3 : l.val=3 := by omega
  have hm4 : m.val=4 := by omega
  have hval (v : ℤ) (hv : v∈Z) :
      coord Z rfl (iso.symm ⟨v,hv⟩).val=v := by
    rw [coord_fin,←Finset.coe_orderIsoOfFin_apply]
    simp [iso]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := hval a ha
    change coord Z rfl i.val=a at h
    rwa [hi0] at h
  · have h := hval b hb
    change coord Z rfl j.val=b at h
    rwa [hj1] at h
  · have h := hval c hc
    change coord Z rfl k.val=c at h
    rwa [hk2] at h
  · have h := hval d hd
    change coord Z rfl l.val=d at h
    rwa [hl3] at h
  · have h := hval e he
    change coord Z rfl m.val=e at h
    rwa [hm4] at h

/-- Nine APs saturating a 3x3 first/middle grid would require at least
six last coordinates if their gaps are distinct. -/
theorem full_three_three_AP (X Y Z : Finset ℤ) (P : Finset (ℤ×ℤ))
    (hx : X.card=3) (hy : Y.card=3) (hz : Z.card≤5)
    (hsub : P⊆X×ˢY) (hP : 9≤P.card)
    (hAP : ∀ p∈P,2*p.2-p.1∈Z)
    (hgap : Set.InjOn (fun p : ℤ×ℤ => p.2-p.1) (P:Set (ℤ×ℤ))) : False := by
  have he : P=X×ˢY := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_product,hx,hy]; exact hP)
  let x := coord X hx
  let y := coord Y hy
  have hx1 : x 0<x 1 := coord_lt hx (by decide) (by decide)
  have hx2 : x 1<x 2 := coord_lt hx (by decide) (by decide)
  have hy1 : y 0<y 1 := coord_lt hy (by decide) (by decide)
  have hy2 : y 1<y 2 := coord_lt hy (by decide) (by decide)
  have hp (i j : ℕ) (hi : i<3) (hj : j<3) : (x i,y j)∈P := by
    rw [he]
    apply Finset.mem_product.mpr
    refine ⟨?_,?_⟩
    · change coord X hx i∈X
      rw [coord,dite_eq_left hi]
      exact X.orderEmbOfFin_mem hx ⟨i,hi⟩
    · change coord Y hy j∈Y
      rw [coord,dite_eq_left hj]
      exact Y.orderEmbOfFin_mem hy ⟨j,hj⟩
  have hm (i j : ℕ) (hi : i<3) (hj : j<3) : 2*y j-x i∈Z :=
    hAP _ (hp i j hi hj)
  have hA := chain5_coords Z hz
    (2*y 0-x 2) (2*y 0-x 1) (2*y 0-x 0) (2*y 1-x 0) (2*y 2-x 0)
    (hm 2 0 (by decide) (by decide)) (hm 1 0 (by decide) (by decide))
    (hm 0 0 (by decide) (by decide)) (hm 0 1 (by decide) (by decide))
    (hm 0 2 (by decide) (by decide))
    (by omega) (by omega) (by omega) (by omega)
  have hB := chain5_coords Z hz
    (2*y 0-x 2) (2*y 1-x 2) (2*y 1-x 1) (2*y 1-x 0) (2*y 2-x 0)
    (hm 2 0 (by decide) (by decide)) (hm 2 1 (by decide) (by decide))
    (hm 1 1 (by decide) (by decide)) (hm 0 1 (by decide) (by decide))
    (hm 0 2 (by decide) (by decide))
    (by omega) (by omega) (by omega) (by omega)
  have hC := chain5_coords Z hz
    (2*y 0-x 2) (2*y 1-x 2) (2*y 2-x 2) (2*y 2-x 1) (2*y 2-x 0)
    (hm 2 0 (by decide) (by decide)) (hm 2 1 (by decide) (by decide))
    (hm 2 2 (by decide) (by decide)) (hm 1 2 (by decide) (by decide))
    (hm 0 2 (by decide) (by decide))
    (by omega) (by omega) (by omega) (by omega)
  have h1 := hA.2.1.symm.trans hB.2.1
  have h2 := hA.2.2.1.symm.trans hB.2.2.1
  have h3 := hA.2.2.1.symm.trans hC.2.2.1
  have hsame : y 0-x 0=y 2-x 1 := by omega
  have hd := hgap (hp 0 0 (by decide) (by decide)) (hp 1 2 (by decide) (by decide)) hsame
  have hbad := congrArg Prod.fst hd
  change x 0=x 1 at hbad
  omega

#print axioms model_transport
#print axioms degree_eq
#print axioms grid_three_four_four_sharp
#print axioms grid_four_four_three_sharp
#print axioms chain5_coords
#print axioms full_three_three_AP
end Erdos650RankAdapter

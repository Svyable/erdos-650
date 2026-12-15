import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option autoImplicit false
namespace Erdos650

/-- If a row contains all three middle coordinates, a different row
with two AP completions in the same three right coordinates forces
a repeated step. This arithmetic lemma does not assume equal spacing. -/
theorem full_row_two_hits {a b y0 y1 y2 u v : ℤ}
    (h01 : y0 < y1) (h12 : y1 < y2) (_hab : a ≠ b) (huv : u < v)
    (hu : u = y0 ∨ u = y1 ∨ u = y2)
    (hv : v = y0 ∨ v = y1 ∨ v = y2)
    (hU : 2*u-b = 2*y0-a ∨ 2*u-b = 2*y1-a ∨ 2*u-b = 2*y2-a)
    (hV : 2*v-b = 2*y0-a ∨ 2*v-b = 2*y1-a ∨ 2*v-b = 2*y2-a) :
    (u-b = y0-a ∨ u-b = y1-a ∨ u-b = y2-a) ∨
    (v-b = y0-a ∨ v-b = y1-a ∨ v-b = y2-a) := by
  rcases hu with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl <;>
    rcases hU with hU | hU | hU <;>
    rcases hV with hV | hV | hV <;> omega

/-- Selected APs have a unique gap. With three possible coordinates
in each of the three positions, at most six can be selected. -/
theorem distinct_gap_three_by_three (X Y Z : Finset ℤ)
    (hx : X.card = 3) (hy : Y.card = 3) (hz : Z.card = 3)
    (P : Finset (ℤ × ℤ)) (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p ∈ P, 2*p.2-p.1 ∈ Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ))) :
    P.card ≤ 6 := by
  classical
  let row (x : ℤ) := Y.filter fun y => (x,y) ∈ P
  have hrow (x : ℤ) : (row x).card ≤ 3 := by
    rw [← hy]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcov : P ⊆ X.biUnion (fun x => (row x).image (fun y => (x,y))) := by
    intro p hp
    have hxy := Finset.mem_product.mp (hsub hp)
    exact Finset.mem_biUnion.mpr ⟨p.1,hxy.1,Finset.mem_image.mpr
      ⟨p.2,Finset.mem_filter.mpr ⟨hxy.2,hp⟩,Prod.eta _⟩⟩
  have hsum : P.card ≤ ∑ x ∈ X, (row x).card := by
    apply (Finset.card_le_card hcov).trans
    apply (Finset.card_biUnion_le).trans
    apply Finset.sum_le_sum
    intro x hx'
    exact Finset.card_image_le
  by_contra! hbad
  obtain ⟨x0,x1,x2,h01,h02,h12,hX⟩ := Finset.card_eq_three.mp hx
  rw [hX] at hsum
  simp [Finset.sum_insert, h01,h02,h12] at hsum
  have h0 := hrow x0
  have h1 := hrow x1
  have h2 := hrow x2
  have hex : ∃ a b : ℤ, a ≠ b ∧ (row a).card = 3 ∧ 2 ≤ (row b).card := by
    by_cases ha : (row x0).card = 3
    · by_cases hb : 2 ≤ (row x1).card
      · exact ⟨x0,x1,h01,ha,hb⟩
      · exact ⟨x0,x2,h02,ha,by omega⟩
    · by_cases hb : (row x1).card = 3
      · by_cases hc : 2 ≤ (row x0).card
        · exact ⟨x1,x0,Ne.symm h01,hb,hc⟩
        · exact ⟨x1,x2,h12,hb,by omega⟩
      · exact ⟨x2,x0,Ne.symm h02,by omega,by omega⟩
  obtain ⟨a,b,hab,hfull,htwo⟩ := hex
  have hroweq : row a = Y := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by omega)
  have hall (y : ℤ) (h : y ∈ Y) : (a,y) ∈ P := by
    have hh : y ∈ row a := hroweq.symm ▸ h
    exact (Finset.mem_filter.mp hh).2
  have hZ : Y.image (fun y => 2*y-a) = Z := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz'
      obtain ⟨y,hh,rfl⟩ := Finset.mem_image.mp hz'
      exact hAP (a,y) (hall y hh)
    · rw [Finset.card_image_of_injective _ (by intro c d h; dsimp at h; omega)]
      omega
  let e := Y.orderEmbOfFin hy
  have he0 : e 0 ∈ Y := Y.orderEmbOfFin_mem hy 0
  have he1 : e 1 ∈ Y := Y.orderEmbOfFin_mem hy 1
  have he2 : e 2 ∈ Y := Y.orderEmbOfFin_mem hy 2
  have he01 : e 0 < e 1 := e.strictMono (by decide)
  have he12 : e 1 < e 2 := e.strictMono (by decide)
  have hY (y : ℤ) (hh : y ∈ Y) : y = e 0 ∨ y = e 1 ∨ y = e 2 := by
    have hrange : y ∈ Set.range e := by
      change y ∈ Set.range (Y.orderEmbOfFin hy)
      rw [Finset.range_orderEmbOfFin]
      exact hh
    obtain ⟨i,rfl⟩ := hrange
    fin_cases i <;> simp
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (row b).card)
  have hstep (w : ℤ) (hw : w ∈ row b) :
      w = e 0 ∨ w = e 1 ∨ w = e 2 := hY w (Finset.mem_filter.mp hw).1
  have hright (w : ℤ) (hw : w ∈ row b) :
      2*w-b = 2*e 0-a ∨ 2*w-b = 2*e 1-a ∨ 2*w-b = 2*e 2-a := by
    have hz' := hAP (b,w) (Finset.mem_filter.mp hw).2
    change 2*w-b ∈ Z at hz'
    rw [← hZ] at hz'
    obtain ⟨y,hy',he⟩ := Finset.mem_image.mp hz'
    rcases hY y hy' with rfl | rfl | rfl <;> omega
  have noRepeat (w : ℤ) (hw : w ∈ row b) (y : ℤ) (hy' : y ∈ Y) :
      w-b ≠ y-a := by
    intro he
    have hh := hgap (Finset.mem_filter.mp hw).2 (hall y hy') he
    exact hab (congrArg Prod.fst hh).symm
  have hu' := noRepeat u hu
  have hv' := noRepeat v hv
  have flip (s t : ℤ) (hs : s ∈ row b) (ht : t ∈ row b) (hst : s < t) : False := by
    have hh := full_row_two_hits he01 he12 hab hst
      (hstep s hs) (hstep t ht) (hright s hs) (hright t ht)
    rcases hh with (h|h|h) | (h|h|h)
    · exact noRepeat s hs (e 0) he0 h
    · exact noRepeat s hs (e 1) he1 h
    · exact noRepeat s hs (e 2) he2 h
    · exact noRepeat t ht (e 0) he0 h
    · exact noRepeat t ht (e 1) he1 h
    · exact noRepeat t ht (e 2) he2 h
  by_cases hlt : u < v
  · exact flip u v hu hv hlt
  · exact flip v u hv hu (by omega)

/-- The three-coordinate capacity is sufficient without a cardinality
pattern hypothesis: seven APs force each coordinate set to have size 3. -/
theorem distinct_gap_nine_points (X Y Z : Finset ℤ)
    (htotal : X.card + Y.card + Z.card ≤ 9)
    (P : Finset (ℤ × ℤ)) (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p ∈ P, 2*p.2-p.1 ∈ Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ))) :
    P.card ≤ 6 := by
  classical
  have hXY : P.card ≤ X.card * Y.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card hsub
  have hXZ : P.card ≤ X.card * Z.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p => (p.1,2*p.2-p.1))
    · intro p hp
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).1,hAP p hp⟩
    · intro p hp q hq he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext
      · exact h1
      · dsimp at h1 h2
        omega
  have hYZ : P.card ≤ Y.card * Z.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p => (p.2,2*p.2-p.1))
    · intro p hp
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).2,hAP p hp⟩
    · intro p hp q hq he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext
      · dsimp at h1 h2
        omega
      · exact h1
  by_contra! hbad
  have hX : X.card ≤ 9 := by omega
  have hY : Y.card ≤ 9 := by omega
  have hshape : X.card = 3 ∧ Y.card = 3 ∧ Z.card = 3 := by
    interval_cases X.card <;> interval_cases Y.card <;> omega
  exact (not_le_of_gt hbad)
    (distinct_gap_three_by_three X Y Z hshape.1 hshape.2.1 hshape.2.2 P hsub hAP hgap)

/-- The refined ten-divisor budget with no endpoint divisor N is
incompatible with the distinct-gap AP model. The interval-to-budget
and interval-to-AP transport remain explicit hypotheses. -/
theorem ten_no_endpoint_budget_impossible (X Y Z : Finset ℤ)
    (htotal : X.card + Y.card + Z.card ≤ 9)
    (P : Finset (ℤ × ℤ)) (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p ∈ P, 2*p.2-p.1 ∈ Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ)))
    (p0 p1 u : ℕ) (hcounts : p0 + p1 + P.card + u = 10)
    (hhalf : p1 ≤ 1) (hbudget : 2*p0 + p1 + 2*u ≤ 6) : False := by
  have h := distinct_gap_nine_points X Y Z htotal P hsub hAP hgap
  omega

/-- In the abstract ten-divisor obstruction, the endpoint is forced
and the only surviving good-triple counts are five and six. -/
theorem ten_budget_endpoint_forced (X Y Z : Finset ℤ)
    (htotal : X.card + Y.card + Z.card ≤ 9)
    (P : Finset (ℤ × ℤ)) (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p ∈ P, 2*p.2-p.1 ∈ Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ)))
    (p0 p1 u r : ℕ) (hcounts : p0 + p1 + P.card + u + r = 10)
    (hhalf : p1 ≤ 1) (hr : r ≤ 1) (hbudget : 2*p0 + p1 + 2*u ≤ 6+2*r) :
    r = 1 ∧ (P.card = 5 ∨ P.card = 6) := by
  have h := distinct_gap_nine_points X Y Z htotal P hsub hAP hgap
  omega

#print axioms ten_budget_endpoint_forced
#print axioms distinct_gap_nine_points
#print axioms ten_no_endpoint_budget_impossible
#print axioms full_row_two_hits
#print axioms distinct_gap_three_by_three
end Erdos650

/-
Source interface: Svyable/erdos-650 PR #5, research/f3/F3Ten.md,
residual case 1. This file independently proves the distinct-gap AP
inequality, for all integer coordinate sets and not merely finite scans.
The original good triples have integer endpoints b,b+a,b+2a, so the
integer formulation is appropriate without shifting by the real x.
Their differences a are distinct by construction; the three coordinate
sets are the corresponding thirds of the integer neighborhood.

The endpoint conclusion is conditional on the exact refined budget and
the AP-to-thirds transport; it does not claim their certification.
Remaining cases: r=1, t=5 or t=6, including near-saturated edge packing.
No claim of f3(10)=10, novelty, registry submission, or external priority.
-/

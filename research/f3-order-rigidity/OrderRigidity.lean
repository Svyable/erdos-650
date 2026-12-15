import CrossedRow

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Erdos650OrderRigidity
open Finset Erdos650CrossedRow
open scoped BigOperators

/-! Saturation is stronger than capacity. The following certificates use
ordered extrema or an additive permutation, not a finite coordinate box. -/

def Rect (a b u v : ℤ) : Finset ℤ :=
  (({a,b} : Finset ℤ) ×ˢ ({u,v} : Finset ℤ)).image (fun p => p.1+p.2)

theorem rect_mem {a b u v z : ℤ} :
    z ∈ Rect a b u v ↔ z=a+u ∨ z=a+v ∨ z=b+u ∨ z=b+v := by
  classical
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp
  · intro hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨(a,u),by simp,rfl⟩
    · exact Finset.mem_image.mpr ⟨(a,v),by simp,rfl⟩
    · exact Finset.mem_image.mpr ⟨(b,u),by simp,rfl⟩
    · exact Finset.mem_image.mpr ⟨(b,v),by simp,rfl⟩

theorem rect_extreme {a b u v : ℤ} :
    min a b+min u v ∈ Rect a b u v ∧
    max a b+max u v ∈ Rect a b u v ∧
    ∀ z ∈ Rect a b u v, min a b+min u v ≤ z ∧ z ≤ max a b+max u v := by
  refine ⟨?_,?_,?_⟩
  · rcases le_total a b with h|h <;> rcases le_total u v with k|k <;>
      simp [rect_mem,min_eq_left,min_eq_right,h,k]
  · rcases le_total a b with h|h <;> rcases le_total u v with k|k <;>
      simp [rect_mem,max_eq_left,max_eq_right,h,k]
  · intro z hz
    have h1 := min_le_left a b
    have h2 := min_le_right a b
    have h3 := min_le_left u v
    have h4 := min_le_right u v
    have h5 := le_max_left a b
    have h6 := le_max_right a b
    have h7 := le_max_left u v
    have h8 := le_max_right u v
    rcases rect_mem.mp hz with h|h|h|h <;> omega

theorem rect_saturates (C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (a b u v : ℤ) (hab : a≠b) (huv : u≠v) (hc : C.card=4)
    (hrect : ({a,b} : Finset ℤ) ×ˢ ({u,v} : Finset ℤ) ⊆ P)
    (hsum : ∀ p∈P,p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    Rect a b u v = C := by
  classical
  have hi := full_rectangle_sum_injective {a,b} {u,v}
    (fun _ hx _ hy => hdiff (hrect hx) (hrect hy))
  have hs : Rect a b u v ⊆ C := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact hsum p (hrect hp)
  have hn : (Rect a b u v).card=4 := by
    unfold Rect
    rw [Finset.card_image_of_injOn hi,Finset.card_product,Finset.card_pair hab,
      Finset.card_pair huv]
  exact Finset.eq_of_subset_of_card_le hs (by omega)

theorem rect_same_extrema {a b c d u v w t : ℤ}
    (h : Rect a b u v=Rect c d w t) :
    min a b+min u v=min c d+min w t ∧
      max a b+max u v=max c d+max w t := by
  have h1 := @rect_extreme a b u v
  have h2 := @rect_extreme c d w t
  have h3 : min a b+min u v ∈ Rect c d w t := h ▸ h1.1
  have h4 : min c d+min w t ∈ Rect a b u v := h.symm ▸ h2.1
  have h5 : max a b+max u v ∈ Rect c d w t := h ▸ h1.2.1
  have h6 : max c d+max w t ∈ Rect a b u v := h.symm ▸ h2.2.1
  have l1 := (h1.2.2 _ h4).1
  have l2 := (h2.2.2 _ h3).1
  have l3 := (h1.2.2 _ h6).2
  have l4 := (h2.2.2 _ h5).2
  omega

/-- Three saturated rectangles in a three-row, four-column support
cannot all have the same sum set. Column t is common to all rows;
u,v,w are the distinct missing columns. -/
theorem three_rectangles_impossible (C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (a b c u v w t : ℤ)
    (hab : a<b) (hbc : b<c)
    (huv : u≠v) (hvw : v≠w)
    (htu : t≠u) (htv : t≠v) (htw : t≠w) (hc : C.card=4)
    (h1 : ({a,b} : Finset ℤ) ×ˢ ({t,w} : Finset ℤ) ⊆ P)
    (h2 : ({a,c} : Finset ℤ) ×ˢ ({t,v} : Finset ℤ) ⊆ P)
    (h3 : ({b,c} : Finset ℤ) ×ˢ ({t,u} : Finset ℤ) ⊆ P)
    (hsum : ∀ p∈P,p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    False := by
  have e1 := rect_saturates C P a b t w (ne_of_lt hab) htw hc h1 hsum hdiff
  have e2 := rect_saturates C P a c t v (ne_of_lt (hab.trans hbc)) htv hc h2 hsum hdiff
  have e3 := rect_saturates C P b c t u (ne_of_lt hbc) htu hc h3 hsum hdiff
  have el := (rect_same_extrema (e1.trans e2.symm)).1
  have eh := (rect_same_extrema (e2.trans e3.symm)).2
  rw [min_eq_left hab.le,min_eq_left (hab.trans hbc).le] at el
  rw [max_eq_right (hab.trans hbc).le,max_eq_right hbc.le] at eh
  have hl : t≤v := by
    by_contra! h
    rw [min_eq_right h.le] at el
    rcases le_total t w with hw|hw
    · rw [min_eq_left hw] at el
      omega
    · rw [min_eq_right hw] at el
      omega
  have hh : v≤t := by
    by_contra! h
    rw [max_eq_right h.le] at eh
    rcases le_total t u with hu|hu
    · rw [max_eq_right hu] at eh
      omega
    · rw [max_eq_left hu] at eh
      omega
  omega

/-- A permutation of three distinct nonzero integers cannot have
every coordinate sum back in the three-point set unless an opposite
pair is present. No bounded-coordinate assumption. -/
theorem three_point_additive_permutation (r s t u v w : ℤ)
    (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
    (hr : r≠0) (hs : s≠0) (ht : t≠0)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hu : u=r ∨ u=s ∨ u=t)
    (hv : v=r ∨ v=s ∨ v=t)
    (hw : w=r ∨ w=s ∨ w=t)
    (hru : r+u=r ∨ r+u=s ∨ r+u=t)
    (hsv : s+v=r ∨ s+v=s ∨ s+v=t)
    (htw : t+w=r ∨ t+w=s ∨ t+w=t) :
    r+s=0 ∨ r+t=0 ∨ s+t=0 := by
  rcases hu with he|he|he <;> rcases hv with hf|hf|hf <;>
    rcases hw with hg|hg|hg <;> try omega
  all_goals
    rcases hru with h1|h1|h1 <;>
      rcases hsv with h2|h2|h2 <;>
      rcases htw with h3|h3|h3 <;> omega

private theorem three_values_eq (C : Finset ℤ) (a b c : ℤ)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hC : C.card≤3) (ha : a∈C) (hb : b∈C) (hc : c∈C) :
    C={a,b,c} := by
  have hsub : ({a,b,c} : Finset ℤ) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hcard : ({a,b,c} : Finset ℤ).card=3 := by simp [hab,hac,hbc]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Saturated 4x4 support with three sum labels: a three-cell row,
a three-cell column, and a permutation joining the other cells.
It is impossible under distinct differences. -/
theorem cross_star_impossible (C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (a b c d u v w t : ℤ)
    (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hC : C.card≤3)
    (hau : (a,u)∈P) (hav : (a,v)∈P) (haw : (a,w)∈P)
    (hbt : (b,t)∈P) (hct : (c,t)∈P) (hdt : (d,t)∈P)
    (hbu : (b,u)∈P) (hcv : (c,v)∈P) (hdw : (d,w)∈P)
    (hsum : ∀ p∈P,p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    False := by
  have e1 := three_values_eq C (a+u) (a+v) (a+w)
    (by omega) (by omega) (by omega) hC (hsum _ hau) (hsum _ hav) (hsum _ haw)
  have e2 := three_values_eq C (b+t) (c+t) (d+t)
    (by omega) (by omega) (by omega) hC (hsum _ hbt) (hsum _ hct) (hsum _ hdt)
  have hm : ∀ x∈C, x=b+t ∨ x=c+t ∨ x=d+t := by
    intro x hx
    rw [e2] at hx
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hx
  have hu := hm _ (hsum _ hau)
  have hv := hm _ (hsum _ hav)
  have hw := hm _ (hsum _ haw)
  have hbu' := hm _ (hsum _ hbu)
  have hcv' := hm _ (hsum _ hcv)
  have hdw' := hm _ (hsum _ hdw)
  have hopp := three_point_additive_permutation (b-a) (c-a) (d-a)
    (u-t) (v-t) (w-t) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have noOpp (x y : ℤ) (hx : (x,t)∈P) (hy : (y,t)∈P) (hax : a≠x)
      (he : x-a=-(y-a)) : False := by
    have hmem := hsum _ hy
    change y+t∈C at hmem
    rw [e1] at hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h|h|h
    · have heq := hdiff hau hx (by change a-u=x-t; omega)
      exact hax (congrArg Prod.fst heq)
    · have heq := hdiff hav hx (by change a-v=x-t; omega)
      exact hax (congrArg Prod.fst heq)
    · have heq := hdiff haw hx (by change a-w=x-t; omega)
      exact hax (congrArg Prod.fst heq)
  rcases hopp with h|h|h
  · exact noOpp b c hbt hct hab (by omega)
  · exact noOpp b d hbt hdt hab (by omega)
  · exact noOpp c d hct hdt hac (by omega)

/-- Any strictly increasing five-term chain exhausts a five-label
coordinate set. Its point in an open adjacent two-step interval is unique. -/
theorem five_chain_middle (C : Finset ℤ) (a b c d e z : ℤ)
    (hC : C.card≤5) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (ha : a∈C) (hb : b∈C) (hc : c∈C) (hd : d∈C) (he : e∈C)
    (hz : z∈C) (hl : a<z) (hh : z<c) : z=b := by
  have hsub : ({a,b,c,d,e} : Finset ℤ) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
  have hcard : ({a,b,c,d,e} : Finset ℤ).card=5 := by
    have h1 : a≠b := by omega
    have h2 : a≠c := by omega
    have h3 : a≠d := by omega
    have h4 : a≠e := by omega
    have h5 : b≠c := by omega
    have h6 : b≠d := by omega
    have h7 : b≠e := by omega
    have h8 : c≠d := by omega
    have h9 : c≠e := by omega
    have h10 : d≠e := by omega
    simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega : C.card≤({a,b,c,d,e}:Finset ℤ).card)
  rw [← heq] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  omega

/-- Saturation of a full 3x3 left/midpoint AP grid with at most five
right-coordinate values forces a repeated gap. -/
theorem full_AP_three_three (C : Finset ℤ) (x₀ x₁ x₂ y₀ y₁ y₂ : ℤ)
    (hx₀ : x₀<x₁) (hx₁ : x₁<x₂) (hy₀ : y₀<y₁) (hy₁ : y₁<y₂)
    (hC : C.card≤5)
    (h : ∀ x∈({x₀,x₁,x₂}:Finset ℤ), ∀ y∈({y₀,y₁,y₂}:Finset ℤ), 2*y-x∈C) :
    y₀-x₀=y₂-x₁ := by
  have h00 := h x₀ (by simp) y₀ (by simp)
  have h01 := h x₀ (by simp) y₁ (by simp)
  have h02 := h x₀ (by simp) y₂ (by simp)
  have h10 := h x₁ (by simp) y₀ (by simp)
  have h11 := h x₁ (by simp) y₁ (by simp)
  have h12 := h x₁ (by simp) y₂ (by simp)
  have h20 := h x₂ (by simp) y₀ (by simp)
  have e : 2*y₁-x₁=2*y₀-x₀ := by
    have heq : ({2*y₀-x₂,2*y₀-x₁,2*y₀-x₀,2*y₁-x₀,2*y₂-x₀}:Finset ℤ).card=5 := by
      have h1 : 2*y₀-x₂≠2*y₀-x₁ := by omega
      have h2 : 2*y₀-x₂≠2*y₀-x₀ := by omega
      have h3 : 2*y₀-x₂≠2*y₁-x₀ := by omega
      have h4 : 2*y₀-x₂≠2*y₂-x₀ := by omega
      have h5 : 2*y₀-x₁≠2*y₀-x₀ := by omega
      have h6 : 2*y₀-x₁≠2*y₁-x₀ := by omega
      have h7 : 2*y₀-x₁≠2*y₂-x₀ := by omega
      have h8 : 2*y₀-x₀≠2*y₁-x₀ := by omega
      have h9 : 2*y₀-x₀≠2*y₂-x₀ := by omega
      have h10 : 2*y₁-x₀≠2*y₂-x₀ := by omega
      simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
    have hsub : ({2*y₀-x₂,2*y₀-x₁,2*y₀-x₀,2*y₁-x₀,2*y₂-x₀}:Finset ℤ)⊆C := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption
    have hc := Finset.eq_of_subset_of_card_le hsub (by omega :
      C.card≤({2*y₀-x₂,2*y₀-x₁,2*y₀-x₀,2*y₁-x₀,2*y₂-x₀}:Finset ℤ).card)
    rw [← hc] at h11
    simp only [Finset.mem_insert,Finset.mem_singleton] at h11
    omega
  have h12' : 2*y₂-x₁=2*y₁-x₀ := by
    have hsub : ({2*y₀-x₂,2*y₀-x₁,2*y₁-x₁,2*y₁-x₀,2*y₂-x₀}:Finset ℤ)⊆C := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption
    have heq : ({2*y₀-x₂,2*y₀-x₁,2*y₁-x₁,2*y₁-x₀,2*y₂-x₀}:Finset ℤ).card=5 := by
      have h1 : 2*y₀-x₂≠2*y₀-x₁ := by omega
      have h2 : 2*y₀-x₂≠2*y₁-x₁ := by omega
      have h3 : 2*y₀-x₂≠2*y₁-x₀ := by omega
      have h4 : 2*y₀-x₂≠2*y₂-x₀ := by omega
      have h5 : 2*y₀-x₁≠2*y₁-x₁ := by omega
      have h6 : 2*y₀-x₁≠2*y₁-x₀ := by omega
      have h7 : 2*y₀-x₁≠2*y₂-x₀ := by omega
      have h8 : 2*y₁-x₁≠2*y₁-x₀ := by omega
      have h9 : 2*y₁-x₁≠2*y₂-x₀ := by omega
      have h10 : 2*y₁-x₀≠2*y₂-x₀ := by omega
      simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
    have hc := Finset.eq_of_subset_of_card_le hsub (by omega :
      C.card≤({2*y₀-x₂,2*y₀-x₁,2*y₁-x₁,2*y₁-x₀,2*y₂-x₀}:Finset ℤ).card)
    rw [← hc] at h12
    simp only [Finset.mem_insert,Finset.mem_singleton] at h12
    omega
  omega

/-- Eight cells really are possible in the abstract balanced grid.
This is a finite positive control, not a Hall obstruction. -/
theorem eight_grid_fixture :
    let A : Finset ℤ := {0,1,2}
    let B : Finset ℤ := {0,1,4,5}
    let C : Finset ℤ := {1,2,5,6}
    let P : Finset (ℤ × ℤ) := {(0,1),(0,5),(1,0),(1,1),(1,4),(1,5),(2,0),(2,4)}
    P.card=8 ∧ P⊆A ×ˢ B ∧
      (P.filter (fun p => p.1+p.2∈C)).card=P.card ∧
      (P.image (fun p => p.1-p.2)).card=P.card := by decide

#print axioms rect_mem
#print axioms rect_extreme
#print axioms rect_saturates
#print axioms rect_same_extrema
#print axioms three_rectangles_impossible
#print axioms three_point_additive_permutation
#print axioms cross_star_impossible
#print axioms five_chain_middle
#print axioms full_AP_three_three
#print axioms eight_grid_fixture
end Erdos650OrderRigidity

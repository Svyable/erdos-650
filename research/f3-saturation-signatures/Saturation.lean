import CrossedRow

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Saturation
open Finset
open scoped BigOperators
open Erdos650CrossedRow

/-- Saturation signature: an entire rectangle of maximal permitted area
determines the extrema of its sum set exactly. -/
theorem saturated_extrema (A B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hrect : A ×ˢ B ⊆ P)
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ)))
    (hsize : A.card*B.card=C.card) :
    C.min' hc=A.min' ha+B.min' hb ∧
    C.max' hc=A.max' ha+B.max' hb := by
  have hinj := full_rectangle_sum_injective A B
    (fun _ hu _ hv => hdiff (hrect hu) (hrect hv))
  let F := (A ×ˢ B).image (fun p => p.1+p.2)
  have hsub : F ⊆ C := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact hsum p (hrect hp)
  have hcard : F.card=C.card := by
    unfold F
    rw [Finset.card_image_of_injOn hinj,Finset.card_product,hsize]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmin : A.min' ha+B.min' hb∈C :=
    hsum (A.min' ha,B.min' hb) (hrect (Finset.mem_product.mpr ⟨Finset.min'_mem A ha,Finset.min'_mem B hb⟩))
  have hmax : A.max' ha+B.max' hb∈C :=
    hsum (A.max' ha,B.max' hb) (hrect (Finset.mem_product.mpr ⟨Finset.max'_mem A ha,Finset.max'_mem B hb⟩))
  have hlow := Finset.min'_le C _ hmin
  have hhigh := Finset.le_max' C _ hmax
  have h1 : C.min' hc∈F := heq.symm ▸ Finset.min'_mem C hc
  have h2 : C.max' hc∈F := heq.symm ▸ Finset.max'_mem C hc
  obtain ⟨p,hp,hpe⟩ := Finset.mem_image.mp h1
  obtain ⟨q,hq,hqe⟩ := Finset.mem_image.mp h2
  obtain ⟨hpa,hpb⟩ := Finset.mem_product.mp hp
  obtain ⟨hqa,hqb⟩ := Finset.mem_product.mp hq
  have hpa' := Finset.min'_le A _ hpa
  have hpb' := Finset.min'_le B _ hpb
  have hqa' := Finset.le_max' A _ hqa
  have hqb' := Finset.le_max' B _ hqb
  omega

/-- A three-element set of nonzero integers with no opposite pair
cannot have a sum successor at every point. -/
theorem three_sum_successor_impossible (x y z : ℤ)
    (hxy : x<y) (hyz : y<z)
    (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (hxy' : x+y≠0) (hxz' : x+z≠0) (hyz' : y+z≠0)
    (h1 : ∃ u ∈ ({x,y,z}:Finset ℤ), x+u∈({x,y,z}:Finset ℤ))
    (h2 : ∃ u ∈ ({x,y,z}:Finset ℤ), y+u∈({x,y,z}:Finset ℤ))
    (h3 : ∃ u ∈ ({x,y,z}:Finset ℤ), z+u∈({x,y,z}:Finset ℤ)) : False := by
  obtain ⟨u,hu,hu'⟩ := h1
  obtain ⟨v,hv,hv'⟩ := h2
  obtain ⟨w,hw,hw'⟩ := h3
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hu' hv hv' hw hw'
  rcases hu with rfl|rfl|rfl <;> rcases hu' with h|h|h <;> omega


/-- Three heavy rows cannot saturate a four-column four-sum grid.
Pairwise full rectangles share exactly the same sum signature. -/
theorem three_heavy_rows_impossible (B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hb : B.card=4) (hc : C.card=4)
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ)))
    (a b c : ℤ) (hab : a<b) (hbc : b<c)
    (hu : (B.filter fun y => (a,y)∈P).card=3)
    (hv : (B.filter fun y => (b,y)∈P).card=3)
    (hw : (B.filter fun y => (c,y)∈P).card=3) : False := by
  classical
  let U := B.filter fun y => (a,y)∈P
  let V := B.filter fun y => (b,y)∈P
  let W := B.filter fun y => (c,y)∈P
  change U.card=3 at hu
  change V.card=3 at hv
  change W.card=3 at hw
  have hU : U⊆B := Finset.filter_subset _ _
  have hV : V⊆B := Finset.filter_subset _ _
  have hW : W⊆B := Finset.filter_subset _ _
  have lower (D E : Finset ℤ) (hd : D⊆B) (he : E⊆B)
      (hD : D.card=3) (hE : E.card=3) : 2≤(D∩E).card := by
    have hle := Finset.card_le_card (Finset.union_subset hd he)
    have hh := Finset.card_union_add_card_inter D E
    omega
  have huv' := common_column_capacity B C P hsum hdiff a b (by omega)
  have huw' := common_column_capacity B C P hsum hdiff a c (by omega)
  have hvw' := common_column_capacity B C P hsum hdiff b c (by omega)
  change 2*(U∩V).card≤C.card at huv'
  change 2*(U∩W).card≤C.card at huw'
  change 2*(V∩W).card≤C.card at hvw'
  have hUV : (U∩V).card=2 := by have := lower U V hU hV hu hv; omega
  have hUW : (U∩W).card=2 := by have := lower U W hU hW hu hw; omega
  have hVW : (V∩W).card=2 := by have := lower V W hV hW hv hw; omega
  have huvUnion : U∪V=B := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hU hV)
    have hh := Finset.card_union_add_card_inter U V
    omega
  have hwhole : (U∩W)∪(V∩W)=W := by
    ext x
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
    · intro hx
      have hh : x∈U∪V := by rw [huvUnion]; exact hW hx
      rcases Finset.mem_union.mp hh with h|h
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr ⟨h,hx⟩
  have htriple : ((U∩W)∩(V∩W)).card=1 := by
    have hh := Finset.card_union_add_card_inter (U∩W) (V∩W)
    rw [hwhole] at hh
    omega
  have rect (i j : ℤ) (D E : Finset ℤ)
      (hD : ∀ x∈D, (i,x)∈P) (hE : ∀ x∈E, (j,x)∈P) :
      ({i,j}:Finset ℤ) ×ˢ (D∩E)⊆P := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    obtain ⟨hd,he⟩ := Finset.mem_inter.mp h2
    simp only [Finset.mem_insert,Finset.mem_singleton] at h1
    rcases p with ⟨x,y⟩
    change x=i ∨ x=j at h1
    rcases h1 with rfl|rfl
    · exact hD _ hd
    · exact hE _ he
  have rowU : ∀ x∈U, (a,x)∈P := fun x hx => (Finset.mem_filter.mp hx).2
  have rowV : ∀ x∈V, (b,x)∈P := fun x hx => (Finset.mem_filter.mp hx).2
  have rowW : ∀ x∈W, (c,x)∈P := fun x hx => (Finset.mem_filter.mp hx).2
  have pair_sig (i j : ℤ) (D E : Finset ℤ) (hij : i<j)
      (hD : ∀ x∈D, (i,x)∈P) (hE : ∀ x∈E, (j,x)∈P)
      (hcard : (D∩E).card=2) :
      ∃ hn : (D∩E).Nonempty,
        ∃ hC : C.Nonempty,
        C.min' hC=i+(D∩E).min' hn ∧ C.max' hC=j+(D∩E).max' hn := by
    have hn := Finset.card_pos.mp (by omega : 0<(D∩E).card)
    have hC := Finset.card_pos.mp (by omega : 0<C.card)
    have hA : ({i,j}:Finset ℤ).Nonempty := ⟨i,by simp⟩
    have hcardA : ({i,j}:Finset ℤ).card=2 := by simp [ne_of_lt hij]
    have hs := saturated_extrema {i,j} (D∩E) C P hA hn hC
      (rect i j D E hD hE) hsum hdiff (by rw [hcardA,hcard,hc])
    have hmin : ({i,j}:Finset ℤ).min' hA=i := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp)
      · exact Finset.le_min' _ _ _ (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> omega)
    have hmax : ({i,j}:Finset ℤ).max' hA=j := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> omega)
      · exact Finset.le_max' _ _ (by simp)
    rw [hmin,hmax] at hs
    exact ⟨hn,hC,hs⟩
  obtain ⟨hnUV,hC,hloUV,hhiUV⟩ := pair_sig a b U V hab rowU rowV hUV
  obtain ⟨hnUW,_,hloUW,hhiUW⟩ := pair_sig a c U W (by omega) rowU rowW hUW
  obtain ⟨hnVW,_,hloVW,hhiVW⟩ := pair_sig b c V W hbc rowV rowW hVW
  have hlo : (U∩V).min' hnUV=(U∩W).min' hnUW := by omega
  have hhi : (U∩W).max' hnUW=(V∩W).max' hnVW := by omega
  have hmem1 : (U∩W).min' hnUW∈(U∩W)∩(V∩W) := by
    have h1 := Finset.min'_mem (U∩W) hnUW
    have h2 := Finset.min'_mem (U∩V) hnUV
    rw [hlo] at h2
    exact Finset.mem_inter.mpr ⟨h1,Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp h2).2,(Finset.mem_inter.mp h1).2⟩⟩
  have hmem2 : (U∩W).max' hnUW∈(U∩W)∩(V∩W) := by
    have h1 := Finset.max'_mem (U∩W) hnUW
    have h2 := Finset.max'_mem (V∩W) hnVW
    rw [← hhi] at h2
    exact Finset.mem_inter.mpr ⟨h1,h2⟩
  have he := Finset.card_le_one.mp (show ((U∩W)∩(V∩W)).card≤1 by omega) _ hmem1 _ hmem2
  have hsingle : (U∩W).card≤1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    have h1 := Finset.min'_le _ _ hi
    have h2 := Finset.le_max' _ _ hi
    have h3 := Finset.min'_le _ _ hj
    have h4 := Finset.le_max' _ _ hj
    omega)
  omega

#print axioms saturated_extrema
#print axioms three_sum_successor_impossible
#print axioms three_heavy_rows_impossible
end Erdos650Saturation

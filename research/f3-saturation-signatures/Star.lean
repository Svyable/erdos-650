import Saturation

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Saturation
open Finset
open scoped BigOperators
open Erdos650CrossedRow

/-- Intrinsic three-point sum-successor obstruction. -/
theorem three_point_sum_successor (X : Finset ℤ) (hc : X.card=3)
    (hn : ∀ x∈X, x≠0) (hop : ∀ x∈X, ∀ y∈X, x+y≠0)
    (h : ∀ x∈X, ∃ y∈X, x+y∈X) : False := by
  classical
  let e := X.orderEmbOfFin hc
  have hm (i : Fin 3) : e i∈X := X.orderEmbOfFin_mem hc i
  have h01 : e 0<e 1 := e.strictMono (by decide)
  have h12 : e 1<e 2 := e.strictMono (by decide)
  have heq : X={e 0,e 1,e 2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> apply hm
    · have hne01 : e 0≠e 1 := ne_of_lt h01
      have hne02 : e 0≠e 2 := ne_of_lt (h01.trans h12)
      have hne12 : e 1≠e 2 := ne_of_lt h12
      simp [hc,hne01,hne02,hne12]
  apply three_sum_successor_impossible (e 0) (e 1) (e 2) h01 h12
    (hn _ (hm 0)) (hn _ (hm 1)) (hn _ (hm 2))
    (hop _ (hm 0) _ (hm 1)) (hop _ (hm 0) _ (hm 2)) (hop _ (hm 1) _ (hm 2))
  · have hh := h _ (hm 0)
    rwa [heq] at hh
  · have hh := h _ (hm 1)
    rwa [heq] at hh
  · have hh := h _ (hm 2)
    rwa [heq] at hh

/-- A star certificate at a missing center. A normalized column set
inherits the sum-successor property while injective differences prohibit
opposite elements. No cardinality assumption on P itself is needed. -/
theorem missing_center_star_impossible (U C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (a d : ℤ) (hU : U.card=3) (hd : d∉U)
    (hrow : ∀ x∈U, (a,x)∈P)
    (hC : C=U.image (fun x => a+x))
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ)))
    (hstar : ∀ x∈U, ∃ b, b≠a ∧ b+d=a+x ∧ (b,d)∈P ∧
      ∃ y∈U, (b,y)∈P) : False := by
  let X := U.image (fun x => x-d)
  have hc : X.card=3 := by
    unfold X
    rw [Finset.card_image_of_injective _ (by intro u v h; change u-d=v-d at h; omega),hU]
  apply three_point_sum_successor X hc
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    intro he
    have hud : u=d := by omega
    exact hd (hud ▸ hu)
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b,hba,hbd,hbp,_,_,_⟩ := hstar u hu
    have heq : (a,v)=(b,d) := hdiff (hrow v hv) hbp (by
      change a-v=b-d
      omega)
    exact hba (congrArg Prod.fst heq).symm
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,hbd,_,v,hv,hbp⟩ := hstar u hu
    have hh := hsum _ hbp
    rw [hC] at hh
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hh
    change a+z=b+v at he
    refine ⟨v-d,Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    exact Finset.mem_image.mpr ⟨z,hz,by omega⟩

/-- The heavy-row saturation obstruction improves 3×4×4 capacity to eight. -/
theorem grid_three_four_four_sharp (A B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (ha : A.card=3) (hb : B.card=4) (hc : C.card=4)
    (hsub : P ⊆ A ×ˢ B)
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    P.card ≤ 8 := by
  classical
  by_contra! hbad
  let e := A.orderEmbOfFin ha
  have hm (i : Fin 3) : e i∈A := A.orderEmbOfFin_mem ha i
  have h01 : e 0<e 1 := e.strictMono (by decide)
  have h12 : e 1<e 2 := e.strictMono (by decide)
  have heq : A={e 0,e 1,e 2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> apply hm
    · have hne01 : e 0≠e 1 := ne_of_lt h01
      have hne02 : e 0≠e 2 := ne_of_lt (h01.trans h12)
      have hne12 : e 1≠e 2 := ne_of_lt h12
      simp [ha,hne01,hne02,hne12]
  let row (a : ℤ) := (B.filter fun y => (a,y)∈P).card
  have hs : P.card≤∑ a∈A,row a := grid_card_le_rows A B P hsub
  rw [heq] at hs
  have hne01 := ne_of_lt h01
  have hne02 := ne_of_lt (h01.trans h12)
  have hne12 := ne_of_lt h12
  simp [hne01,hne02,hne12] at hs
  have h1 := grid_row_budget A B C P hsub hsum hdiff (e 0) (e 1) hne01
  have h2 := grid_row_budget A B C P hsub hsum hdiff (e 0) (e 2) hne02
  have h3 := grid_row_budget A B C P hsub hsum hdiff (e 1) (e 2) hne12
  change 2*(row (e 0)+row (e 1))≤C.card+2*B.card at h1
  change 2*(row (e 0)+row (e 2))≤C.card+2*B.card at h2
  change 2*(row (e 1)+row (e 2))≤C.card+2*B.card at h3
  exact three_heavy_rows_impossible B C P hb hc hsum hdiff (e 0) (e 1) (e 2)
    h01 h12 (show row (e 0)=3 by omega) (show row (e 1)=3 by omega)
    (show row (e 2)=3 by omega)

/-- Nine cells in the 4×4×3 case would give one row of size three,
three rows of size two, and an absent central cell with a saturated
opposite column. Extract the star certificate rather than enumerate. -/
theorem grid_four_four_three_sharp (A B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (ha : A.card=4) (hb : B.card=4) (hc : C.card=3)
    (hsub : P ⊆ A ×ˢ B)
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    P.card≤8 := by
  classical
  by_contra! hbad
  let row (a : ℤ) := B.filter fun y => (a,y)∈P
  have hs : P.card≤∑ a∈A,(row a).card := grid_card_le_rows A B P hsub
  have hcap (a : ℤ) : (row a).card≤3 := by
    have h := grid_row_cap B C P hsum a
    change (row a).card≤C.card at h
    omega
  obtain ⟨a,haA,ha3⟩ : ∃ a∈A,(row a).card=3 := by
    by_contra! hn
    have hle : (∑ a∈A,(row a).card)≤A.card*2 := by
      calc
        _ ≤ ∑ a∈A,2 := Finset.sum_le_sum (fun i hi => by have := hcap i; have := hn i hi; omega)
        _ = _ := by simp
    omega
  have hother (b : ℤ) (hne : b≠a) : (row b).card≤2 := by
    have h := grid_row_budget A B C P hsub hsum hdiff a b (Ne.symm hne)
    change 2*((row a).card+(row b).card)≤C.card+2*B.card at h
    omega
  have htwo (b : ℤ) (hbA : b∈A.erase a) : (row b).card=2 := by
    have hle := hother b (Finset.mem_erase.mp hbA).1
    by_contra! hn
    have hsum' : (∑ i∈(A.erase a).erase b,(row i).card)≤((A.erase a).erase b).card*2 := by
      calc
        _ ≤ ∑ i∈(A.erase a).erase b,2 := Finset.sum_le_sum (fun i hi =>
          hother i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1)
        _ = _ := by simp
    have h1 := Finset.sum_erase_add (s:=A) (fun i => (row i).card) haA
    have h2 := Finset.sum_erase_add (s:=A.erase a) (fun i => (row i).card) hbA
    have h3 := Finset.card_erase_of_mem haA
    have h4 := Finset.card_erase_of_mem hbA
    omega
  let U := row a
  have hU : U⊆B := Finset.filter_subset _ _
  have hUcard : U.card=3 := ha3
  have hD : (B\U).card=1 := by
    have hh := Finset.card_sdiff_add_card_eq_card hU
    omega
  obtain ⟨d,hdEq⟩ := Finset.card_eq_one.mp hD
  have hdD : d∈B\U := by rw [hdEq]; simp
  have hdB := (Finset.mem_sdiff.mp hdD).1
  have hdU := (Finset.mem_sdiff.mp hdD).2
  have hex (b : ℤ) (hbA : b∈A.erase a) : (b,d)∈P ∧ ∃ y∈U,(b,y)∈P := by
    have hW : row b⊆B := Finset.filter_subset _ _
    have hW2 := htwo b hbA
    have hcommon := common_column_capacity B C P hsum hdiff a b (Ne.symm (Finset.mem_erase.mp hbA).1)
    change 2*(U∩row b).card≤C.card at hcommon
    have hnon : (U∩row b).Nonempty := by
      have hh := Finset.card_union_add_card_inter U (row b)
      have hle := Finset.card_le_card (Finset.union_subset hU hW)
      exact Finset.card_pos.mp (by omega)
    have hdm : d∈row b := by
      by_contra hnot
      have hsubW : row b⊆U∩row b := by
        intro y hy
        refine Finset.mem_inter.mpr ⟨?_,hy⟩
        by_contra hn
        have hh : y∈B\U := Finset.mem_sdiff.mpr ⟨hW hy,hn⟩
        rw [hdEq] at hh
        have heq := Finset.mem_singleton.mp hh
        exact hnot (heq ▸ hy)
      have hle := Finset.card_le_card hsubW
      omega
    obtain ⟨y,hy⟩ := hnon
    exact ⟨(Finset.mem_filter.mp hdm).2,y,(Finset.mem_inter.mp hy).1,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2⟩
  have hC : C=U.image (fun x=>a+x) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      exact hsum _ (Finset.mem_filter.mp hu).2
    · rw [Finset.card_image_of_injective _ (by intro u v h; change a+u=a+v at h; omega)]
      omega
  have hC' : (A.erase a).image (fun b=>b+d)=C := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨b,hbA,rfl⟩ := Finset.mem_image.mp hz
      exact hsum _ (hex b hbA).1
    · rw [Finset.card_image_of_injective _ (by intro u v h; change u+d=v+d at h; omega)]
      have hh := Finset.card_erase_of_mem haA
      omega
  apply missing_center_star_impossible U C P a d hUcard hdU
    (fun x hx => (Finset.mem_filter.mp hx).2) hC hsum hdiff
  intro x hx
  have hh : a+x∈C := hsum _ (Finset.mem_filter.mp hx).2
  rw [← hC'] at hh
  obtain ⟨b,hbA,he⟩ := Finset.mem_image.mp hh
  exact ⟨b,(Finset.mem_erase.mp hbA).1,he,(hex b hbA).1,(hex b hbA).2⟩

#print axioms three_point_sum_successor
#print axioms missing_center_star_impossible
#print axioms grid_three_four_four_sharp
#print axioms grid_four_four_three_sharp
end Erdos650Saturation

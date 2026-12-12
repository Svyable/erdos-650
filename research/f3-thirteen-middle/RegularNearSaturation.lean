import AllWindows

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Erdos650Regular13
open Finset Erdos650Twelve

/-- Colliding reflected values in two distinct rows consume two distinct
middle points. A middle point cannot be reused in a second collision
because the two resulting crossed gaps would be equal. -/
theorem two_reflection_budget (M X Y W : Finset ℤ) (u v : ℤ)
    (hx : X⊆M) (hy : Y⊆M)
    (hgap : ∀ x∈X,∀ y∈Y,x-u≠y-v)
    (hcover : X.image (fun t => 2*t-u) ∪ Y.image (fun t => 2*t-v)⊆W) :
    2*(X.card+Y.card)≤2*W.card+M.card := by
  classical
  let A := X.image (fun t => 2*t-u)
  let B := Y.image (fun t => 2*t-v)
  let C := X.filter (fun t => 2*t-u∈B)
  let D := Y.filter (fun t => 2*t-v∈A)
  have hiu : Function.Injective (fun t : ℤ => 2*t-u) := by
    intro a b h
    change 2*a-u=2*b-u at h
    omega
  have hiv : Function.Injective (fun t : ℤ => 2*t-v) := by
    intro a b h
    change 2*a-v=2*b-v at h
    omega
  have hC : C.image (fun t => 2*t-u)=A∩B := by
    ext z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨htX,htB⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t,htX,rfl⟩,htB⟩
    · intro hz
      obtain ⟨hzA,hzB⟩ := Finset.mem_inter.mp hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hzA
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hzB⟩,rfl⟩
  have hD : D.image (fun t => 2*t-v)=A∩B := by
    ext z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨htY,htA⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_inter.mpr ⟨htA,Finset.mem_image.mpr ⟨t,htY,rfl⟩⟩
    · intro hz
      obtain ⟨hzA,hzB⟩ := Finset.mem_inter.mp hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hzB
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hzA⟩,rfl⟩
  have hdis : Disjoint C D := Finset.disjoint_left.mpr (by
    intro t ht ht'
    obtain ⟨_,htB⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,htA⟩ := Finset.mem_filter.mp ht'
    obtain ⟨y,hy',he⟩ := Finset.mem_image.mp htB
    obtain ⟨x,hx',hf⟩ := Finset.mem_image.mp htA
    exact hgap x hx' y hy' (by omega))
  have hsub : C∪D⊆M := by
    intro t ht
    rcases Finset.mem_union.mp ht with h|h
    · exact hx (Finset.mem_filter.mp h).1
    · exact hy (Finset.mem_filter.mp h).1
  have hCd : C.card=(A∩B).card := by
    rw [← hC,Finset.card_image_of_injective _ hiu]
  have hDd : D.card=(A∩B).card := by
    rw [← hD,Finset.card_image_of_injective _ hiv]
  have hM := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,hCd,hDd] at hM
  have hA : A.card=X.card := Finset.card_image_of_injective _ hiu
  have hB : B.card=Y.card := Finset.card_image_of_injective _ hiv
  have hW := Finset.card_le_card (show A∪B⊆W from hcover)
  have htot := Finset.card_union_add_card_inter A B
  omega

theorem left_two_row_budget {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hm : M.Nonempty)
    (u v : ℤ) (hu : u∈L) (hv : v∈L) (huv : u≠v) :
    2*((row E u M).card+(row E v M).card)≤2*(M.card-1+R.card)+M.card := by
  classical
  let lo := M.min' hm
  let W := M.erase lo ∪ R
  have hlo : lo∈M := Finset.min'_mem _ _
  have hc (w : ℤ) (hw : w∈L) (t : ℤ) (ht : t∈row E w M) : 2*t-w∈W := by
    obtain ⟨htM,he⟩ := mem_row.mp ht
    have hs := h.succ w t he
    have hlt := h.LM w hw t htM
    rcases Finset.mem_union.mp hs with hh|hh
    · rcases Finset.mem_union.mp hh with hh|hh
      · have := h.LM _ hh t htM
        omega
      · have hmin := Finset.min'_le _ _ htM
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨by omega,hh⟩))
    · exact Finset.mem_union.mpr (Or.inr hh)
  have hgap : ∀ x∈row E u M,∀ y∈row E v M,x-u≠y-v := by
    intro x hx y hy he
    exact huv (congrArg Prod.fst (h.gap_left (u,x) (mem_row.mp hx).2
      (v,y) (mem_row.mp hy).2 (by exact he)))
  have hcover : (row E u M).image (fun t => 2*t-u) ∪
      (row E v M).image (fun t => 2*t-v)⊆W := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact hc u hu t ht
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact hc v hv t ht
  have hbound := two_reflection_budget M (row E u M) (row E v M) W u v
    (fun _ ht => (mem_row.mp ht).1) (fun _ ht => (mem_row.mp ht).1) hgap hcover
  have hw := Finset.card_union_le (M.erase lo) R
  rw [Finset.card_erase_of_mem hlo] at hw
  change W.card≤_ at hw
  omega

theorem right_two_col_budget {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hm : M.Nonempty)
    (u v : ℤ) (hu : u∈R) (hv : v∈R) (huv : u≠v) :
    2*((col F u M).card+(col F v M).card)≤2*(M.card-1+L.card)+M.card := by
  classical
  let hi := M.max' hm
  let W := L ∪ M.erase hi
  have hhi : hi∈M := Finset.max'_mem _ _
  have hc (w : ℤ) (hw : w∈R) (t : ℤ) (ht : t∈col F w M) : 2*t-w∈W := by
    obtain ⟨htM,he⟩ := mem_col.mp ht
    have hs := h.pred t w he
    have hlt := h.MR t htM w hw
    rcases Finset.mem_union.mp hs with hh|hh
    · rcases Finset.mem_union.mp hh with hh|hh
      · exact Finset.mem_union.mpr (Or.inl hh)
      · have hmax := Finset.le_max' _ _ htM
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨by omega,hh⟩))
    · have := h.MR t htM _ hh
      omega
  have hgap : ∀ x∈col F u M,∀ y∈col F v M,x-u≠y-v := by
    intro x hx y hy he
    have hh := h.gap_right (x,u) (mem_col.mp hx).2 (y,v) (mem_col.mp hy).2 (by
      change u-x=v-y
      omega)
    exact huv (congrArg Prod.snd hh)
  have hcover : (col F u M).image (fun t => 2*t-u) ∪
      (col F v M).image (fun t => 2*t-v)⊆W := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact hc u hu t ht
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact hc v hv t ht
  have hbound := two_reflection_budget M (col F u M) (col F v M) W u v
    (fun _ ht => (mem_col.mp ht).1) (fun _ ht => (mem_col.mp ht).1) hgap hcover
  have hw := Finset.card_union_le L (M.erase hi)
  rw [Finset.card_erase_of_mem hhi] at hw
  change W.card≤_ at hw
  omega

theorem two_seven_three_impossible {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card=2) (hM : M.card=7) (hR : R.card=3)
    (hE : E.card=13) : False := by
  obtain ⟨u,v,hne,he⟩ := Finset.card_eq_two.mp hL
  have hu : u∈L := by rw [he]; simp
  have hv : v∈L := by rw [he]; simp
  have hm : M.Nonempty := Finset.card_pos.mp (by omega)
  have hb := left_two_row_budget h hm u v hu hv hne
  have hc := two_rows_capacity E L M u v hu hv hne h.left_sub
  rw [hL,hM,hE] at hc
  rw [hM,hR] at hb
  omega

theorem three_seven_two_impossible {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card=3) (hM : M.card=7) (hR : R.card=2)
    (hF : F.card=13) : False := by
  obtain ⟨u,v,hne,he⟩ := Finset.card_eq_two.mp hR
  have hu : u∈R := by rw [he]; simp
  have hv : v∈R := by rw [he]; simp
  have hm : M.Nonempty := Finset.card_pos.mp (by omega)
  have hb := right_two_col_budget h hm u v hu hv hne
  have hc := two_cols_capacity F M R u v hu hv hne h.right_sub
  rw [hR,hM,hF] at hc
  rw [hM,hL] at hb
  omega

theorem regular_profiles (l m r : ℕ) (hs : l+m+r=12)
    (h₁ : 13≤l*m) (h₂ : 13≤m*r)
    (h₃ : 26≤(l-1)*m+m*(r-1)+m+1) :
    (l=2 ∧ m=7 ∧ r=3) ∨ (l=3 ∧ m=7 ∧ r=2) ∨
    (l=3 ∧ m=5 ∧ r=4) ∨ (l=4 ∧ m=5 ∧ r=3) ∨
    (l=3 ∧ m=6 ∧ r=3) ∨ (l=4 ∧ m=4 ∧ r=4) := by
  have hm : m≤12 := by omega
  interval_cases m <;> omega

/-- After the verified twelve-label theorem and the new two-row bound,
only four actual regular thirteen-label profiles survive. -/
theorem regular_thirteen_four_profiles {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hS : S.card=13)
    (hreg : ∀ a∈S,a<N ∨ ¬N∣k) (hG : G.card≤12) :
    let l := (Lcut G k N).card
    let m := (Mcut G k N).card
    let r := (Rcut G k N).card
    (l=3 ∧ m=5 ∧ r=4) ∨ (l=4 ∧ m=5 ∧ r=3) ∨
    (l=3 ∧ m=6 ∧ r=3) ∨ (l=4 ∧ m=4 ∧ r=4) := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have hN : 0<N := by have := h.labels a ha; omega
  have hsub : Window (S.erase a) G k N :=
    ⟨fun x hx => h.labels x (Finset.mem_of_mem_erase hx),h.interior,
      fun x hx => h.multiples x (Finset.mem_of_mem_erase hx)⟩
  have hS' : (S.erase a).card=12 := by rw [Finset.card_erase_of_mem ha,hS]
  have hG' := all_windows hsub (by omega)
  have hG12 : G.card=12 := by omega
  let L := Lcut G k N
  let M := Mcut G k N
  let R := Rcut G k N
  let E := cutEdges S G (k+N)
  let F := cutEdges S G (k+2*N)
  have hg : Geometry L M R E F := actual_geometry h hN hreg
  have hE : E.card=13 := (cut_card h hN hreg _ (Or.inl rfl)).trans hS
  have hF : F.card=13 := (cut_card h hN hreg _ (Or.inr rfl)).trans hS
  have hsum : L.card+M.card+R.card=12 := (cut_partition G k N hN).2.trans hG12
  have h₁ := Finset.card_le_card hg.left_sub
  have h₂ := Finset.card_le_card hg.right_sub
  rw [hE,Finset.card_product] at h₁
  rw [hF,Finset.card_product] at h₂
  have hl : L.Nonempty := Finset.card_pos.mp (by
    by_contra! hh
    simp [show L.card=0 by omega] at h₁)
  have hr : R.Nonempty := Finset.card_pos.mp (by
    by_contra! hh
    simp [show R.card=0 by omega] at h₂)
  have h₃ := extreme_capacity hg hl hr
  rw [hE,hF] at h₃
  rcases regular_profiles _ _ _ hsum h₁ h₂ h₃ with hp|hp|hp|hp|hp|hp
  · exact (two_seven_three_impossible hg hp.1 hp.2.1 hp.2.2 hE).elim
  · exact (three_seven_two_impossible hg hp.1 hp.2.1 hp.2.2 hF).elim
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr hp))

#print axioms two_reflection_budget
#print axioms left_two_row_budget
#print axioms right_two_col_budget
#print axioms two_seven_three_impossible
#print axioms three_seven_two_impossible
#print axioms regular_profiles
#print axioms regular_thirteen_four_profiles
end Erdos650Regular13

import Regular

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace Erdos650Twelve

/-- A reflected-value collision between two different rows gives a pair
of middle coordinates. These pairs are vertex-disjoint: a chain of two
collisions would repeat an original signed gap. -/
theorem reflection_matching_budget (M U V O : Finset ℤ) (w v : ℤ)
    (_hwv : w ≠ v) (hU : U ⊆ M) (hV : V ⊆ M)
    (hgap : ∀ t∈U, ∀ u∈V, t-w ≠ u-v)
    (hX : U.image (fun t => 2*t-w) ⊆ O)
    (hY : V.image (fun t => 2*t-v) ⊆ O) :
    2*(U.card+V.card) ≤ 2*O.card+M.card := by
  classical
  let X := U.image (fun t => 2*t-w)
  let Y := V.image (fun t => 2*t-v)
  let T := U.filter (fun t => 2*t-w∈Y)
  let Q := V.filter (fun t => 2*t-v∈X)
  have hf (c : ℤ) : Function.Injective (fun t : ℤ => 2*t-c) := by
    intro a b he
    change 2*a-c=2*b-c at he
    omega
  have hT : T.image (fun t => 2*t-w)=X∩Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ht,hY'⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t,ht,rfl⟩,hY'⟩
    · intro hz
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hy⟩,rfl⟩
  have hQ : Q.image (fun t => 2*t-v)=X∩Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ht,hX'⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_inter.mpr ⟨hX',Finset.mem_image.mpr ⟨t,ht,rfl⟩⟩
    · intro hz
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hx⟩,rfl⟩
  have hdis : Disjoint T Q := Finset.disjoint_left.mpr (by
    intro t ht hq
    obtain ⟨_,hy⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,hx⟩ := Finset.mem_filter.mp hq
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hy
    obtain ⟨a,ha,hf'⟩ := Finset.mem_image.mp hx
    change 2*u-v=2*t-w at he
    change 2*a-w=2*t-v at hf'
    exact hgap a ha u hu (by omega))
  have hTU : T⊆M := fun _ ht => hU (Finset.mem_filter.mp ht).1
  have hQU : Q⊆M := fun _ ht => hV (Finset.mem_filter.mp ht).1
  have hsum := Finset.card_le_card (Finset.union_subset hTU hQU)
  rw [Finset.card_union_of_disjoint hdis] at hsum
  have htcard := congrArg Finset.card hT
  have hqcard := congrArg Finset.card hQ
  rw [Finset.card_image_of_injective _ (hf w)] at htcard
  rw [Finset.card_image_of_injective _ (hf v)] at hqcard
  have hXc : X.card=U.card := Finset.card_image_of_injective _ (hf w)
  have hYc : Y.card=V.card := Finset.card_image_of_injective _ (hf v)
  have hUnion := Finset.card_le_card (Finset.union_subset hX hY)
  change (X∪Y).card≤O.card at hUnion
  have hIE := Finset.card_union_add_card_inter X Y
  omega

/-- The middle coordinate used for a collision cannot also be a collision
at the other end of a reflected pair. The bound is sharp as an abstract
integer-grid inequality, not asserted sharp for actual multiple windows. -/
theorem reflection_budget_bound {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) {w v : ℤ} (hw : w∈L) (hv : v∈L)
    (hne : w≠v) (hM : M.Nonempty) :
    2*((row E w M).card+(row E v M).card) ≤ 2*(M.card+R.card-1)+M.card := by
  classical
  let t₀ := M.min' hM
  have ht₀ : t₀∈M := Finset.min'_mem _ _
  let O := (M.erase t₀)∪R
  have hout (b : ℤ) (hb : b∈L) :
      (row E b M).image (fun t => 2*t-b)⊆O := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ht,he⟩ := mem_row.mp ht
    have hbt := h.LM b hb t ht
    have hlow := Finset.min'_le M t ht
    have hs := h.succ b t he
    rcases Finset.mem_union.mp hs with hs|hs
    · rcases Finset.mem_union.mp hs with hs|hs
      · have := h.LM _ hs t ht
        omega
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by omega,hs⟩)
    · exact Finset.mem_union_right _ hs
  have hgap : ∀ t∈row E w M, ∀ u∈row E v M, t-w≠u-v := by
    intro t ht u hu he
    have hh := h.gap_left (w,t) (mem_row.mp ht).2 (v,u) (mem_row.mp hu).2 he
    exact hne (congrArg Prod.fst hh)
  have hb := reflection_matching_budget M (row E w M) (row E v M) O w v hne
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hgap (hout w hw) (hout v hv)
  have hO : O.card≤M.card+R.card-1 := by
    have hcard := Finset.card_union_le (M.erase t₀) R
    rw [Finset.card_erase_of_mem ht₀] at hcard
    have hp := Finset.card_pos.mpr hM
    change O.card≤M.card+R.card-1
    change O.card≤M.card-1+R.card at hcard
    omega
  omega

theorem reflection_budget_bound_right {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) {w v : ℤ} (hw : w∈R) (hv : v∈R)
    (hne : w≠v) (hM : M.Nonempty) :
    2*((col F w M).card+(col F v M).card) ≤ 2*(M.card+L.card-1)+M.card := by
  classical
  let t₁ := M.max' hM
  have ht₁ : t₁∈M := Finset.max'_mem _ _
  let O := (M.erase t₁)∪L
  have hout (b : ℤ) (hb : b∈R) :
      (col F b M).image (fun t => 2*t-b)⊆O := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ht,he⟩ := mem_col.mp ht
    have hbt := h.MR t ht b hb
    have hhigh := Finset.le_max' M t ht
    have hs := h.pred t b he
    rcases Finset.mem_union.mp hs with hs|hs
    · rcases Finset.mem_union.mp hs with hs|hs
      · exact Finset.mem_union_right _ hs
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by omega,hs⟩)
    · have := h.MR t ht _ hs
      omega
  have hgap : ∀ t∈col F w M, ∀ u∈col F v M, t-w≠u-v := by
    intro t ht u hu he
    have hh := h.gap_right (t,w) (mem_col.mp ht).2 (u,v) (mem_col.mp hu).2 (by dsimp; omega)
    exact hne (congrArg Prod.snd hh)
  have hb := reflection_matching_budget M (col F w M) (col F v M) O w v hne
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hgap (hout w hw) (hout v hv)
  have hO : O.card≤M.card+L.card-1 := by
    have hcard := Finset.card_union_le (M.erase t₁) L
    rw [Finset.card_erase_of_mem ht₁] at hcard
    have hp := Finset.card_pos.mpr hM
    change O.card≤M.card-1+L.card at hcard
    omega
  omega

theorem two_left_reflection_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card=2) (hM : M.Nonempty) :
    2*E.card ≤ 2*(M.card+R.card-1)+M.card := by
  obtain ⟨w,v,hne,hset⟩ := Finset.card_eq_two.mp hL
  have hw : w∈L := by simp [hset]
  have hv : v∈L := by simp [hset]
  have h1 := two_rows_capacity E L M w v hw hv hne h.left_sub
  have h2 := reflection_budget_bound h hw hv hne hM
  rw [hL] at h1
  simp at h1
  omega

theorem two_right_reflection_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hR : R.card=2) (hM : M.Nonempty) :
    2*F.card ≤ 2*(M.card+L.card-1)+M.card := by
  obtain ⟨w,v,hne,hset⟩ := Finset.card_eq_two.mp hR
  have hw : w∈R := by simp [hset]
  have hv : v∈R := by simp [hset]
  have h1 := two_cols_capacity F M R w v hw hv hne h.right_sub
  have h2 := reflection_budget_bound_right h hw hv hne hM
  rw [hR] at h1
  simp at h1
  omega

/-- The old extremal capacity and the new reflection matching budget
remove both size-two outer-strip profiles from the thirteen case. -/
theorem regular_thirteen_profiles (l m r : ℕ) (hs : l+m+r=12)
    (h₁ : 13≤l*m) (h₂ : 13≤m*r)
    (h₃ : 26≤(l-1)*m+m*(r-1)+m+1)
    (h₄ : l=2 → 26≤2*(m+r-1)+m)
    (h₅ : r=2 → 26≤2*(m+l-1)+m) :
    (l=3 ∧ m=5 ∧ r=4) ∨
    (l=4 ∧ m=5 ∧ r=3) ∨
    (l=3 ∧ m=6 ∧ r=3) ∨
    (l=4 ∧ m=4 ∧ r=4) := by
  have hm : m≤12 := by omega
  interval_cases m <;> omega

theorem regular_thirteen_window_profiles {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=13)
    (hreg : ∀ a∈S,a<N ∨ ¬ N∣k) (hG : G.card=12) :
    let l := (Lcut G k N).card
    let m := (Mcut G k N).card
    let r := (Rcut G k N).card
    (l=3 ∧ m=5 ∧ r=4) ∨
    (l=4 ∧ m=5 ∧ r=3) ∨
    (l=3 ∧ m=6 ∧ r=3) ∨
    (l=4 ∧ m=4 ∧ r=4) := by
  classical
  let L := Lcut G k N
  let M := Mcut G k N
  let R := Rcut G k N
  let E := cutEdges S G (k+N)
  let F := cutEdges S G (k+2*N)
  have hg : Geometry L M R E F := actual_geometry h hN hreg
  have hE : E.card=13 := (cut_card h hN hreg _ (Or.inl rfl)).trans hS
  have hF : F.card=13 := (cut_card h hN hreg _ (Or.inr rfl)).trans hS
  have hsum : L.card+M.card+R.card=12 := (cut_partition G k N hN).2.trans hG
  have h₁ := Finset.card_le_card hg.left_sub
  have h₂ := Finset.card_le_card hg.right_sub
  rw [hE,Finset.card_product] at h₁
  rw [hF,Finset.card_product] at h₂
  have hLn : L.Nonempty := Finset.card_pos.mp (by
    by_contra! hh
    simp [show L.card=0 by omega] at h₁)
  have hMn : M.Nonempty := Finset.card_pos.mp (by
    by_contra! hh
    simp [show M.card=0 by omega] at h₁)
  have hRn : R.Nonempty := Finset.card_pos.mp (by
    by_contra! hh
    simp [show R.card=0 by omega] at h₂)
  have h₃ := extreme_capacity hg hLn hRn
  rw [hE,hF] at h₃
  apply regular_thirteen_profiles _ _ _ hsum h₁ h₂ (by omega)
  · intro hl
    have hb := two_left_reflection_capacity hg hl hMn
    omega
  · intro hr
    have hb := two_right_reflection_capacity hg hr hMn
    omega

#print axioms reflection_matching_budget
#print axioms reflection_budget_bound
#print axioms reflection_budget_bound_right
#print axioms two_left_reflection_capacity
#print axioms two_right_reflection_capacity
#print axioms regular_thirteen_profiles
#print axioms regular_thirteen_window_profiles
end Erdos650Twelve

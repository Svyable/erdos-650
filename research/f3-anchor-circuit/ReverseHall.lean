import Mathlib

namespace Erdos650ReverseHall

def owners {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (menu : α → Finset β) (T : Finset β) : Finset α :=
  S.filter (fun a => (menu a ∩ T).Nonempty)

/-- The dual surplus condition for an inclusion-minimal Hall obstruction.
It is stronger than just requiring two owners per mark. -/
theorem owner_surplus {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (menu : α → Finset β) (G T : Finset β)
    (hG : S.biUnion menu = G) (hdef : S.card = G.card+1)
    (hmin : ∀ B : Finset α, B ⊆ S → B ≠ S → B.card ≤ (B.biUnion menu).card)
    (hT : T ⊆ G) (hTne : T.Nonempty) :
    T.card+1 ≤ (owners S menu T).card := by
  classical
  let O := owners S menu T
  have hO : O ⊆ S := Finset.filter_subset _ _
  have hone : O.Nonempty := by
    obtain ⟨z,hz⟩ := hTne
    have hzG : z ∈ S.biUnion menu := by rw [hG]; exact hT hz
    obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp hzG
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,⟨z,Finset.mem_inter.mpr ⟨hza,hz⟩⟩⟩⟩
  let B := S \ O
  have hBs : B ⊆ S := Finset.sdiff_subset
  have hBne : B ≠ S := by
    obtain ⟨a,ha⟩ := hone
    intro he
    have hb : a ∈ B := by rw [he]; exact hO ha
    exact (Finset.mem_sdiff.mp hb).2 ha
  have hcap : B.biUnion menu ⊆ G \ T := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp hz
    have ha' := Finset.mem_sdiff.mp ha
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,?_⟩
    · rw [← hG]
      exact Finset.mem_biUnion.mpr ⟨a,ha'.1,hza⟩
    · intro hzT
      exact ha'.2 (Finset.mem_filter.mpr ⟨ha'.1,⟨z,Finset.mem_inter.mpr ⟨hza,hzT⟩⟩⟩)
  have hb := hmin B hBs hBne
  have hc := Finset.card_le_card hcap
  have hs := Finset.card_sdiff_add_card_eq_card hO
  have ht := Finset.card_sdiff_add_card_eq_card hT
  change T.card+1 ≤ O.card
  change B.card+O.card=S.card at hs
  omega

end Erdos650ReverseHall

#print axioms Erdos650ReverseHall.owner_surplus

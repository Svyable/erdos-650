import Mathlib.Combinatorics.Hall.Finite
open Finset
namespace FirstFailure
variable {ι α : Type} [DecidableEq α] {t : ι → Finset α}

theorem minimal (s : Finset ι) (bad : (s.biUnion t).card < s.card) :
    ∃ u ⊆ s, (u.biUnion t).card < u.card ∧
      ∀ v : Finset ι, v ⊂ u → v.card ≤ (v.biUnion t).card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ v : Finset ι, v ⊂ s → v.card ≤ (v.biUnion t).card
    · exact ⟨s, Subset.rfl, bad, h⟩
    simp only [not_forall, not_le] at h
    obtain ⟨v, hv, hd⟩ := h
    obtain ⟨u,hu,w⟩ := ih v hv hd
    exact ⟨u, Subset.trans hu hv.1,w⟩

theorem hall_core [Finite ι] (t : ι → Finset α)
    (fail : ¬ ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ t i) :
    ∃ u : Finset ι, (u.biUnion t).card + 1 = u.card ∧
      (∀ v : Finset ι, v ⊂ u → v.card ≤ (v.biUnion t).card) ∧
      ∀ x ∈ u.biUnion t, ∃ i ∈ u, ∃ j ∈ u, i ≠ j ∧ x ∈ t i ∧ x ∈ t j := by
  classical
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective'] at fail
  simp only [not_forall, not_le] at fail
  obtain ⟨s, hs⟩ := fail
  obtain ⟨u,_,hd,hmin⟩ := minimal s hs
  have rem : ∀ i ∈ u, u.card - 1 ≤ ((u.erase i).biUnion t).card := by
    intro i hi
    simpa only [card_erase_of_mem hi] using hmin _ (erase_ssubset hi)
  have sub : ∀ i, (u.erase i).biUnion t ⊆ u.biUnion t := by
    intro i x hx
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j, (mem_erase.mp hj).2,h⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < u.card by omega)
  have h := (rem i hi).trans (card_le_card (sub i))
  refine ⟨u, by omega, hmin, ?_⟩
  intro x hx
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
  have eq := eq_of_subset_of_card_le (sub a) (show (u.biUnion t).card ≤ _ from
    Nat.le_trans (by omega : (u.biUnion t).card ≤ u.card - 1) (rem a ha))
  rw [← eq] at hx
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp hx
  exact ⟨a,ha,b,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,xa,xb⟩
#print axioms hall_core
end FirstFailure

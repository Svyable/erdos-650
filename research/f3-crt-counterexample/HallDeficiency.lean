import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum

namespace Erdos650Projection

/-- Add the same finite dummy menu to every row.  Hall then checks the desired
deficit condition rather than the existence of a perfect all-real matching. -/
theorem hall_with_dummy {ι α : Type*} [Finite ι] [DecidableEq α]
    (t : ι → Finset α) (d : ℕ)
    (h : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card + d) :
    ∃ f : ι → α ⊕ Fin d, Function.Injective f ∧
      ∀ i a, f i = Sum.inl a → a ∈ t i := by
  classical
  let left : α ↪ α ⊕ Fin d := ⟨Sum.inl, Sum.inl_injective⟩
  let right : Fin d ↪ α ⊕ Fin d := ⟨Sum.inr, Sum.inr_injective⟩
  let D : Finset (α ⊕ Fin d) := Finset.univ.map right
  let T (i : ι) := (t i).map left ∪ D
  obtain ⟨f, hf, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp (by
      intro s
      by_cases hs : s.Nonempty
      · let U := (s.biUnion t).map left
        have hdis : Disjoint U D := by
          rw [Finset.disjoint_left]
          intro a ha hb
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp (show a ∈ (s.biUnion t).map left from ha)
          obtain ⟨_, _, hh⟩ := Finset.mem_map.mp hb
          cases hh
        have hSub : U ∪ D ⊆ s.biUnion T := by
          intro a ha
          rcases Finset.mem_union.mp ha with ha | ha
          · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (show a ∈ (s.biUnion t).map left from ha)
            obtain ⟨i, hi, hb'⟩ := Finset.mem_biUnion.mp hb
            exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨b, hb', rfl⟩)⟩
          · obtain ⟨i, hi⟩ := hs
            exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union_right _ ha⟩
        calc
          s.card ≤ (s.biUnion t).card + d := h s
          _ = (U ∪ D).card := by
            rw [Finset.card_union_of_disjoint hdis]
            simp [U, D]
          _ ≤ (s.biUnion T).card := Finset.card_le_card hSub
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        simp [he])
  refine ⟨f, hf, ?_⟩
  intro i a hfa
  have hm := hfmem i
  rw [hfa] at hm
  rcases Finset.mem_union.mp hm with hleft | hright
  · obtain ⟨b, hb, hh⟩ := Finset.mem_map.mp hleft
    have : b = a := left.injective hh
    simpa [this] using hb
  · obtain ⟨b, _, hh⟩ := Finset.mem_map.mp hright
    cases hh

/-- Extract the actual matches without counting dummy vertices. -/
theorem hall_deficiency_matching {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ι → Finset α) (d : ℕ)
    (h : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card + d) :
    ∃ s : Finset ι, Fintype.card ι ≤ s.card + d ∧
      ∃ g : {i // i ∈ s} → α, Function.Injective g ∧ ∀ i : {i // i ∈ s}, g i ∈ t i := by
  classical
  obtain ⟨f, hf, hmem⟩ := hall_with_dummy t d h
  let s : Finset ι := Finset.univ.filter fun i => ∃ a, f i = Sum.inl a
  let u : Finset ι := Finset.univ \ s
  have hs (i : {i // i ∈ s}) : ∃ a, f (i : ι) = Sum.inl a :=
    (Finset.mem_filter.mp i.property).2
  have hu (i : {i // i ∈ u}) : ∃ a, f (i : ι) = Sum.inr a := by
    cases hfi : f (i : ι) with
    | inl a =>
      exact False.elim ((Finset.mem_sdiff.mp i.property).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, hfi⟩⟩))
    | inr a => exact ⟨a, rfl⟩
  choose g hg using hs
  choose q hq using hu
  have hinj : Function.Injective q := by
    intro i j hij
    apply Subtype.ext
    apply hf
    rw [hq, hq, hij]
  have hcard := Fintype.card_le_of_injective q hinj
  have hd : u.card ≤ d := by simpa using hcard
  have hsum : u.card + s.card = Fintype.card ι := by
    simpa [u] using Finset.card_sdiff_add_card_eq_card (s := s) (t := Finset.univ)
      (Finset.subset_univ s)
  refine ⟨s, by omega, g, ?_, fun i => hmem _ _ (hg i)⟩
  intro i j hij
  apply Subtype.ext
  apply hf
  rw [hg, hg, hij]

end Erdos650Projection

#print axioms Erdos650Projection.hall_with_dummy
#print axioms Erdos650Projection.hall_deficiency_matching

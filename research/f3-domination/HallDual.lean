import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace KernelTree.HallDual

/-- Complement-counting core: a nonempty set of marks must have strictly
more incident labels in a deficiency-one minimal Hall obstruction.
The empty complement case is handled separately by the caller. -/
theorem strict_expansion_of_complement
    (labels marks incident chosen : Nat)
    (hdef : labels = marks + 1)
    (hinc : incident ≤ labels)
    (hchosen : chosen ≤ marks)
    (hhall : labels - incident ≤ marks - chosen) :
    chosen + 1 ≤ incident := by
  omega

/-- A failed dual expansion forces a primal Hall violation on the
complement of the incident labels. -/
theorem complement_violation
    (labels marks incident chosen : Nat)
    (hdef : labels = marks + 1)
    (hinc : incident ≤ labels)
    (hchosen : chosen ≤ marks)
    (hbad : incident ≤ chosen) :
    marks - chosen < labels - incident := by
  omega

/-- The graph interface retains the full incidence relation. A label
outside the incident set has no edge into the chosen marks. -/
theorem no_crossing {L M : Type} [DecidableEq L] [DecidableEq M]
    (A : Finset L) (T : Finset M) (E : L → M → Prop)
    [DecidableRel E]
    {a : L} (ha : a ∈ A)
    (hout : a ∉ A.filter (fun l => ∃ m ∈ T, E l m))
    {m : M} (hm : m ∈ T) : ¬ E a m := by
  intro he
  apply hout
  exact Finset.mem_filter.mpr ⟨ha, m, hm, he⟩

#print axioms strict_expansion_of_complement
#print axioms complement_violation
#print axioms no_crossing

/-- Full finite-incidence bridge. The Hall premise is required only for
proper label subsets; nonempty incidence makes the complement proper. -/
theorem strict_expansion {L M : Type} [DecidableEq L] [DecidableEq M]
    (A : Finset L) (B T : Finset M) (E : L → M → Prop)
    [DecidableRel E]
    (hT : T ⊆ B)
    (hdef : A.card = B.card + 1)
    (hincident : (A.filter (fun l => ∃ m ∈ T, E l m)).Nonempty)
    (hhall : ∀ S : Finset L, S ⊆ A → S ≠ A →
      S.card ≤ (B.filter (fun m => ∃ l ∈ S, E l m)).card) :
    T.card + 1 ≤ (A.filter (fun l => ∃ m ∈ T, E l m)).card := by
  let I := A.filter (fun l => ∃ m ∈ T, E l m)
  let S := A \ I
  have hI : I ⊆ A := Finset.filter_subset _ _
  have hS : S ⊆ A := Finset.sdiff_subset
  have hproper : S ≠ A := by
    obtain ⟨a, ha⟩ := hincident
    intro heq
    have hs : a ∈ S := heq.symm ▸ hI ha
    exact (Finset.mem_sdiff.mp hs).2 ha
  have hcross : B.filter (fun m => ∃ l ∈ S, E l m) ⊆ B \ T := by
    intro m hm
    obtain ⟨hmB, l, hl, he⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_sdiff.mpr ⟨hmB, ?_⟩
    intro hmT
    exact (Finset.mem_sdiff.mp hl).2
      (Finset.mem_filter.mpr ⟨hS hl, m, hmT, he⟩)
  have hc := (hhall S hS hproper).trans (Finset.card_le_card hcross)
  have hsCard : S.card = A.card - I.card := Finset.card_sdiff_of_subset hI
  have htCard : (B \ T).card = B.card - T.card := Finset.card_sdiff_of_subset hT
  rw [hsCard, htCard] at hc
  exact strict_expansion_of_complement A.card B.card I.card T.card
    hdef (Finset.card_le_card hI) (Finset.card_le_card hT) hc

#print axioms strict_expansion

/-- A mark subset with too few possible incident labels excludes every
completion contained in the available pool. This is an incidence bound,
not a claim that the available labels are simultaneously realizable. -/
theorem pool_cut {L M : Type} [DecidableEq L] [DecidableEq M]
    (A R : Finset L) (T : Finset M) (E : L → M → Prop)
    [DecidableRel E]
    (hAR : A ⊆ R)
    (hcap : (R.filter (fun l => ∃ m ∈ T, E l m)).card ≤ T.card)
    (hexpand : T.card + 1 ≤
      (A.filter (fun l => ∃ m ∈ T, E l m)).card) : False := by
  have hsub : A.filter (fun l => ∃ m ∈ T, E l m) ⊆
      R.filter (fun l => ∃ m ∈ T, E l m) := by
    intro l hl
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hAR ha, he⟩
  have hc := Finset.card_le_card hsub
  omega

#print axioms pool_cut

end KernelTree.HallDual

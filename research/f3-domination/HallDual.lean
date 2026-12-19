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

end KernelTree.HallDual

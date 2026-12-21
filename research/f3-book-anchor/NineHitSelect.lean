import NineHitIncidence
import NineHitGraph
set_option warningAsError true
set_option autoImplicit false
namespace Erdos650NineHit

/-- Choosing one legal pair per selected step never counts a pair twice:
an ordered gap uniquely decodes the selected step. -/
theorem select_charge_pairs {N d : Int} {steps : List Nat} {marks : List Nat}
    (hsteps : steps.Nodup)
    (hrow : ∀ f ∈ steps, ∃ a ∈ marks, ∃ b ∈ marks,
      OffCharge N d (Int.ofNat f) (Int.ofNat a) (Int.ofNat b)) :
    ∃ charges : List (Nat × Nat),
      charges.Nodup ∧ charges.length = steps.length ∧
      ∀ e ∈ charges, e.1 ∈ marks ∧ e.2 ∈ marks ∧ e.1 < e.2 ∧
        ∃ f ∈ steps, OffCharge N d (Int.ofNat f) (Int.ofNat e.1) (Int.ofNat e.2) := by
  classical
  let witness (f : Nat) : Nat × Nat := if h : f ∈ steps then
    (Classical.choose (hrow f h), Classical.choose (Classical.choose_spec (hrow f h)).2)
    else (0,0)
  have spec (f : Nat) (hf : f ∈ steps) :
      (witness f).1 ∈ marks ∧ (witness f).2 ∈ marks ∧
      OffCharge N d (Int.ofNat f) (Int.ofNat (witness f).1) (Int.ofNat (witness f).2) := by
    simp only [witness, dif_pos hf]
    exact ⟨(Classical.choose_spec (hrow f hf)).1,
      Classical.choose_spec ((Classical.choose_spec (hrow f hf)).2)⟩
  refine ⟨steps.map witness, List.pairwise_map.mpr ?_, List.length_map witness, ?_⟩
  · refine hsteps.imp_of_mem ?_
    intro f g hf hg hne hfg
    apply hne
    have ff := (spec f hf).2.2
    have gg := (spec g hg).2.2
    rw [hfg] at ff
    exact Int.ofNat_inj.mp (offCharge_unique ff gg)
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨h₁,h₂,h₃⟩ := spec f hf
    exact ⟨h₁,h₂,Int.ofNat_lt.mp h₃.1, f,hf,h₃⟩

#print axioms select_charge_pairs
end Erdos650NineHit

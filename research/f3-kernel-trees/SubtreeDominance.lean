/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import TreeSound

set_option autoImplicit false

namespace KernelTree

/-- An old state covers a new one when all its chosen blocks stay chosen,
its mask is well formed, and its live suffix admits both the new live choices
and every newly chosen block. No equality of prefixes or masks is required. -/
def StateCovers (vs : List Vtx) (old new : St) : Prop :=
  (∀ b ∈ old.P, b ∈ new.P) ∧
  (∀ w, old.C.testBit w = true → w < vs.length) ∧
  (∀ w, new.C.testBit w = true → old.C.testBit w = true) ∧
  (∀ b ∈ new.P, b ∉ old.P →
    ∃ w y, old.C.testBit w = true ∧ vs[w]? = some y ∧ y.b = b)

theorem StateCovers.inv {vs : List Vtx} {old new : St}
    {S : Finset PacketSixteen.Block} (h : StateCovers vs old new)
    (hs : Inv vs S new.P new.C) : Inv vs S old.P old.C := by
  obtain ⟨chosen, well, mask, moved⟩ := h
  obtain ⟨inS, live, _⟩ := hs
  refine ⟨fun b hb => inS b (chosen b hb), ?_, well⟩
  intro b hb hOld
  by_cases hNew : conv b ∈ new.P
  · exact moved (conv b) hNew hOld
  · obtain ⟨w, y, hw, hv, he⟩ := live b hb hNew
    exact ⟨w, y, mask w hw, hv, he⟩

/-- A closed donor refutes every state it covers. This is directional:
reusing the closed narrower state to refute the broader one is not justified. -/
theorem StateCovers.close {vs : List Vtx} {old new : St}
    {S : Finset PacketSixteen.Block} (h : StateCovers vs old new)
    (hc : Closed vs S old) : Closed vs S new :=
  fun hs => hc (h.inv hs)

private def demoBlock : Block := ⟨0, 1, 2, 1, 2, 3⟩
private def demoTable : List Vtx := [⟨demoBlock, 0⟩]

/-- The inclusion child is covered by its parent, but not vice versa. -/
theorem stateCovers_inclusion_child :
    StateCovers demoTable ⟨[], 1⟩ ⟨[demoBlock], 0⟩ := by
  refine ⟨by simp, ?_, by simp, ?_⟩
  · intro w hw
    have hw0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hw
    simp [hw0, demoTable]
  · intro b hb _
    have e : b = demoBlock := by simpa using hb
    subst b
    exact ⟨0, ⟨demoBlock, 0⟩, rfl, rfl, rfl⟩

theorem stateCovers_reverse_rejected :
    ¬ StateCovers demoTable ⟨[demoBlock], 0⟩ ⟨[], 1⟩ := by
  intro h
  have hb := h.1 demoBlock (by simp)
  simp at hb

theorem stateCovers_missing_moved_block_rejected :
    ¬ StateCovers demoTable ⟨[], 0⟩ ⟨[demoBlock], 0⟩ := by
  intro h
  obtain ⟨w, _, hw, _, _⟩ := h.2.2.2 demoBlock (by simp) (by simp)
  simp at hw

end KernelTree

#print axioms KernelTree.StateCovers.inv
#print axioms KernelTree.StateCovers.close
#print axioms KernelTree.stateCovers_inclusion_child
#print axioms KernelTree.stateCovers_reverse_rejected
#print axioms KernelTree.stateCovers_missing_moved_block_rejected

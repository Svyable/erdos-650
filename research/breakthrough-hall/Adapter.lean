import PrimitiveCuts
import HallCritical

/-! Literal integration into the parent arithmetic-neighborhood API. -/
namespace BreakthroughPorts.Hall650
open Finset

theorem target_neighbors_eq (V S : Finset ℕ) :
    neighbors V S = Erdos650.PrimitiveCut.neighbors V S := rfl

def targetDeficiency (V S : Finset ℕ) : ℤ :=
  (S.card : ℤ) - ((Erdos650.PrimitiveCut.neighbors V S).card : ℤ)

theorem target_critical_uncross (V U A B : Finset ℕ) (d : ℤ)
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hmax : ∀ S : Finset ℕ, S ⊆ U → targetDeficiency V S ≤ d)
    (hda : targetDeficiency V A=d) (hdb : targetDeficiency V B=d) :
    targetDeficiency V (A∩B)=d ∧ targetDeficiency V (A∪B)=d ∧
      Erdos650.PrimitiveCut.neighbors V (A∩B)=
        Erdos650.PrimitiveCut.neighbors V A∩Erdos650.PrimitiveCut.neighbors V B :=
  critical_uncross V U A B d hA hB hmax hda hdb

#print axioms BreakthroughPorts.Hall650.target_neighbors_eq
#print axioms BreakthroughPorts.Hall650.target_critical_uncross
end BreakthroughPorts.Hall650

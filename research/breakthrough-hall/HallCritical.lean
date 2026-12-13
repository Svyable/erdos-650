import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Port 03: critical Hall cuts for the actual divisor neighborhoods

Source mechanism: PaperLib/Combinatorics/Hall/CriticalSet.lean,
google-deepmind/formal-papers@6fbdced1be1cb1154052f19f5ca64052e32dc819.
Independent specialization to the literal neighbors definition in
Svyable/erdos-650 PR23, PrimitiveCuts.lean @ dad027ff381d9f041c0248ad771220d869c73d9b.
No TauCeti dependency or borrowed proof status.

This is the arithmetic critical-set interface, not f3(12).
-/

namespace BreakthroughPorts.Hall650
open Finset

def neighbors (V S : Finset ℕ) : Finset ℕ :=
  V.filter fun z => ∃ a ∈ S, a ∣ z

def deficiency (V S : Finset ℕ) : ℤ :=
  (S.card : ℤ) - ((neighbors V S).card : ℤ)

theorem neighbors_biUnion (V S : Finset ℕ) :
    neighbors V S = S.biUnion (fun a => V.filter (fun z => a ∣ z)) := by
  ext z
  simp only [neighbors, mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hz,a,ha,had⟩
    exact ⟨a,ha,hz,had⟩
  · rintro ⟨a,ha,hz,had⟩
    exact ⟨hz,a,ha,had⟩

theorem neighbors_union (V A B : Finset ℕ) :
    neighbors V (A ∪ B)=neighbors V A ∪ neighbors V B := by
  simp only [neighbors_biUnion, union_biUnion]

theorem neighbors_inter_subset (V A B : Finset ℕ) :
    neighbors V (A ∩ B) ⊆ neighbors V A ∩ neighbors V B := by
  intro z hz
  obtain ⟨hv,a,ha,hdiv⟩ := mem_filter.mp hz
  obtain ⟨haA,haB⟩ := mem_inter.mp ha
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hv,a,haA,hdiv⟩,
    mem_filter.mpr ⟨hv,a,haB,hdiv⟩⟩

/-- Exact uncrossing for maximum SIGNED deficiency, over subsets of the
same fixed label universe U. Both critical sets and their intersection
use the actual common ambient multiples window V. -/
theorem critical_uncross (V U A B : Finset ℕ) (d : ℤ)
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hmax : ∀ S : Finset ℕ, S ⊆ U → deficiency V S ≤ d)
    (hda : deficiency V A=d) (hdb : deficiency V B=d) :
    deficiency V (A∩B)=d ∧ deficiency V (A∪B)=d ∧
      neighbors V (A∩B)=neighbors V A∩neighbors V B := by
  have hAB := card_union_add_card_inter A B
  have hNV := card_union_add_card_inter (neighbors V A) (neighbors V B)
  rw [← neighbors_union] at hNV
  have hsub := neighbors_inter_subset V A B
  have hle := card_le_card hsub
  have hI := hmax (A∩B) (inter_subset_left.trans hA)
  have hU := hmax (A∪B) (union_subset hA hB)
  unfold deficiency at hda hdb hI hU ⊢
  refine ⟨by omega,by omega,?_⟩
  exact eq_of_subset_of_card_le hsub (by omega)

/-- The least-cardinality maximizer is contained in EVERY maximizer.
This is the core to use in the actual arithmetic cut search. -/
theorem least_critical_subset (V U A B : Finset ℕ) (d : ℤ)
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hmax : ∀ S : Finset ℕ, S ⊆ U → deficiency V S ≤ d)
    (hda : deficiency V A=d) (hdb : deficiency V B=d)
    (hmin : ∀ S : Finset ℕ, S ⊆ U → deficiency V S=d → A.card ≤ S.card) :
    A ⊆ B := by
  have h := critical_uncross V U A B d hA hB hmax hda hdb
  have hi := hmin (A∩B) (inter_subset_left.trans hA) h.1
  have he : A∩B=A := eq_of_subset_of_card_le inter_subset_left hi
  intro a ha
  have hm : a∈A∩B := by rwa [he]
  exact (mem_inter.mp hm).2

/-- No two positive maximum-deficiency cuts can be disjoint. -/
theorem positive_critical_inter_nonempty (V U A B : Finset ℕ) (d : ℤ)
    (hd : 0<d) (hA : A ⊆ U) (hB : B ⊆ U)
    (hmax : ∀ S : Finset ℕ, S ⊆ U → deficiency V S ≤ d)
    (hda : deficiency V A=d) (hdb : deficiency V B=d) :
    (A∩B).Nonempty := by
  have h := (critical_uncross V U A B d hA hB hmax hda hdb).1
  by_contra hnone
  rw [Finset.not_nonempty_iff_eq_empty.mp hnone] at h
  simp [deficiency,neighbors] at h
  omega

/-- A shared realized multiple must actually have a common divisor
label inside the two critical cuts, not merely separate labels. -/
theorem common_multiple_has_common_label (V U A B : Finset ℕ) (d : ℤ)
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hmax : ∀ S : Finset ℕ, S ⊆ U → deficiency V S ≤ d)
    (hda : deficiency V A=d) (hdb : deficiency V B=d)
    {z : ℕ} (hzA : z∈neighbors V A) (hzB : z∈neighbors V B) :
    ∃ a ∈ A∩B, a ∣ z := by
  have he := (critical_uncross V U A B d hA hB hmax hda hdb).2.2
  have hz : z∈neighbors V (A∩B) := by
    rw [he]
    exact mem_inter.mpr ⟨hzA,hzB⟩
  exact (mem_filter.mp hz).2

#print axioms BreakthroughPorts.Hall650.neighbors_biUnion
#print axioms BreakthroughPorts.Hall650.neighbors_union
#print axioms BreakthroughPorts.Hall650.neighbors_inter_subset
#print axioms BreakthroughPorts.Hall650.critical_uncross
#print axioms BreakthroughPorts.Hall650.least_critical_subset
#print axioms BreakthroughPorts.Hall650.positive_critical_inter_nonempty
#print axioms BreakthroughPorts.Hall650.common_multiple_has_common_label

end BreakthroughPorts.Hall650

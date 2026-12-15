import KitCost

namespace Erdos650Three
open Finset

/-- Combining two kits by a dilation large enough to make their positive
differences disjoint; sharing between point sets is permitted. -/
theorem K_subadd (m n : ℕ) : K (m+n) ≤ K m + K n := by
  classical
  obtain ⟨A, ⟨D,p,hm,hA⟩, cA⟩ := K_hit m
  obtain ⟨B, ⟨E,q,hn,hB⟩, cB⟩ := K_hit n
  let C := D.sup id + 1
  have hC : 0 < C := by dsimp [C]; omega
  have hinj : Function.Injective (C * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hC h
  let E' := E.image (C * ·)
  let B' := B.image (C * ·)
  have hdis : Disjoint D E' := by
    rw [Finset.disjoint_left]
    intro d hd he
    obtain ⟨e,hee,rfl⟩ := Finset.mem_image.mp he
    have he1 : 1 ≤ e := (hB e hee).1
    have hz := Nat.mul_le_mul_left C he1
    have ht := Finset.le_sup (f := id) hd
    simp only [id_eq, Nat.mul_one] at hz ht
    change D.sup id + 1 ≤ C * e at hz
    omega
  let start (d : ℕ) : ℕ := if d ∈ D then p d else C*q (d/C)
  have hkit : APKit (m+n) (A ∪ B') := by
    refine ⟨D ∪ E',start,?_ ,?_⟩
    · rw [Finset.card_union_of_disjoint hdis,hm]
      dsimp [E']
      rw [Finset.card_image_of_injective _ hinj, hn]
    · intro d hd
      rcases Finset.mem_union.mp hd with hd | he
      · obtain ⟨h0,h1,h2,h3⟩ := hA d hd
        have hs : start d = p d := by simp [start, hd]
        simpa only [hs] using
          And.intro h0 ⟨Finset.mem_union_left B' h1, Finset.mem_union_left B' h2, Finset.mem_union_left B' h3⟩
      · have hd : d ∉ D := fun h => (Finset.disjoint_left.mp hdis) h he
        obtain ⟨e,hee,rfl⟩ := Finset.mem_image.mp he
        have hepos := (hB e hee).1
        have h_start : start (C*e) = C*q e := by
          have hs : start (C*e) = C*q ((C*e)/C) := by simp [start, hd]
          rw [hs, Nat.mul_comm C e, Nat.mul_div_cancel _ hC]
        refine ⟨Nat.mul_pos hC hepos, ?_,?_,?_⟩
        · rw [h_start]
          exact Finset.mem_union_right A (Finset.mem_image.mpr ⟨q e,(hB e hee).2.1,rfl⟩)
        · rw [h_start]
          exact Finset.mem_union_right A (Finset.mem_image.mpr ⟨q e+e,(hB e hee).2.2.1,by ring⟩)
        · rw [h_start]
          exact Finset.mem_union_right A (Finset.mem_image.mpr ⟨q e+2*e,(hB e hee).2.2.2,by ring⟩)
  have hcard : (A ∪ B').card ≤ K m + K n := by
    apply (Finset.card_union_le A B').trans
    have hB' : B'.card ≤ B.card := Finset.card_image_le
    omega
  exact (K_le_of_kit hkit).trans hcard

#print axioms K_subadd
end Erdos650Three

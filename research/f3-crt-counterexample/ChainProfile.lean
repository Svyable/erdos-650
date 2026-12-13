import Mathlib

namespace Erdos650ChainProfile

/-- Capacity of a product of two chains, intersected with c sum levels. -/
def chainCap (a b c : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (min a b), min c (a + b - 1 - 2*i)

def permCap (a b c : ℕ) : ℕ :=
  min (chainCap a b c) (min (chainCap a c b) (chainCap b c a))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profile14 :
    ∀ a b c : Fin 14, 0 < a.val → a.val ≤ b.val → b.val ≤ c.val →
      a.val + b.val + c.val ≤ 13 → 14 ≤ permCap a.val b.val c.val →
      a.val = 4 ∧ b.val = 4 ∧ c.val = 5 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profile15 :
    ∀ a b c : Fin 15, 0 < a.val → a.val ≤ b.val → b.val ≤ c.val →
      a.val + b.val + c.val ≤ 14 → 15 ≤ permCap a.val b.val c.val →
      (a.val = 4 ∧ b.val = 4 ∧ c.val = 6) ∨
      (a.val = 4 ∧ b.val = 5 ∧ c.val = 5) := by decide

abbrev Cell := Fin 4 × Fin 4

def topPath : Finset Cell :=
  {(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(3,3)}

def bottomPath : Finset Cell :=
  {(0,0),(1,0),(2,0),(3,0),(3,1),(3,2),(3,3)}

def corners : Finset Cell := {(0,0),(3,3)}

/-- Saturation at 14: two monotone boundary paths consume both missing cells,
so the only absent cells must be the common two corners. -/
theorem missing_corners (A : Finset Cell) (hA : 14 ≤ A.card)
    (hP : (A ∩ topPath).card ≤ 5) (hQ : (A ∩ bottomPath).card ≤ 5) :
    (Finset.univ \ A : Finset Cell) = corners := by
  let D := (Finset.univ \ A : Finset Cell)
  have hU : (Finset.univ : Finset Cell).card = 16 := by decide
  have hD : D.card = 16 - A.card := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), hU]
  have hp : topPath.card = 7 := by decide
  have hq : bottomPath.card = 7 := by decide
  have hP' : 2 ≤ (topPath \ A).card := by
    rw [Finset.card_sdiff, hp]
    omega
  have hQ' : 2 ≤ (bottomPath \ A).card := by
    rw [Finset.card_sdiff, hq]
    omega
  have hsP : topPath \ A ⊆ D := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  have hsQ : bottomPath \ A ⊆ D := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  have heP : topPath \ A = D := Finset.eq_of_subset_of_card_le hsP (by omega)
  have heQ : bottomPath \ A = D := Finset.eq_of_subset_of_card_le hsQ (by omega)
  have hmeet : topPath ∩ bottomPath = corners := by decide
  have hsub : D ⊆ corners := by
    intro x hx
    have hxP : x ∈ topPath \ A := by rw [heP]; exact hx
    have hxQ : x ∈ bottomPath \ A := by rw [heQ]; exact hx
    rw [← hmeet]
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxP).1, (Finset.mem_sdiff.mp hxQ).1⟩
  have hc : corners.card = 2 := by decide
  have hlow : (topPath \\ A).card ≤ D.card := Finset.card_le_card hsP
  have hlow' : 2 ≤ D.card := le_trans hP' hlow
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hc]; exact hlow')

/-- A full five-slot strictly ordered path must use the ranks in order. -/
theorem rank5_id (f : Fin 5 → Fin 5) (h : StrictMono f) (i : Fin 5) :
    f i = i := by
  have h01 := h (show (0 : Fin 5) < 1 by decide)
  have h12 := h (show (1 : Fin 5) < 2 by decide)
  have h23 := h (show (2 : Fin 5) < 3 by decide)
  have h34 := h (show (3 : Fin 5) < 4 by decide)
  have e0 : (f 0).val = 0 := by omega
  have e1 : (f 1).val = 1 := by omega
  have e2 : (f 2).val = 2 := by omega
  have e3 : (f 3).val = 3 := by omega
  have e4 : (f 4).val = 4 := by omega
  fin_cases i
  · exact Fin.ext e0
  · exact Fin.ext e1
  · exact Fin.ext e2
  · exact Fin.ext e3
  · exact Fin.ext e4

/-- The three possible orientations of the two equal-sized pools.
Rank equality gives a repeated code, contrary to injectivity. -/
theorem collision_WV (w v : Fin 4 → ℤ)
    (h1 : w 0 + v 1 = w 1 + v 0)
    (h2 : w 0 + v 2 = w 1 + v 1) :
    2*w 0 + v 2 = 2*w 1 + v 0 := by linarith

theorem collision_WS (w s : Fin 4 → ℤ)
    (h : s 2 - w 1 = s 1 - w 2) :
    w 1 + s 1 = w 2 + s 2 := by linarith

theorem collision_VS (v s : Fin 4 → ℤ)
    (h1 : s 1 - v 0 = s 0 - v 1)
    (h2 : s 1 - v 1 = s 0 - v 2) :
    2*s 0 - v 2 = 2*s 1 - v 0 := by linarith

end Erdos650ChainProfile

#print axioms Erdos650ChainProfile.profile14
#print axioms Erdos650ChainProfile.profile15
#print axioms Erdos650ChainProfile.missing_corners
#print axioms Erdos650ChainProfile.rank5_id
#print axioms Erdos650ChainProfile.collision_WV
#print axioms Erdos650ChainProfile.collision_WS
#print axioms Erdos650ChainProfile.collision_VS

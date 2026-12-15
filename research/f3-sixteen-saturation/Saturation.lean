import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
A capacity inequality at equality secretly fills every cell outside
the divisible-multiple rectangle. The algebraic shadow is a forced
two-edge path too long to fit within two length-N cut gaps.

These lemmas are structural. Their hypotheses must still be derived
from the exact Data/WindowBudget predicates to exclude the 16-label
symmetric Hall-deficient window. No f3(16) claim is made here.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Saturation
open Finset

/-- A 25-cell universe, a distinguished 12-cell rectangle and 16
occupied cells with at most 3 inside the rectangle must occupy all
13 cells OUTSIDE the rectangle. Pure finite-set rigidity. -/
theorem saturated_complement {α : Type*} [DecidableEq α]
    (U P E : Finset α)
    (hPU : P ⊆ U) (hEU : E ⊆ U)
    (hU : U.card = 25) (hP : P.card = 12) (hE : E.card = 16)
    (hcap : (P ∩ E).card ≤ 3) :
    U \ P ⊆ E := by
  have hleft : (U \ P).card = 13 := by
    have h := card_sdiff_add_card_eq_card hPU
    omega
  have hright : 13 ≤ (E \ P).card := by
    have h := card_sdiff_add_card_inter E P
    have hc : (E ∩ P).card ≤ 3 := by simpa only [inter_comm] using hcap
    omega
  have hsub : E \ P ⊆ U \ P :=
    sdiff_subset_sdiff hEU (Subset.refl P)
  have heq : E \ P = U \ P :=
    eq_of_subset_of_card_le hsub (by omega)
  intro e he
  have hmem : e ∈ E \ P := by simpa only [heq] using he
  exact (mem_sdiff.mp hmem).1

/-- Special cells in the left and right bands, and one non-special
middle cell. When both cuts saturate, it must be connected to every
special left and right mark. No geometric assumptions are needed. -/
theorem forced_middle_crossings
    (L M R LA MA RA : Finset ℤ) (E F : Finset (ℤ × ℤ))
    (hL : L.card = 5) (hM : M.card = 5) (hR : R.card = 5)
    (hLA : LA.card = 3) (hMA : MA.card = 4) (hRA : RA.card = 3)
    (hsL : LA ⊆ L) (hsM : MA ⊆ M) (hsR : RA ⊆ R)
    (heSub : E ⊆ L ×ˢ M) (hfSub : F ⊆ M ×ˢ R)
    (heCard : E.card = 16) (hfCard : F.card = 16)
    (heCap : ((LA ×ˢ MA) ∩ E).card ≤ 3)
    (hfCap : ((MA ×ˢ RA) ∩ F).card ≤ 3)
    (u v z : ℤ) (hu : u ∈ LA) (hv : v ∈ RA)
    (hz : z ∈ M) (hnz : z ∉ MA) :
    (u,z) ∈ E ∧ (z,v) ∈ F := by
  have hU1 : (L ×ˢ M).card = 25 := by
    rw [card_product, hL, hM]
  have hP1 : (LA ×ˢ MA).card = 12 := by
    rw [card_product, hLA, hMA]
  have hU2 : (M ×ˢ R).card = 25 := by
    rw [card_product, hM, hR]
  have hP2 : (MA ×ˢ RA).card = 12 := by
    rw [card_product, hMA, hRA]
  have hcross1 := saturated_complement (L ×ˢ M) (LA ×ˢ MA) E
    (product_subset_product hsL hsM) heSub hU1 hP1 heCard heCap
  have hcross2 := saturated_complement (M ×ˢ R) (MA ×ˢ RA) F
    (product_subset_product hsM hsR) hfSub hU2 hP2 hfCard hfCap
  constructor
  · apply hcross1
    rw [mem_sdiff]
    constructor
    · exact mem_product.mpr ⟨hsL hu, hz⟩
    · intro e
      exact hnz (mem_product.mp e).2
  · apply hcross2
    rw [mem_sdiff]
    constructor
    · exact mem_product.mpr ⟨hz, hsR hv⟩
    · intro e
      exact hnz (mem_product.mp e).1

/-- Two consecutive cut edges, each of length at most N, cannot
span nine positive steps of size a when N is less than 4a. -/
theorem forbidden_nine_step_span (a N u z v : ℤ)
    (ha : 0 < a) (hN : N < 4 * a)
    (hspan : v - u = 9 * a)
    (hleft : z - u ≤ N) (hright : v - z ≤ N) : False := by
  omega

/-- Algebraic two-cut no-go theorem: any saturated pair of 5-by-5
grids and ten consecutive a-multiples cannot coexist with an
intermediate non-a-divisible mark and cut gap bound N < 4a. -/
theorem saturated_two_cut_obstruction
    (L M R LA MA RA : Finset ℤ) (E F : Finset (ℤ × ℤ))
    (hL : L.card = 5) (hM : M.card = 5) (hR : R.card = 5)
    (hLA : LA.card = 3) (hMA : MA.card = 4) (hRA : RA.card = 3)
    (hsL : LA ⊆ L) (hsM : MA ⊆ M) (hsR : RA ⊆ R)
    (heSub : E ⊆ L ×ˢ M) (hfSub : F ⊆ M ×ˢ R)
    (heCard : E.card = 16) (hfCard : F.card = 16)
    (heCap : ((LA ×ˢ MA) ∩ E).card ≤ 3)
    (hfCap : ((MA ×ˢ RA) ∩ F).card ≤ 3)
    (a N u v z : ℤ) (ha : 0 < a) (hN : N < 4*a)
    (hspan : v-u = 9*a)
    (hu : u ∈ LA) (hv : v ∈ RA)
    (hz : z ∈ M) (hnz : z ∉ MA)
    (heGap : ∀ e ∈ E, e.2 - e.1 ≤ N)
    (hfGap : ∀ e ∈ F, e.2 - e.1 ≤ N) : False := by
  obtain ⟨he, hf⟩ := forced_middle_crossings
    L M R LA MA RA E F hL hM hR hLA hMA hRA
    hsL hsM hsR heSub hfSub heCard hfCard heCap hfCap
    u v z hu hv hz hnz
  exact forbidden_nine_step_span a N u z v ha hN hspan
    (heGap (u,z) he) (hfGap (z,v) hf)

end Erdos650Saturation

#print axioms Erdos650Saturation.saturated_complement
#print axioms Erdos650Saturation.forced_middle_crossings
#print axioms Erdos650Saturation.forbidden_nine_step_span
#print axioms Erdos650Saturation.saturated_two_cut_obstruction

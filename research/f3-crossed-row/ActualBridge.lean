import CrossedRow
import F3TenEndpoint

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650CrossedRow
open Finset
open scoped BigOperators
open Erdos650TenEndpoint

theorem actual_good_le_nine (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N)
    (hg : (neighbors N x S).card≤11) :
    (S.filter (Good N x)).card≤9 := by
  obtain ⟨L,M,R,P,hs,hcard,hsub,hAP,hgap⟩ := good_model S N x hS
  have hle : (interiorNeighbors N x S).card≤(neighbors N x S).card :=
    (Finset.card_erase_le).trans Finset.card_erase_le
  rw [← hcard]
  exact ap_eleven_capacity L M R P (by omega) hsub hAP hgap

theorem actual_aligned_good_le_six (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N)
    (hg : (neighbors N x S).card≤11)
    (he : 0<(S.filter (Exceptional N x)).card) :
    (S.filter (Good N x)).card≤6 := by
  obtain ⟨hy,hz,hN⟩ := exceptional_anchors S N x hS he
  have hz' : x+2*N∈(neighbors N x S).erase (x+N) :=
    Finset.mem_erase.mpr ⟨by omega,hz⟩
  have hsize : (interiorNeighbors N x S).card≤9 := by
    unfold interiorNeighbors
    rw [Finset.card_erase_of_mem hz',Finset.card_erase_of_mem hy]
    omega
  obtain ⟨L,M,R,P,hs,hcard,hsub,hAP,hgap⟩ := good_model S N x hS
  rw [← hcard]
  exact Erdos650.distinct_gap_nine_points L M R (by omega) P hsub hAP hgap

/-- Necessary pair demands of an actual twelve-label Hall obstruction.
No additional hypothesis on the size of N or the location of x. -/
theorem actual_twelve_pair_wall (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hs : S.card=12)
    (hg : (neighbors N x S).card≤11) :
    ((S.filter (Exceptional N x)).card=0 →
        41≤∑ a∈S,(slots N x a).card) ∧
    (0<(S.filter (Exceptional N x)).card →
        43≤∑ a∈S,(slots N x a).card) := by
  have hsum := sum_cost S N x hS
  have hr : (S.filter (Exceptional N x)).card≤1 := Finset.card_le_one.mpr (by
    intro b hb c hc
    have h1 := (Finset.mem_filter.mp hb).2.1
    have h2 := (Finset.mem_filter.mp hc).2.1
    omega)
  have hh : (S.filter (fun b=>2*b=N)).card≤1 := Finset.card_le_one.mpr (by
    intro b hb c hc
    have h1 := (Finset.mem_filter.mp hb).2
    have h2 := (Finset.mem_filter.mp hc).2
    omega)
  constructor
  · intro he
    have ht := actual_good_le_nine S N x hS hg
    omega
  · intro he
    have ht := actual_aligned_good_le_six S N x hS hg he
    omega

#print axioms actual_good_le_nine
#print axioms actual_aligned_good_le_six
#print axioms actual_twelve_pair_wall
end Erdos650CrossedRow

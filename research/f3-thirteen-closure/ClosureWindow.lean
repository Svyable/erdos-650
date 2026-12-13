import SearchDecision
import CertDispatch
import UnbalancedRankModel
import Dominance
import DeficitReflection
import BalancedWindow
import F3Thirteen

/-! Composition: the four regular thirteen-label profiles are excluded,
discharging `RegularResidual` and proving `f₃(13) = 13` for the open-3N
variant.  This is not the original open-2N Erdős 650 problem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650ThirteenClosure

open Erdos650Twelve

theorem genRow354_eq (t : Nat) (L : List Nat) (cap : Nat) :
    Erdos650Twelve.UnbalancedRank.genRow t L cap = genRow 3 8 t L cap := by
  induction L generalizing cap with
  | nil => rfl
  | cons i L ih =>
    simp only [Erdos650Twelve.UnbalancedRank.genRow, genRow, ih]

/-- No genuine regular thirteen-label geometry has strip sizes `(3,5,4)`. -/
theorem excl354 {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card = 3) (hM : M.card = 5)
    (hR : R.card = 4) (hE : E.card = 13) (hF : F.card = 13) : False := by
  obtain ⟨x, rows, hstrict, hgen, hcenter, hleft, hright, hreal, hcompat⟩ :=
    Erdos650Twelve.UnbalancedRank.actual_unbalanced_packet h hL hM hR hE hF
  apply false_of_checkSteps cfg354 rows [3, 4, 5, 6, 7] steps354 layer354_0 []
    checkSteps354
  · refine ⟨(0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0, 5445847423328601499764522166702896582657),
      ?_, rfl, rfl, ?_, rfl, by decide⟩
    · show (0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0, 5445847423328601499764522166702896582657) ∈
        layer354_0
      unfold layer354_0
      simp
    · intro i hi
      have h0 : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0 = 0 := by
        interval_cases i <;> rfl
      simp [frontOf, h0]
  · decide
  · intro p hp
    cases hp
  · decide
  · show StepsFor cfg354 [3, 4, 5, 6, 7]
      [(4, rowsD354_3, layer354_1, layerGroups354_1),
       (3, rowsD354_4, layer354_2, layerGroups354_2),
       (2, rowsD354_5, layer354_3, layerGroups354_3),
       (1, rowsD354_6, layer354_4, layerGroups354_4),
       (0, rowsD354_7, layer354_5, layerGroups354_5)]
    refine ⟨rfl, fun Q hQ => ?_,
      fun g hg u hu => List.mem_flatMap.mpr ⟨g, hg, hu⟩, layer354_1_bad,
      rfl, fun Q hQ => ?_,
      fun g hg u hu => List.mem_flatMap.mpr ⟨g, hg, hu⟩, layer354_2_bad,
      rfl, fun Q hQ => ?_,
      fun g hg u hu => List.mem_flatMap.mpr ⟨g, hg, hu⟩, layer354_3_bad,
      rfl, fun Q hQ => ?_,
      fun g hg u hu => List.mem_flatMap.mpr ⟨g, hg, hu⟩, layer354_4_bad,
      rfl, fun Q hQ => ?_,
      fun g hg u hu => List.mem_flatMap.mpr ⟨g, hg, hu⟩, layer354_5_bad,
      trivial⟩
    · rw [rowsD354_3_eq]; exact List.mem_map.mpr ⟨Q, hQ, rfl⟩
    · rw [rowsD354_4_eq]; exact List.mem_map.mpr ⟨Q, hQ, rfl⟩
    · rw [rowsD354_5_eq]; exact List.mem_map.mpr ⟨Q, hQ, rfl⟩
    · rw [rowsD354_6_eq]; exact List.mem_map.mpr ⟨Q, hQ, rfl⟩
    · rw [rowsD354_7_eq]; exact List.mem_map.mpr ⟨Q, hQ, rfl⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      show rows _ ∈ genRow 3 8 _ (List.range _) 12 <;>
      rw [← genRow354_eq] <;> exact hgen _
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact hcenter _
  · intro p hp
    obtain ⟨t, ht, hpt⟩ := List.mem_flatMap.mp hp
    have hgen_t : rows t ∈ genRow 3 8 t (List.range t) 12 := by
      rw [← genRow354_eq]; exact hgen t
    exact (genRow_bounds hgen_t p hpt).2.2.2.1
  · show leftCount 3 [] + leftCount 3 ([3, 4, 5, 6, 7].flatMap rows) = 13
    simp only [leftCount, List.filter_nil, List.length_nil, Nat.zero_add]
    simp only [Erdos650Twelve.UnbalancedRank.leftCount] at hleft
    exact hleft
  · show rightCount 8 [] + rightCount 8 ([3, 4, 5, 6, 7].flatMap rows) = 13
    simp only [rightCount, List.filter_nil, List.length_nil, Nat.zero_add]
    simp only [Erdos650Twelve.UnbalancedRank.rightCount] at hright
    exact hright
  · intro p hp q hq hpq
    exact hcompat p hp q hq hpq
  · intro P hP
    apply certHit354_impossible hstrict
    · exact realizes_subset hreal (fun a ha => hP a ha)
    · intro p hp
      obtain ⟨t, ht, hpt⟩ := List.mem_flatMap.mp (hP p hp)
      have hgen_t : rows t ∈ genRow 3 8 t (List.range t) 12 := by
        rw [← genRow354_eq]; exact hgen t
      obtain ⟨h1, h2, h3, h4, h5⟩ := genRow_bounds hgen_t p hpt
      have h2' := List.mem_range.mp h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega

/-- No genuine regular thirteen-label geometry has strip sizes `(3,6,3)`.
This is #36's dominated-frontier certificate. -/
theorem excl363 {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card = 3) (hM : M.card = 6)
    (hR : R.card = 3) (hE : E.card = 13) (hF : F.card = 13) : False :=
  Erdos650Twelve.MiddleSixRank.middle_six_geometry_impossible h hL hM hR hE hF

/-- The `(4,5,3)` profile is the reversal of `(3,5,4)`. -/
theorem excl453 {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card = 4) (hM : M.card = 5)
    (hR : R.card = 3) (hE : E.card = 13) (hF : F.card = 13) : False := by
  apply excl354 (Erdos650Twelve.Thirteen.reverse_geometry h)
  · rw [Erdos650Twelve.Thirteen.negCoords_card]; exact hR
  · rw [Erdos650Twelve.Thirteen.negCoords_card]; exact hM
  · rw [Erdos650Twelve.Thirteen.negCoords_card]; exact hL
  · rw [Erdos650Twelve.Thirteen.revEdges_card]; exact hF
  · rw [Erdos650Twelve.Thirteen.revEdges_card]; exact hE

/-- All four regular profiles are impossible on actual windows. -/
theorem regularResidual_proved : Erdos650Twelve.Thirteen.RegularResidual := by
  intro S G k N h hN hS hreg hG hprof
  have hgeom := actual_geometry h hN hreg
  have hE : (cutEdges S G (k + N)).card = 13 :=
    (cut_card h hN hreg _ (Or.inl rfl)).trans hS
  have hF : (cutEdges S G (k + 2 * N)).card = 13 :=
    (cut_card h hN hreg _ (Or.inr rfl)).trans hS
  rcases hprof with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact excl354 hgeom h1 h2 h3 hE hF
  · exact excl363 hgeom h1 h2 h3 hE hF
  · exact Erdos650Twelve.BalancedRank.balanced_thirteen_window
      h hN hS hreg h1 h2 h3
  · exact excl453 hgeom h1 h2 h3 hE hF

theorem f3_thirteen : Erdos650Three.f3 13 = 13 :=
  Erdos650Three.f3_thirteen_of_residual regularResidual_proved

theorem f3_eq_of_le_thirteen (m : Nat) (hm : m ≤ 13) :
    Erdos650Three.f3 m = m :=
  Erdos650Three.f3_eq_of_le_thirteen_of_residual regularResidual_proved m hm

#print axioms excl354
#print axioms excl363
#print axioms excl453
#print axioms regularResidual_proved
#print axioms f3_thirteen
#print axioms f3_eq_of_le_thirteen

end Erdos650ThirteenClosure

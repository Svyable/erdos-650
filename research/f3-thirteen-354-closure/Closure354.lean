import Core354
import Check354Part0
import Check354Part1
import Check354Part2
import Check354Part3
import Check354Part4
import Check354Part5
import Check354Part6
import Check354Part7
import Check354Part8
import Check354Part9
import Check354Part10
import Check354Part11
import Check354Part12
import Check354Part13
import Check354Part14
import Check354Part15
import Check354Part16
import Check354Part17
import Check354Part18
import Check354Part19
import Check354Part20
import Check354Part21
import Check354Part22
import Check354Part23
import Check354Part24
import Check354Part25
import Check354Part26
import Check354Part27
import Check354Part28
import Check354Part29
import Check354Part30
import Check354Part31
import Check354Part32
import Check354Part33
import Check354Part34
import Check354Part35
import Check354Part36
import Check354Part37
import Check354Part38
import Check354Part39
import Check354Part40
import Check354Part41
import Check354Part42
import Check354Part43
import Check354Part44
import Check354Part45
import Check354Part46
import Check354Part47
import Check354Part48
import Check354Part49
import Check354Part50
import Check354Part51
import Check354Part52
import Check354Part53
import Check354Part54
import Check354Part55
import Check354Part56
import Check354Part57
import Check354Part58
import Check354Part59
import Check354Part60
import Check354Part61
import Check354Part62
import Check354Part63
import Check354Part64
import Check354Part65
import Check354Part66
import Check354Part67
import Check354Part68
import Check354Part69
import Check354Part70
import Check354Part71
import Check354Part72
import Check354Part73
import Check354Part74
import Check354Part75
import Check354Part76
import Check354Part77
import Check354Part78
import Check354Part79
import Check354Part80
import Check354Part81
import Check354Part82
import Check354Part83
import Check354Part84

/-! Assembly of the (3,5,4) closure from the kernel layer checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Twelve.Unbalanced354

open Erdos650Twelve.UnbalancedRank

/-! ## Kernel layer checks (chunked, see Check354Chunk*.lean) -/

theorem check_layer0 : checkLayer 3 layer0 layer1 = true :=
  check_layer0_chunk0
theorem check_layer1 : checkLayer 4 layer1 layer2 = true :=
  check_layer1_chunk0
theorem check_layer2 : checkLayer 5 layer2 layer3 = true := by
  simp [layer2, checkLayer_append, check_layer2_chunk0, check_layer2_chunk1, check_layer2_chunk2, check_layer2_chunk3, check_layer2_chunk4, check_layer2_chunk5, check_layer2_chunk6, check_layer2_chunk7, check_layer2_chunk8, check_layer2_chunk9, check_layer2_chunk10, check_layer2_chunk11, check_layer2_chunk12, check_layer2_chunk13, check_layer2_chunk14, check_layer2_chunk15, check_layer2_chunk16, check_layer2_chunk17]
theorem check_layer3 : checkLayer 6 layer3 layer4 = true := by
  simp [layer3, checkLayer_append, check_layer3_chunk0, check_layer3_chunk1, check_layer3_chunk2, check_layer3_chunk3, check_layer3_chunk4, check_layer3_chunk5, check_layer3_chunk6, check_layer3_chunk7, check_layer3_chunk8, check_layer3_chunk9, check_layer3_chunk10, check_layer3_chunk11, check_layer3_chunk12, check_layer3_chunk13, check_layer3_chunk14, check_layer3_chunk15, check_layer3_chunk16, check_layer3_chunk17, check_layer3_chunk18, check_layer3_chunk19, check_layer3_chunk20, check_layer3_chunk21, check_layer3_chunk22, check_layer3_chunk23, check_layer3_chunk24, check_layer3_chunk25, check_layer3_chunk26, check_layer3_chunk27, check_layer3_chunk28, check_layer3_chunk29, check_layer3_chunk30, check_layer3_chunk31, check_layer3_chunk32, check_layer3_chunk33, check_layer3_chunk34, check_layer3_chunk35]
theorem check_layer4 : checkLayer 7 layer4 layer5 = true := by
  simp [layer4, checkLayer_append, check_layer4_chunk0, check_layer4_chunk1, check_layer4_chunk2, check_layer4_chunk3, check_layer4_chunk4, check_layer4_chunk5, check_layer4_chunk6, check_layer4_chunk7, check_layer4_chunk8, check_layer4_chunk9, check_layer4_chunk10, check_layer4_chunk11, check_layer4_chunk12, check_layer4_chunk13, check_layer4_chunk14, check_layer4_chunk15, check_layer4_chunk16, check_layer4_chunk17, check_layer4_chunk18, check_layer4_chunk19, check_layer4_chunk20, check_layer4_chunk21, check_layer4_chunk22, check_layer4_chunk23, check_layer4_chunk24, check_layer4_chunk25, check_layer4_chunk26, check_layer4_chunk27, check_layer4_chunk28]

/-! ## Assembly: no (3,5,4) packet -/

theorem no_packet {x : Nat → ℤ} {rows : Nat → List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j)
    (hgen : ∀ t, rows t ∈ genRow t (List.range t) 12)
    (hcenter : ∀ t p, p ∈ rows t → p.2.1 = t)
    (hl13 : leftCount ([3,4,5,6,7].flatMap rows) = 13)
    (hr13 : rightCount ([3,4,5,6,7].flatMap rows) = 13)
    (hreal : Realizes x ([3,4,5,6,7].flatMap rows))
    (hcompat : ∀ p ∈ [3,4,5,6,7].flatMap rows,
      ∀ q ∈ [3,4,5,6,7].flatMap rows,
      p.2.1 < q.2.1 → p.1 < q.1 ∨ p.2.2 < q.2.2) : False := by
  have htotal : [3,4,5,6,7].flatMap rows =
      rows 3 ++ rows 4 ++ rows 5 ++ rows 6 ++ rows 7 := by simp
  rw [htotal] at hl13 hr13 hreal hcompat
  have hb3 := row_bounds (t := 3) (by decide) (rows 3) (hgen 3)
  have hb4 := row_bounds (t := 4) (by decide) (rows 4) (hgen 4)
  have hb5 := row_bounds (t := 5) (by decide) (rows 5) (hgen 5)
  have hb6 := row_bounds (t := 6) (by decide) (rows 6) (hgen 6)
  have hb7 := row_bounds (t := 7) (by decide) (rows 7) (hgen 7)
  have hlc : leftCount (rows 3) + leftCount (rows 4) + leftCount (rows 5) +
      leftCount (rows 6) + leftCount (rows 7) = 13 := by
    simpa [leftCount_append] using hl13
  have hrc : rightCount (rows 3) + rightCount (rows 4) + rightCount (rows 5) +
      rightCount (rows 6) + rightCount (rows 7) = 13 := by
    simpa [rightCount_append] using hr13
  -- generic step data: cross compatibility, prefix bounds, cert freedom
  have step : ∀ (t : Nat), t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 →
      ∀ (P : List Triple),
      (∀ p ∈ P, p ∈ rows 3 ++ rows 4 ++ rows 5 ++ rows 6 ++ rows 7) →
      (∀ p ∈ P, p.2.1 < t) →
      (∀ q ∈ rows t, ∀ p ∈ P, p.1 < q.1 ∨ p.2.2 < q.2.2) ∧
      (∀ p ∈ P, p.2.2 ≤ 11) ∧ CertFreePattern (P ++ rows t) := by
    intro t ht P hPmem hPcenter
    refine ⟨?_, ?_, ?_⟩
    · intro q hq p hp
      apply hcompat p (hPmem p hp) q _ _
      · simp only [List.mem_append]
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [hq]
      · rw [hcenter t q hq]
        exact hPcenter p hp
    · intro p hp
      have hmem := hPmem p hp
      simp only [List.mem_append] at hmem
      rcases hmem with h | h | h | h | h
      · exact le_of_lt (hb3.2.2 p h).2.2
      · exact le_of_lt (hb4.2.2 p h).2.2
      · exact le_of_lt (hb5.2.2 p h).2.2
      · exact le_of_lt (hb6.2.2 p h).2.2
      · exact le_of_lt (hb7.2.2 p h).2.2
    · apply certFreePattern_of_realizes hs hreal
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hPmem p hp
      · simp only [List.mem_append]
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [hp]
  -- initial state
  have hmem0 : memLayer 0 layer0 := by decide
  have hcov0 : Covers 0 [] := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [front, Sub, certMaskOf, edgeMaskOf]
  -- five advances
  obtain ⟨s1, hmem1, hcov1⟩ := advance_sound check_layer0 hmem0 (by decide) (hgen 3)
    hcov0 (by simp only [leftCount, rightCount, List.filter_nil, List.length_nil]; omega)
    (by simp)
    (step 3 (by decide) [] (by simp) (by simp)).1
    (by simpa using (step 3 (by decide) [] (by simp) (by simp)).2.2)
  obtain ⟨s2, hmem2, hcov2⟩ := advance_sound check_layer1 hmem1 (by decide) (hgen 4)
    hcov1 (by simp [leftCount_append]; omega)
    (step 4 (by decide) (rows 3) (by intro p hp; simp [hp]) (by
      intro p hp; rw [hcenter 3 p hp]; decide)).2.1
    (step 4 (by decide) (rows 3) (by intro p hp; simp [hp]) (by
      intro p hp; rw [hcenter 3 p hp]; decide)).1
    (step 4 (by decide) (rows 3) (by intro p hp; simp [hp]) (by
      intro p hp; rw [hcenter 3 p hp]; decide)).2.2
  obtain ⟨s3, hmem3, hcov3⟩ := advance_sound check_layer2 hmem2 (by decide) (hgen 5)
    hcov2 (by simp [leftCount_append, rightCount_append]; omega)
    (step 5 (by decide) (rows 3 ++ rows 4) (by
      intro p hp; rcases List.mem_append.mp hp with h | h <;> simp [h]) (by
      intro p hp; rcases List.mem_append.mp hp with h | h <;>
        rw [hcenter _ p h] <;> decide)).2.1
    (step 5 (by decide) (rows 3 ++ rows 4) (by
      intro p hp; rcases List.mem_append.mp hp with h | h <;> simp [h]) (by
      intro p hp; rcases List.mem_append.mp hp with h | h <;>
        rw [hcenter _ p h] <;> decide)).1
    (step 5 (by decide) (rows 3 ++ rows 4) (by
      intro p hp; rcases List.mem_append.mp hp with h | h <;> simp [h]) (by
      intro p hp; rcases List.mem_append.mp hp with h | h <;>
        rw [hcenter _ p h] <;> decide)).2.2
  obtain ⟨s4, hmem4, hcov4⟩ := advance_sound check_layer3 hmem3 (by decide) (hgen 6)
    hcov3 (by simp [leftCount_append, rightCount_append]; omega)
    (step 6 (by decide) ((rows 3 ++ rows 4) ++ rows 5) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      tauto) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with h | h | h <;> rw [hcenter _ p h] <;> decide)).2.1
    (step 6 (by decide) ((rows 3 ++ rows 4) ++ rows 5) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      tauto) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with h | h | h <;> rw [hcenter _ p h] <;> decide)).1
    (step 6 (by decide) ((rows 3 ++ rows 4) ++ rows 5) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      tauto) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with h | h | h <;> rw [hcenter _ p h] <;> decide)).2.2
  obtain ⟨s5, hmem5, -⟩ := advance_sound check_layer4 hmem4 (by decide) (hgen 7)
    hcov4 (by simp [leftCount_append, rightCount_append]; omega)
    (step 7 (by decide) (((rows 3 ++ rows 4) ++ rows 5) ++ rows 6) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      tauto) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with h | h | h | h <;> rw [hcenter _ p h] <;> decide)).2.1
    (step 7 (by decide) (((rows 3 ++ rows 4) ++ rows 5) ++ rows 6) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      tauto) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with h | h | h | h <;> rw [hcenter _ p h] <;> decide)).1
    (step 7 (by decide) (((rows 3 ++ rows 4) ++ rows 5) ++ rows 6) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      tauto) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with h | h | h | h <;> rw [hcenter _ p h] <;> decide)).2.2
  obtain ⟨g, hg, -⟩ := hmem5
  simp [layer5] at hg

/-- **(3,5,4) profile excluded.**  No genuine geometry with strip sizes
(3,5,4) and both cut counts 13 exists.  Unconditional given the stacked
packet adapter and the 116 local obstruction theorems; f3(13) itself
and the other residual profiles are not claimed. -/
theorem geometry_354_impossible {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card = 3) (hM : M.card = 5)
    (hR : R.card = 4) (hE : E.card = 13) (hF : F.card = 13) : False := by
  obtain ⟨x, rows, hs, hgen, hcenter, hl, hr, hreal, hcompat⟩ :=
    actual_unbalanced_packet h hL hM hR hE hF
  exact no_packet hs hgen hcenter hl hr hreal hcompat

end Erdos650Twelve.Unbalanced354

#print axioms Erdos650Twelve.Unbalanced354.geometry_354_impossible
#print axioms Erdos650Twelve.Unbalanced354.no_packet
#print axioms Erdos650Twelve.Unbalanced354.advance_sound

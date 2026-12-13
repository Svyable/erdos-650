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
import Check354Part85
import Check354Part86
import Check354Part87
import Check354Part88
import Check354Part89
import Check354Part90
import Check354Part91
import Check354Part92
import Check354Part93
import Check354Part94
import Check354Part95
import Check354Part96
import Check354Part97
import Check354Part98
import Check354Part99
import Check354Part100
import Check354Part101
import Check354Part102
import Check354Part103
import Check354Part104
import Check354Part105
import Check354Part106
import Check354Part107
import Check354Part108
import Check354Part109
import Check354Part110
import Check354Part111
import Check354Part112
import Check354Part113
import Check354Part114
import Check354Part115
import Check354Part116
import Check354Part117
import Check354Part118
import Check354Part119
import Check354Part120
import Check354Part121
import Check354Part122
import Check354Part123
import Check354Part124
import Check354Part125
import Check354Part126
import Check354Part127
import Check354Part128
import Check354Part129
import Check354Part130
import Check354Part131
import Check354Part132
import Check354Part133
import Check354Part134
import Check354Part135
import Check354Part136
import Check354Part137
import Check354Part138
import Check354Part139
import Check354Part140
import Check354Part141
import Check354Part142
import Check354Part143
import Check354Part144
import Check354Part145
import Check354Part146
import Check354Part147
import Check354Part148
import Check354Part149
import Check354Part150
import Check354Part151
import Check354Part152
import Check354Part153
import Check354Part154
import Check354Part155
import Check354Part156
import Check354Part157
import Check354Part158
import Check354Part159
import Check354Part160
import Check354Part161
import Check354Part162
import Check354Part163
import Check354Part164
import Check354Part165
import Check354Part166
import Check354Part167
import Check354Part168
import Check354Part169
import Check354Part170
import Check354Part171
import Check354Part172
import Check354Part173
import Check354Part174
import Check354Part175
import Check354Part176
import Check354Part177
import Check354Part178
import Check354Part179
import Check354Part180
import Check354Part181
import Check354Part182
import Check354Part183
import Check354Part184
import Check354Part185
import Check354Part186
import Check354Part187
import Check354Part188
import Check354Part189
import Check354Part190
import Check354Part191
import Check354Part192
import Check354Part193
import Check354Part194
import Check354Part195
import Check354Part196
import Check354Part197
import Check354Part198
import Check354Part199
import Check354Part200
import Check354Part201
import Check354Part202
import Check354Part203
import Check354Part204
import Check354Part205
import Check354Part206
import Check354Part207
import Check354Part208
import Check354Part209
import Check354Part210
import Check354Part211
import Check354Part212
import Check354Part213
import Check354Part214
import Check354Part215
import Check354Part216
import Check354Part217
import Check354Part218
import Check354Part219
import Check354Part220
import Check354Part221
import Check354Part222
import Check354Part223
import Check354Part224
import Check354Part225
import Check354Part226
import Check354Part227
import Check354Part228
import Check354Part229
import Check354Part230
import Check354Part231
import Check354Part232
import Check354Part233
import Check354Part234
import Check354Part235
import Check354Part236
import Check354Part237
import Check354Part238
import Check354Part239
import Check354Part240
import Check354Part241
import Check354Part242
import Check354Part243
import Check354Part244
import Check354Part245
import Check354Part246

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
theorem check_layer1 : checkLayer 4 layer1 layer2 = true := by
  show checkLayer 4 (layer1_0 ++ layer1_1 ++ layer1_2 ++ layer1_3) layer2 = true
  simp only [checkLayer_append, check_layer1_chunk0, check_layer1_chunk1, check_layer1_chunk2, check_layer1_chunk3, Bool.and_true]
theorem check_layer2 : checkLayer 5 layer2 layer3 = true := by
  show checkLayer 5 (layer2_0 ++ layer2_1 ++ layer2_2 ++ layer2_3 ++ layer2_4 ++ layer2_5 ++ layer2_6 ++ layer2_7 ++ layer2_8 ++ layer2_9 ++ layer2_10 ++ layer2_11 ++ layer2_12 ++ layer2_13 ++ layer2_14 ++ layer2_15 ++ layer2_16 ++ layer2_17 ++ layer2_18 ++ layer2_19 ++ layer2_20 ++ layer2_21 ++ layer2_22 ++ layer2_23 ++ layer2_24 ++ layer2_25 ++ layer2_26 ++ layer2_27 ++ layer2_28 ++ layer2_29 ++ layer2_30 ++ layer2_31 ++ layer2_32 ++ layer2_33 ++ layer2_34 ++ layer2_35 ++ layer2_36 ++ layer2_37 ++ layer2_38 ++ layer2_39 ++ layer2_40 ++ layer2_41 ++ layer2_42 ++ layer2_43 ++ layer2_44 ++ layer2_45 ++ layer2_46 ++ layer2_47 ++ layer2_48 ++ layer2_49 ++ layer2_50 ++ layer2_51 ++ layer2_52 ++ layer2_53 ++ layer2_54 ++ layer2_55 ++ layer2_56 ++ layer2_57 ++ layer2_58 ++ layer2_59 ++ layer2_60 ++ layer2_61 ++ layer2_62 ++ layer2_63 ++ layer2_64 ++ layer2_65 ++ layer2_66 ++ layer2_67 ++ layer2_68 ++ layer2_69) layer3 = true
  simp only [checkLayer_append, check_layer2_chunk0, check_layer2_chunk1, check_layer2_chunk2, check_layer2_chunk3, check_layer2_chunk4, check_layer2_chunk5, check_layer2_chunk6, check_layer2_chunk7, check_layer2_chunk8, check_layer2_chunk9, check_layer2_chunk10, check_layer2_chunk11, check_layer2_chunk12, check_layer2_chunk13, check_layer2_chunk14, check_layer2_chunk15, check_layer2_chunk16, check_layer2_chunk17, check_layer2_chunk18, check_layer2_chunk19, check_layer2_chunk20, check_layer2_chunk21, check_layer2_chunk22, check_layer2_chunk23, check_layer2_chunk24, check_layer2_chunk25, check_layer2_chunk26, check_layer2_chunk27, check_layer2_chunk28, check_layer2_chunk29, check_layer2_chunk30, check_layer2_chunk31, check_layer2_chunk32, check_layer2_chunk33, check_layer2_chunk34, check_layer2_chunk35, check_layer2_chunk36, check_layer2_chunk37, check_layer2_chunk38, check_layer2_chunk39, check_layer2_chunk40, check_layer2_chunk41, check_layer2_chunk42, check_layer2_chunk43, check_layer2_chunk44, check_layer2_chunk45, check_layer2_chunk46, check_layer2_chunk47, check_layer2_chunk48, check_layer2_chunk49, check_layer2_chunk50, check_layer2_chunk51, check_layer2_chunk52, check_layer2_chunk53, check_layer2_chunk54, check_layer2_chunk55, check_layer2_chunk56, check_layer2_chunk57, check_layer2_chunk58, check_layer2_chunk59, check_layer2_chunk60, check_layer2_chunk61, check_layer2_chunk62, check_layer2_chunk63, check_layer2_chunk64, check_layer2_chunk65, check_layer2_chunk66, check_layer2_chunk67, check_layer2_chunk68, check_layer2_chunk69, Bool.and_true]
theorem check_layer3 : checkLayer 6 layer3 layer4 = true := by
  show checkLayer 6 (layer3_0 ++ layer3_1 ++ layer3_2 ++ layer3_3 ++ layer3_4 ++ layer3_5 ++ layer3_6 ++ layer3_7 ++ layer3_8 ++ layer3_9 ++ layer3_10 ++ layer3_11 ++ layer3_12 ++ layer3_13 ++ layer3_14 ++ layer3_15 ++ layer3_16 ++ layer3_17 ++ layer3_18 ++ layer3_19 ++ layer3_20 ++ layer3_21 ++ layer3_22 ++ layer3_23 ++ layer3_24 ++ layer3_25 ++ layer3_26 ++ layer3_27 ++ layer3_28 ++ layer3_29 ++ layer3_30 ++ layer3_31 ++ layer3_32 ++ layer3_33 ++ layer3_34 ++ layer3_35 ++ layer3_36 ++ layer3_37 ++ layer3_38 ++ layer3_39 ++ layer3_40 ++ layer3_41 ++ layer3_42 ++ layer3_43 ++ layer3_44 ++ layer3_45 ++ layer3_46 ++ layer3_47 ++ layer3_48 ++ layer3_49 ++ layer3_50 ++ layer3_51 ++ layer3_52 ++ layer3_53 ++ layer3_54 ++ layer3_55 ++ layer3_56 ++ layer3_57 ++ layer3_58 ++ layer3_59 ++ layer3_60 ++ layer3_61 ++ layer3_62 ++ layer3_63 ++ layer3_64 ++ layer3_65 ++ layer3_66 ++ layer3_67 ++ layer3_68 ++ layer3_69 ++ layer3_70 ++ layer3_71 ++ layer3_72 ++ layer3_73 ++ layer3_74 ++ layer3_75 ++ layer3_76 ++ layer3_77 ++ layer3_78 ++ layer3_79 ++ layer3_80 ++ layer3_81 ++ layer3_82 ++ layer3_83 ++ layer3_84 ++ layer3_85 ++ layer3_86 ++ layer3_87 ++ layer3_88 ++ layer3_89 ++ layer3_90 ++ layer3_91 ++ layer3_92 ++ layer3_93 ++ layer3_94 ++ layer3_95 ++ layer3_96 ++ layer3_97 ++ layer3_98 ++ layer3_99 ++ layer3_100 ++ layer3_101 ++ layer3_102 ++ layer3_103 ++ layer3_104 ++ layer3_105 ++ layer3_106 ++ layer3_107 ++ layer3_108 ++ layer3_109 ++ layer3_110 ++ layer3_111 ++ layer3_112 ++ layer3_113 ++ layer3_114 ++ layer3_115 ++ layer3_116 ++ layer3_117 ++ layer3_118 ++ layer3_119 ++ layer3_120 ++ layer3_121 ++ layer3_122 ++ layer3_123 ++ layer3_124 ++ layer3_125 ++ layer3_126 ++ layer3_127 ++ layer3_128 ++ layer3_129 ++ layer3_130 ++ layer3_131 ++ layer3_132 ++ layer3_133 ++ layer3_134 ++ layer3_135 ++ layer3_136 ++ layer3_137 ++ layer3_138 ++ layer3_139 ++ layer3_140 ++ layer3_141 ++ layer3_142) layer4 = true
  simp only [checkLayer_append, check_layer3_chunk0, check_layer3_chunk1, check_layer3_chunk2, check_layer3_chunk3, check_layer3_chunk4, check_layer3_chunk5, check_layer3_chunk6, check_layer3_chunk7, check_layer3_chunk8, check_layer3_chunk9, check_layer3_chunk10, check_layer3_chunk11, check_layer3_chunk12, check_layer3_chunk13, check_layer3_chunk14, check_layer3_chunk15, check_layer3_chunk16, check_layer3_chunk17, check_layer3_chunk18, check_layer3_chunk19, check_layer3_chunk20, check_layer3_chunk21, check_layer3_chunk22, check_layer3_chunk23, check_layer3_chunk24, check_layer3_chunk25, check_layer3_chunk26, check_layer3_chunk27, check_layer3_chunk28, check_layer3_chunk29, check_layer3_chunk30, check_layer3_chunk31, check_layer3_chunk32, check_layer3_chunk33, check_layer3_chunk34, check_layer3_chunk35, check_layer3_chunk36, check_layer3_chunk37, check_layer3_chunk38, check_layer3_chunk39, check_layer3_chunk40, check_layer3_chunk41, check_layer3_chunk42, check_layer3_chunk43, check_layer3_chunk44, check_layer3_chunk45, check_layer3_chunk46, check_layer3_chunk47, check_layer3_chunk48, check_layer3_chunk49, check_layer3_chunk50, check_layer3_chunk51, check_layer3_chunk52, check_layer3_chunk53, check_layer3_chunk54, check_layer3_chunk55, check_layer3_chunk56, check_layer3_chunk57, check_layer3_chunk58, check_layer3_chunk59, check_layer3_chunk60, check_layer3_chunk61, check_layer3_chunk62, check_layer3_chunk63, check_layer3_chunk64, check_layer3_chunk65, check_layer3_chunk66, check_layer3_chunk67, check_layer3_chunk68, check_layer3_chunk69, check_layer3_chunk70, check_layer3_chunk71, check_layer3_chunk72, check_layer3_chunk73, check_layer3_chunk74, check_layer3_chunk75, check_layer3_chunk76, check_layer3_chunk77, check_layer3_chunk78, check_layer3_chunk79, check_layer3_chunk80, check_layer3_chunk81, check_layer3_chunk82, check_layer3_chunk83, check_layer3_chunk84, check_layer3_chunk85, check_layer3_chunk86, check_layer3_chunk87, check_layer3_chunk88, check_layer3_chunk89, check_layer3_chunk90, check_layer3_chunk91, check_layer3_chunk92, check_layer3_chunk93, check_layer3_chunk94, check_layer3_chunk95, check_layer3_chunk96, check_layer3_chunk97, check_layer3_chunk98, check_layer3_chunk99, check_layer3_chunk100, check_layer3_chunk101, check_layer3_chunk102, check_layer3_chunk103, check_layer3_chunk104, check_layer3_chunk105, check_layer3_chunk106, check_layer3_chunk107, check_layer3_chunk108, check_layer3_chunk109, check_layer3_chunk110, check_layer3_chunk111, check_layer3_chunk112, check_layer3_chunk113, check_layer3_chunk114, check_layer3_chunk115, check_layer3_chunk116, check_layer3_chunk117, check_layer3_chunk118, check_layer3_chunk119, check_layer3_chunk120, check_layer3_chunk121, check_layer3_chunk122, check_layer3_chunk123, check_layer3_chunk124, check_layer3_chunk125, check_layer3_chunk126, check_layer3_chunk127, check_layer3_chunk128, check_layer3_chunk129, check_layer3_chunk130, check_layer3_chunk131, check_layer3_chunk132, check_layer3_chunk133, check_layer3_chunk134, check_layer3_chunk135, check_layer3_chunk136, check_layer3_chunk137, check_layer3_chunk138, check_layer3_chunk139, check_layer3_chunk140, check_layer3_chunk141, check_layer3_chunk142, Bool.and_true]
theorem check_layer4 : checkLayer 7 layer4 layer5 = true := by
  show checkLayer 7 (layer4_0 ++ layer4_1 ++ layer4_2 ++ layer4_3 ++ layer4_4 ++ layer4_5 ++ layer4_6 ++ layer4_7 ++ layer4_8 ++ layer4_9 ++ layer4_10 ++ layer4_11 ++ layer4_12 ++ layer4_13 ++ layer4_14 ++ layer4_15 ++ layer4_16 ++ layer4_17 ++ layer4_18 ++ layer4_19 ++ layer4_20 ++ layer4_21 ++ layer4_22 ++ layer4_23 ++ layer4_24 ++ layer4_25 ++ layer4_26 ++ layer4_27 ++ layer4_28) layer5 = true
  simp only [checkLayer_append, check_layer4_chunk0, check_layer4_chunk1, check_layer4_chunk2, check_layer4_chunk3, check_layer4_chunk4, check_layer4_chunk5, check_layer4_chunk6, check_layer4_chunk7, check_layer4_chunk8, check_layer4_chunk9, check_layer4_chunk10, check_layer4_chunk11, check_layer4_chunk12, check_layer4_chunk13, check_layer4_chunk14, check_layer4_chunk15, check_layer4_chunk16, check_layer4_chunk17, check_layer4_chunk18, check_layer4_chunk19, check_layer4_chunk20, check_layer4_chunk21, check_layer4_chunk22, check_layer4_chunk23, check_layer4_chunk24, check_layer4_chunk25, check_layer4_chunk26, check_layer4_chunk27, check_layer4_chunk28, Bool.and_true]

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
    simp only [leftCount_append] at hl13; omega
  have hrc : rightCount (rows 3) + rightCount (rows 4) + rightCount (rows 5) +
      rightCount (rows 6) + rightCount (rows 7) = 13 := by
    simp only [rightCount_append] at hr13; omega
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
      refine hcompat p (hPmem p hp) q ?_ ?_
      · simp only [List.mem_append]
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl hq)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
        · exact Or.inl (Or.inl (Or.inr hq))
        · exact Or.inl (Or.inr hq)
        · exact Or.inr hq
      · rw [hcenter t q hq]
        exact hPcenter p hp
    · intro p hp
      have hmem := hPmem p hp
      simp only [List.mem_append] at hmem
      rcases hmem with (((h | h) | h) | h) | h
      · have hz := (hb3.2.2 p h).2.2; omega
      · have hz := (hb4.2.2 p h).2.2; omega
      · have hz := (hb5.2.2 p h).2.2; omega
      · have hz := (hb6.2.2 p h).2.2; omega
      · have hz := (hb7.2.2 p h).2.2; omega
    · apply certFreePattern_of_realizes hs hreal
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hPmem p hp
      · simp only [List.mem_append]
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hp)))
        · exact Or.inl (Or.inl (Or.inr hp))
        · exact Or.inl (Or.inr hp)
        · exact Or.inr hp
  -- initial state
  have hmem0 : memLayer 0 layer0 := ⟨((0, 0), [0]), by decide, by decide⟩
  have hcov0 : Covers 0 [] := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [front, Sub, certMaskOf, edgeMaskOf]
  -- five advances
  obtain ⟨s1, hmem1, hcov1⟩ := advance_sound check_layer0 hmem0 (by decide) (hgen 3)
    hcov0 (by
      have h1 : leftCount ([] : List Triple) = 0 := rfl
      have h2 : rightCount ([] : List Triple) = 0 := rfl
      omega)
    (by simp)
    (step 3 (by decide) [] (by simp) (by simp)).1
    (by simpa using (step 3 (by decide) [] (by simp) (by simp)).2.2)
  obtain ⟨s2, hmem2, hcov2⟩ := advance_sound check_layer1 hmem1 (by decide) (hgen 4)
    hcov1 (by simp only [List.nil_append]; omega)
    (step 4 (by decide) (rows 3) (by intro p hp; simp [hp]) (by
      intro p hp; rw [hcenter 3 p hp]; decide)).2.1
    (step 4 (by decide) (rows 3) (by intro p hp; simp [hp]) (by
      intro p hp; rw [hcenter 3 p hp]; decide)).1
    (step 4 (by decide) (rows 3) (by intro p hp; simp [hp]) (by
      intro p hp; rw [hcenter 3 p hp]; decide)).2.2
  obtain ⟨s3, hmem3, hcov3⟩ := advance_sound check_layer2 hmem2 (by decide) (hgen 5)
    hcov2 (by simp only [List.nil_append, leftCount_append, rightCount_append]; omega)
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
  have hcov3' : Covers s3 ((rows 3 ++ rows 4) ++ rows 5) := by
    simpa using hcov3
  obtain ⟨s4, hmem4, hcov4⟩ := advance_sound check_layer3 hmem3 (by decide) (hgen 6)
    hcov3' (by simp only [List.nil_append, leftCount_append, rightCount_append]; omega)
    (step 6 (by decide) ((rows 3 ++ rows 4) ++ rows 5) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      rcases hp with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h)))) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (h | h) | h <;> rw [hcenter _ p h] <;> decide)).2.1
    (step 6 (by decide) ((rows 3 ++ rows 4) ++ rows 5) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      rcases hp with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h)))) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (h | h) | h <;> rw [hcenter _ p h] <;> decide)).1
    (step 6 (by decide) ((rows 3 ++ rows 4) ++ rows 5) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      rcases hp with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h)))) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (h | h) | h <;> rw [hcenter _ p h] <;> decide)).2.2
  have hcov4' : Covers s4 (((rows 3 ++ rows 4) ++ rows 5) ++ rows 6) := by
    simpa using hcov4
  obtain ⟨s5, hmem5, -⟩ := advance_sound check_layer4 hmem4 (by decide) (hgen 7)
    hcov4' (by simp only [List.nil_append, leftCount_append, rightCount_append]; omega)
    (step 7 (by decide) (((rows 3 ++ rows 4) ++ rows 5) ++ rows 6) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      rcases hp with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)))) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with ((h | h) | h) | h <;> rw [hcenter _ p h] <;> decide)).2.1
    (step 7 (by decide) (((rows 3 ++ rows 4) ++ rows 5) ++ rows 6) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      rcases hp with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)))) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with ((h | h) | h) | h <;> rw [hcenter _ p h] <;> decide)).1
    (step 7 (by decide) (((rows 3 ++ rows 4) ++ rows 5) ++ rows 6) (by
      intro p hp
      simp only [List.mem_append] at hp ⊢
      rcases hp with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)))) (by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with ((h | h) | h) | h <;> rw [hcenter _ p h] <;> decide)).2.2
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

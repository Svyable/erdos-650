import PacketSplit
namespace PacketRanks
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem split_10_2_8_1 : SplitCertificate 10 10 ∅ (enum 10 2 8 true) := by
  refine SplitCertificate.split (b := ⟨1,6,8,1,6,8⟩) ?_ ?_
  · exact SplitCertificate.colorZip (C := 9) [0,0,0,0,0,0,1,0,1,1,1,2,0,2,2,3,0,3,4,0,0,0,0,0,0,0,1,0,1,1,1,2,0,2,2,3,0,3,4,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,5,6,6,6,6,6,6,6,6,6,7,5,7,7,7,7,7,8,5,8,8,5,0,1,2,3,4,5,1,2,3,4,6,2,3,4,7,3,4,8,4,5] (by decide) (by decide) (by decide)
  · exact SplitCertificate.colorZip (C := 5) [0,0,1,0,1,0,1,0,0,0,1,0,2,0,2,0,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4] (by decide) (by decide) (by decide)

#print axioms split_10_2_8_1
theorem split_10_3_7_0 : SplitCertificate 10 11 ∅ (enum 10 3 7 false) := by
  refine SplitCertificate.split (b := ⟨2,5,7,2,5,7⟩) ?_ ?_
  · exact SplitCertificate.colorZip (C := 10) [0,0,0,0,1,0,1,2,0,0,0,0,0,0,1,0,1,2,0,3,0,0,0,0,1,0,1,2,0,3,4,4,4,4,4,4,4,5,4,5,5,6,4,4,4,4,4,4,4,7,4,5,4,5,5,6,4,7,0,1,2,3,1,2,3,2,3,3,8,8,8,8,8,8,8,9,8,9,9,8,8,4,5,6,6,7,7,7,5,6,7,7,6,7,7,0,1,2,3,1,2,3,2,3,3] (by decide) (by decide) (by decide)
  · exact SplitCertificate.colorZip (C := 9) [0,0,1,0,0,0,1,0,2,2,0,0,1,0,2,3,4,4,4,4,5,4,4,4,4,6,4,5,5,4,7,6,0,3,1,3,2,3,8,8,8,8,8,6,6,6,6,6,6,3,3,3] (by decide) (by decide) (by decide)

#print axioms split_10_3_7_0
theorem split_10_3_8_1 : SplitCertificate 10 10 ∅ (enum 10 3 8 true) := by
  refine SplitCertificate.split (b := ⟨2,5,7,5,7,9⟩) ?_ ?_
  · refine SplitCertificate.split (b := ⟨2,4,7,4,7,9⟩) ?_ ?_
    · exact SplitCertificate.colorZip (C := 9) [0,0,0,0,0,1,0,1,1,2,0,2,3,0,0,0,0,0,0,1,0,1,1,2,0,2,3,0,4,4,4,4,4,4,4,4,4,4,4,5,4,5,5,5,5,5,6,4,6,6,7,4,0,1,2,3,4,1,2,3,5,2,3,6,3,4,4,5,6,6,7,7,7,8,8,8,8,5,6,7,7,8,8,8,6,7,8,8,7,8,0,1,2,3,8,1,2,3,2,3,3,8] (by decide) (by decide) (by decide)
    · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,0,0,0,1,2,2,3,3,3,3,3,3,3,3,4,4,4,0,2,3,1,2,5,6,6,6,6,6,6,6,7,7,2,5,2,5] (by decide) (by decide) (by decide)
  · refine SplitCertificate.split (b := ⟨2,6,8,2,6,8⟩) ?_ ?_
    · refine SplitCertificate.split (b := ⟨2,4,6,6,7,8⟩) ?_ ?_
      · exact SplitCertificate.colorZip (C := 8) [0,0,1,0,1,0,0,0,1,0,2,2,3,3,3,3,3,4,3,3,4,5,5,0,3,1,4,2,6,7,7,7,7,7,7,6,6,6] (by decide) (by decide) (by decide)
      · exact SplitCertificate.colorZip (C := 7) [0,0,1,1,0,0,0,1,2,2,3,3,3,3,4,4,3,0,3,1,2,5,6,6,5] (by decide) (by decide) (by decide)
    · exact SplitCertificate.colorZip (C := 6) [0,0,0,0,1,1,1,2,2,3,2,3,0,1,4,4,5,5] (by decide) (by decide) (by decide)

#print axioms split_10_3_8_1
theorem split_11_2_9_1 : SplitCertificate 11 11 ∅ (enum 11 2 9 true) := by
  refine SplitCertificate.split (b := ⟨1,7,9,1,7,9⟩) ?_ ?_
  · refine SplitCertificate.split (b := ⟨1,6,8,6,8,10⟩) ?_ ?_
    · refine SplitCertificate.split (b := ⟨1,6,7,7,8,9⟩) ?_ ?_
      · refine SplitCertificate.split (b := ⟨1,6,8,6,8,9⟩) ?_ ?_
        · refine SplitCertificate.split (b := ⟨1,6,9,1,6,9⟩) ?_ ?_
          · exact SplitCertificate.colorZip (C := 10) [0,0,0,0,0,0,0,1,0,1,1,1,1,2,0,2,2,2,3,0,3,3,4,0,4,5,0,0,0,0,0,0,0,0,1,0,1,1,1,1,2,0,2,2,2,3,0,3,3,4,0,4,5,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,6,8,8,8,8,8,8,8,8,8,9,6,9,9,9,9,9,6,6,0,1,2,3,4,5,6,1,2,3,4,5,7,2,3,4,5,8,3,4,5,9,4,5,5,6] (by decide) (by decide) (by decide)
          · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,0,1,2,0,1,2,0,1,0,0,0,1,0,1,2,0,1,3,0,1,3,3,4,4,4,4,4,4,4,4,4,4,4,5,4,4,4,5,5,5,5,5,6,4,4,6,5,5,5,6,4,7,5,5,4,4,5,5,6,6,6,7,8] (by decide) (by decide) (by decide)
        · exact SplitCertificate.colorZip (C := 6) [0,0,1,0,1,0,1,0,1,0,0,0,2,1,0,2,3,0,2,3,0,2,3,3,4,4,4,4,4,4,4,4,4,4,4,5,5,2,5] (by decide) (by decide) (by decide)
      · exact SplitCertificate.colorZip (C := 6) [0,0,1,0,1,0,1,0,1,0,0,0,2,1,0,2,3,0,2,3,0,2,3,1,3,4,4,4,4,4,4,4,4,4,4,5] (by decide) (by decide) (by decide)
    · exact SplitCertificate.colorZip (C := 6) [0,0,1,0,1,0,1,0,1,0,0,0,1,0,2,0,2,0,2,2,3,3,3,3,3,3,3,3,3,3,4,3,3,3,4,3,3,4,3,4,4,4,5] (by decide) (by decide) (by decide)
  · exact SplitCertificate.colorZip (C := 5) [0,0,1,0,1,0,1,0,1,0,0,0,1,0,2,0,2,0,2,0,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4] (by decide) (by decide) (by decide)

#print axioms split_11_2_9_1
theorem split_11_3_7_0 : SplitCertificate 11 12 ∅ (enum 11 3 7 false) := by
  refine SplitCertificate.split (b := ⟨2,5,8,2,5,8⟩) ?_ ?_
  · refine SplitCertificate.split (b := ⟨2,5,7,2,5,7⟩) ?_ ?_
    · exact SplitCertificate.colorZip (C := 11) [0,0,0,0,1,0,1,2,0,0,0,0,0,0,1,0,1,2,0,3,0,0,0,0,1,0,1,2,0,3,0,0,0,0,1,0,1,2,0,3,4,4,4,4,4,4,4,5,4,5,5,6,4,4,4,4,4,4,4,7,4,5,4,5,5,6,4,7,4,4,4,4,4,7,4,5,4,5,5,6,4,8,0,1,2,3,1,2,3,2,3,3,9,9,9,9,9,9,9,10,9,10,10,9,9,7,7,7,7,7,7,7,10,9,10,10,9,7,4,5,6,6,7,7,7,5,6,8,8,6,7,8,0,1,2,3,1,2,3,2,3,3] (by decide) (by decide) (by decide)
    · exact SplitCertificate.colorZip (C := 10) [0,0,1,0,0,0,1,0,2,2,0,0,1,0,2,3,0,0,1,0,2,3,4,4,4,4,5,4,4,4,4,6,4,5,5,4,7,6,4,4,6,4,5,5,4,7,8,0,3,1,3,2,3,9,9,9,9,9,6,6,6,6,9,6,6,6,6,8,6,8,3,3,3] (by decide) (by decide) (by decide)
  · exact SplitCertificate.colorZip (C := 10) [0,0,0,0,1,0,1,0,0,1,1,0,0,1,1,2,2,0,0,1,1,2,3,4,4,4,4,4,4,4,5,4,5,5,4,4,6,4,5,5,5,4,4,6,4,5,5,5,7,7,0,3,1,3,2,3,6,6,6,6,6,6,6,8,8,8,8,6,6,6,8,8,6,6,6,8,8,9,3,3,3] (by decide) (by decide) (by decide)

#print axioms split_11_3_7_0

theorem split_10_2_8_1_coverage (S : Family) (h : Search 10 2 8 true 10 S) : Clash 10 S :=
  split_10_2_8_1.excludes h

#print axioms split_10_2_8_1_coverage

theorem split_10_3_7_0_coverage (S : Family) (h : Search 10 3 7 false 11 S) : Clash 10 S :=
  split_10_3_7_0.excludes h

#print axioms split_10_3_7_0_coverage

theorem split_10_3_8_1_coverage (S : Family) (h : Search 10 3 8 true 10 S) : Clash 10 S :=
  split_10_3_8_1.excludes h

#print axioms split_10_3_8_1_coverage

theorem split_11_2_9_1_coverage (S : Family) (h : Search 11 2 9 true 11 S) : Clash 11 S :=
  split_11_2_9_1.excludes h

#print axioms split_11_2_9_1_coverage

theorem split_11_3_7_0_coverage (S : Family) (h : Search 11 3 7 false 12 S) : Clash 11 S :=
  split_11_3_7_0.excludes h

#print axioms split_11_3_7_0_coverage

end PacketRanks

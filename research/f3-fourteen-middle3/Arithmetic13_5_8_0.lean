import PacketSplit
namespace PacketRanks
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
theorem arithmetic_13_5_8_0 : SplitCertificate 13 14 ∅ (enum 13 5 8 false) := by
  refine SplitCertificate.split (b := ⟨4,6,8,4,6,8⟩) ?_ ?_
  · exact SplitCertificate.colorZip (C := 13) [0,0,0,1,0,0,0,0,0,1,0,2,0,0,0,1,0,2,0,0,0,1,0,2,0,0,0,1,0,2,3,3,3,3,4,3,3,3,3,3,3,4,3,5,3,3,3,3,4,3,5,3,3,3,3,4,3,5,0,1,2,1,2,2,6,6,6,6,7,6,6,6,6,6,6,7,6,8,6,6,6,6,7,6,8,3,4,5,5,4,5,5,0,1,2,1,2,2,9,9,9,9,10,9,9,9,9,9,9,10,9,11,6,7,8,8,7,8,8,3,4,5,5,4,5,5,0,1,2,1,2,2,12,12,12,12,12,12,9,10,11,11,10,11,11,6,7,8,8,7,8,8,3,4,5,5,4,5,5,0,1,2,1,2,2] (by decide) (by decide) (by decide)
  · refine SplitCertificate.split (b := ⟨4,7,9,4,7,9⟩) ?_ ?_
    · exact SplitCertificate.colorZip (C := 12) [0,0,0,0,1,1,0,0,1,2,0,0,1,2,0,0,1,2,3,3,3,3,3,3,4,4,3,3,3,4,5,3,3,3,4,5,0,2,1,2,6,6,6,6,6,6,7,7,6,6,6,7,8,3,5,5,4,5,0,2,1,2,9,9,9,9,9,9,10,10,6,8,8,7,8,3,5,5,4,5,0,2,1,2,11,11,11,11,8,8,8,5,5,5,2,2] (by decide) (by decide) (by decide)
    · refine SplitCertificate.split (b := ⟨4,5,6,6,7,8⟩) ?_ ?_
      · refine SplitCertificate.split (b := ⟨4,5,7,5,7,8⟩) ?_ ?_
        · exact SplitCertificate.colorZip (C := 11) [0,0,0,1,0,1,2,0,1,2,0,1,2,3,3,3,3,4,3,4,5,3,4,5,0,1,2,6,6,6,6,7,6,7,8,3,4,5,0,1,2,9,9,9,9,10,6,7,8,3,4,5,0,1,2] (by decide) (by decide) (by decide)
        · refine SplitCertificate.split (b := ⟨3,6,9,3,6,9⟩) ?_ ?_
          · exact SplitCertificate.colorZip (C := 10) [0,0,1,0,1,2,0,1,2,0,1,2,3,3,4,3,4,5,3,4,5,0,1,2,6,6,7,6,7,8,3,4,5,0,1,2,9,9,6,7,8,3,4,5,0,1,2] (by decide) (by decide) (by decide)
          · refine SplitCertificate.split (b := ⟨3,7,10,3,7,10⟩) ?_ ?_
            · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,1,0,1,2,0,1,2,3,3,3,4,4,3,4,5,0,1,2,6,6,6,7,7,3,4,5,0,1,2,8,5,2] (by decide) (by decide) (by decide)
            · refine SplitCertificate.split (b := ⟨3,5,8,3,5,8⟩) ?_ ?_
              · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,0,1,2,0,1,2,3,3,3,4,3,4,5,0,1,2,6,6,6,7,3,4,5,0,1,2] (by decide) (by decide) (by decide)
              · refine SplitCertificate.clash (core := {⟨4,6,8,4,6,8⟩,⟨4,7,9,4,7,9⟩,⟨4,5,7,5,7,8⟩,⟨3,6,9,3,6,9⟩,⟨3,7,10,3,7,10⟩,⟨3,5,8,3,5,8⟩}) (by decide) ?_
                exact Clash.left (Equal.trans (Equal.swap (Equal.trans (Equal.ap (i := 4) (t := 5) (j := 7) ⟨⟨4,5,7,5,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 5) (t := 7) (j := 8) ⟨⟨4,5,7,5,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩))) (Equal.symm (Equal.ap (i := 3) (t := 5) (j := 8) ⟨⟨3,5,8,3,5,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) ⟨⟨4,7,9,4,7,9⟩, by decide, rfl,rfl⟩ ⟨⟨3,5,8,3,5,8⟩, by decide, rfl,rfl⟩ (by decide)
      · refine SplitCertificate.split (b := ⟨3,6,9,3,6,9⟩) ?_ ?_
        · exact SplitCertificate.colorZip (C := 10) [0,0,1,0,1,2,0,1,2,0,1,2,3,3,4,3,4,5,3,4,5,0,1,2,6,6,7,6,7,8,3,4,5,0,1,2,9,9,6,7,8,3,4,5,0,1,2] (by decide) (by decide) (by decide)
        · refine SplitCertificate.split (b := ⟨3,7,10,3,7,10⟩) ?_ ?_
          · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,1,0,1,2,0,1,2,3,3,3,4,4,3,4,5,0,1,2,6,6,6,7,7,3,4,5,0,1,2,8,5,2] (by decide) (by decide) (by decide)
          · refine SplitCertificate.split (b := ⟨3,5,8,3,5,8⟩) ?_ ?_
            · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,0,1,2,0,1,2,3,3,3,4,3,4,5,0,1,2,6,6,6,7,3,4,5,0,1,2] (by decide) (by decide) (by decide)
            · refine SplitCertificate.clash (core := {⟨4,6,8,4,6,8⟩,⟨4,7,9,4,7,9⟩,⟨4,5,6,6,7,8⟩,⟨3,6,9,3,6,9⟩,⟨3,7,10,3,7,10⟩,⟨3,5,8,3,5,8⟩}) (by decide) ?_
              exact Clash.left (Equal.trans (Equal.swap (Equal.trans (Equal.half (Equal.ap (i := 4) (t := 5) (j := 6) ⟨⟨4,5,6,6,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨4,5,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 4) (t := 6) (j := 8) ⟨⟨4,6,8,4,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩)) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨4,5,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩))) (Equal.symm (Equal.ap (i := 3) (t := 5) (j := 8) ⟨⟨3,5,8,3,5,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) ⟨⟨4,7,9,4,7,9⟩, by decide, rfl,rfl⟩ ⟨⟨3,5,8,3,5,8⟩, by decide, rfl,rfl⟩ (by decide)

theorem arithmetic_13_5_8_0_coverage (S : Family) (h : Search 13 5 8 false 14 S) : Clash 13 S :=
  arithmetic_13_5_8_0.excludes h

#print axioms arithmetic_13_5_8_0_coverage
end PacketRanks

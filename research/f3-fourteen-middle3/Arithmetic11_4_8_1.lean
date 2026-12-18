import PacketSplit
namespace PacketRanks
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
theorem arithmetic_11_4_8_1 : SplitCertificate 11 11 ∅ (enum 11 4 8 true) := by
  refine SplitCertificate.split (b := ⟨3,5,7,5,7,10⟩) ?_ ?_
  · refine SplitCertificate.split (b := ⟨3,5,7,5,7,9⟩) ?_ ?_
    · refine SplitCertificate.split (b := ⟨3,4,5,5,7,9⟩) ?_ ?_
      · exact SplitCertificate.colorZip (C := 10) [0,0,0,0,1,0,1,2,0,0,0,0,0,1,0,1,2,0,0,0,0,0,1,0,1,2,0,3,3,3,3,3,3,3,4,3,4,4,5,3,3,3,3,3,3,6,3,4,3,4,4,5,3,0,1,2,3,1,2,4,2,3,6,6,6,6,6,6,6,7,7,7,7,8,7,3,4,5,5,6,6,6,4,5,7,7,5,6,0,1,2,6,1,2,7,2,6,6,7,8,8,9,9,9,7,8,9,9,8,9,3,4,5,5,9,9,4,5,9,5,9,0,1,2,9,1,2,2,9] (by decide) (by decide) (by decide)
      · refine SplitCertificate.split (b := ⟨3,6,7,6,7,8⟩) ?_ ?_
        · refine SplitCertificate.split (b := ⟨3,5,6,6,7,8⟩) ?_ ?_
          · exact SplitCertificate.colorZip (C := 9) [0,0,1,0,0,0,0,0,1,2,0,0,3,1,2,3,4,4,5,4,4,5,4,3,4,5,6,0,2,3,1,2,4,4,4,7,7,7,8,4,3,4,5,6,0,2,4,1,2,7,8,8,5,6,1,2] (by decide) (by decide) (by decide)
          · refine SplitCertificate.split (b := ⟨3,6,8,3,6,8⟩) ?_ ?_
            · refine SplitCertificate.split (b := ⟨2,4,7,4,7,10⟩) ?_ ?_
              · exact SplitCertificate.colorZip (C := 8) [0,0,1,0,0,0,1,2,0,0,3,1,2,3,4,5,4,3,4,5,6,0,2,3,1,2,4,4,7,4,3,4,5,6,0,2,1,2,6,2] (by decide) (by decide) (by decide)
              · exact SplitCertificate.colorZip (C := 7) [0,0,0,0,1,1,0,1,2,3,3,3,3,4,4,0,1,2,5,5,4,6,1,2,6,2] (by decide) (by decide) (by decide)
            · refine SplitCertificate.split (b := ⟨2,4,7,4,7,10⟩) ?_ ?_
              · exact SplitCertificate.colorZip (C := 7) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,1,3] (by decide) (by decide) (by decide)
              · refine SplitCertificate.clash (core := {⟨3,4,5,5,7,9⟩,⟨3,5,6,6,7,8⟩,⟨3,6,8,3,6,8⟩,⟨2,4,7,4,7,10⟩}) (by decide) ?_
                exact Clash.right (Equal.trans (Equal.trans (Equal.symm (Equal.ap (i := 5) (t := 7) (j := 9) ⟨⟨3,4,5,5,7,9⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩)) (Equal.symm (Equal.swap (Equal.half (Equal.ap (i := 3) (t := 5) (j := 6) ⟨⟨3,5,6,6,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨3,5,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))))) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩)) ⟨⟨3,4,5,5,7,9⟩, by decide, rfl,rfl⟩ ⟨⟨3,6,8,3,6,8⟩, by decide, rfl,rfl⟩ (by decide)
        · exact SplitCertificate.colorZip (C := 8) [0,0,0,0,1,1,0,2,1,3,2,4,4,2,4,5,0,2,1,3,6,6,6,2,4,5,0,7,1,3] (by decide) (by decide) (by decide)
    · refine SplitCertificate.split (b := ⟨3,4,6,6,7,8⟩) ?_ ?_
      · exact SplitCertificate.colorZip (C := 9) [0,0,1,0,0,0,1,2,0,0,3,1,2,3,4,4,4,5,5,3,4,5,6,0,2,3,1,2,4,4,7,4,8,7,3,4,5,6,0,2,4,1,2,7,7,7,6,6,2,2] (by decide) (by decide) (by decide)
      · refine SplitCertificate.split (b := ⟨3,6,8,3,6,8⟩) ?_ ?_
        · exact SplitCertificate.colorZip (C := 8) [0,0,0,0,1,1,0,2,1,3,2,4,4,2,4,5,0,2,1,3,6,6,6,2,4,5,0,7,1,3,5,3] (by decide) (by decide) (by decide)
        · refine SplitCertificate.split (b := ⟨2,4,7,4,7,10⟩) ?_ ?_
          · exact SplitCertificate.colorZip (C := 7) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,1,3] (by decide) (by decide) (by decide)
          · refine SplitCertificate.clash (core := {⟨3,5,7,5,7,9⟩,⟨3,4,6,6,7,8⟩,⟨3,6,8,3,6,8⟩,⟨2,4,7,4,7,10⟩}) (by decide) ?_
            exact Clash.left (Equal.trans (Equal.swap (Equal.half (Equal.ap (i := 3) (t := 4) (j := 6) ⟨⟨3,4,6,6,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨3,4,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) (Equal.symm (Equal.ap (i := 2) (t := 4) (j := 7) ⟨⟨2,4,7,4,7,10⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) ⟨⟨3,6,8,3,6,8⟩, by decide, rfl,rfl⟩ ⟨⟨2,4,7,4,7,10⟩, by decide, rfl,rfl⟩ (by decide)
  · refine SplitCertificate.split (b := ⟨3,6,8,3,6,8⟩) ?_ ?_
    · exact SplitCertificate.colorZip (C := 9) [0,0,1,0,0,0,1,2,0,0,1,2,3,3,3,3,4,4,3,3,3,3,4,5,0,2,1,2,6,6,6,6,7,7,3,5,5,6,4,5,0,2,1,2,8,8,8,5,5,8,5,2,2] (by decide) (by decide) (by decide)
    · refine SplitCertificate.split (b := ⟨3,4,6,6,7,9⟩) ?_ ?_
      · refine SplitCertificate.split (b := ⟨3,4,6,6,7,8⟩) ?_ ?_
        · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,1,2,3,3,4,3,3,4,5,0,1,2,6,6,7,3,6,4,5,0,1,2] (by decide) (by decide) (by decide)
        · exact SplitCertificate.colorZip (C := 7) [0,0,0,1,1,0,1,2,3,3,3,4,4,0,1,2,5,5,3,4,6,0,1,2] (by decide) (by decide) (by decide)
      · exact SplitCertificate.colorZip (C := 7) [0,0,0,1,1,0,1,2,3,3,3,4,4,0,1,2,5,5,3,4,6,0,1,2] (by decide) (by decide) (by decide)

theorem arithmetic_11_4_8_1_coverage (S : Family) (h : Search 11 4 8 true 11 S) : Clash 11 S :=
  arithmetic_11_4_8_1.excludes h

#print axioms arithmetic_11_4_8_1_coverage
end PacketRanks

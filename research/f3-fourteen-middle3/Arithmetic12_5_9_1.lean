import PacketSplit
namespace PacketRanks
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
theorem arithmetic_12_5_9_1 : SplitCertificate 12 12 ∅ (enum 12 5 9 true) := by
  refine SplitCertificate.split (b := ⟨4,7,8,7,8,10⟩) ?_ ?_
  · refine SplitCertificate.split (b := ⟨4,6,7,7,8,10⟩) ?_ ?_
    · refine SplitCertificate.split (b := ⟨4,5,7,7,8,10⟩) ?_ ?_
      · refine SplitCertificate.split (b := ⟨4,7,8,7,8,9⟩) ?_ ?_
        · refine SplitCertificate.split (b := ⟨4,6,7,7,8,9⟩) ?_ ?_
          · refine SplitCertificate.split (b := ⟨4,5,7,7,8,9⟩) ?_ ?_
            · exact SplitCertificate.colorZip (C := 11) [0,0,0,0,1,0,1,2,0,0,0,0,0,1,0,1,2,0,0,0,0,0,1,0,1,2,0,3,3,3,3,3,3,3,4,3,4,4,5,3,3,3,3,3,3,6,3,4,3,4,4,5,3,0,1,2,3,1,2,4,2,3,6,6,6,6,6,6,6,7,7,7,7,8,7,3,4,5,5,6,6,6,4,5,7,7,5,6,0,1,2,6,1,2,7,2,6,6,7,8,8,9,9,9,7,8,9,9,8,9,3,4,5,5,9,10,9,4,5,10,9,5,9,0,1,2,9,1,2,10,2,9,6,7,8,8,9,10,7,8,10,8,3,4,5,5,9,10,4,5,10,5,0,1,2,9,1,2,10,2,9] (by decide) (by decide) (by decide)
            · refine SplitCertificate.split (b := ⟨4,7,9,4,7,9⟩) ?_ ?_
              · exact SplitCertificate.colorZip (C := 10) [0,0,0,0,1,2,1,2,0,1,2,1,3,1,4,4,1,1,4,5,6,0,1,2,1,3,5,5,7,1,8,4,5,6,0,8,2,5,3,5,7,7,1,8,4,9,6,0,8,2,8,3,7,4,9,6,2,8,3] (by decide) (by decide) (by decide)
              · refine SplitCertificate.split (b := ⟨4,6,8,6,8,10⟩) ?_ ?_
                · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,2,0,2,0,1,2,0,3,1,4,1,1,4,4,5,0,1,2,1,3,6,6,1,7,4,6,5,0,7,2,6,3,6,8,1,7,4,8,5,0,7,2,7,3,7] (by decide) (by decide) (by decide)
                · refine SplitCertificate.split (b := ⟨3,6,9,3,6,9⟩) ?_ ?_
                  · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,7,1,3,6,2,4,5,0,7,1,3] (by decide) (by decide) (by decide)
                  · refine SplitCertificate.split (b := ⟨3,5,8,5,8,11⟩) ?_ ?_
                    · exact SplitCertificate.colorZip (C := 7) [0,0,1,1,0,0,1,2,3,3,4,4,0,3,1,2,5,3,4,6,0,5,1,2,6,2] (by decide) (by decide) (by decide)
                    · refine SplitCertificate.clash (core := {⟨4,5,7,7,8,9⟩,⟨4,7,9,4,7,9⟩,⟨4,6,8,6,8,10⟩,⟨3,6,9,3,6,9⟩,⟨3,5,8,5,8,11⟩}) (by decide) ?_
                      exact Clash.left (Equal.trans (Equal.swap (Equal.half (Equal.ap (i := 4) (t := 5) (j := 7) ⟨⟨4,5,7,7,8,9⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 7) (t := 8) (j := 9) ⟨⟨4,5,7,7,8,9⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 4) (t := 7) (j := 9) ⟨⟨4,7,9,4,7,9⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) (Equal.symm (Equal.ap (i := 3) (t := 5) (j := 8) ⟨⟨3,5,8,5,8,11⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) ⟨⟨4,7,9,4,7,9⟩, by decide, rfl,rfl⟩ ⟨⟨3,5,8,5,8,11⟩, by decide, rfl,rfl⟩ (by decide)
          · refine SplitCertificate.split (b := ⟨4,5,6,6,8,10⟩) ?_ ?_
            · refine SplitCertificate.split (b := ⟨3,6,8,6,8,11⟩) ?_ ?_
              · refine SplitCertificate.split (b := ⟨3,6,8,6,8,10⟩) ?_ ?_
                · refine SplitCertificate.split (b := ⟨3,5,6,6,8,10⟩) ?_ ?_
                  · exact SplitCertificate.colorZip (C := 10) [0,0,1,0,0,0,2,1,1,3,0,0,2,1,1,3,2,4,4,5,4,2,4,4,2,6,5,5,7,0,2,2,1,5,3,4,4,6,8,4,2,4,4,6,6,5,8,7,0,3,6,1,8,3,4,9,9,8,9,2,7,7,6,5,7,0,3,6,1,3,9,9,7,7,3] (by decide) (by decide) (by decide)
                  · refine SplitCertificate.split (b := ⟨4,7,9,4,7,9⟩) ?_ ?_
                    · refine SplitCertificate.split (b := ⟨3,7,9,3,7,9⟩) ?_ ?_
                      · exact SplitCertificate.colorZip (C := 9) [0,0,1,0,0,0,1,2,0,0,3,1,2,3,4,5,4,3,4,5,6,0,2,3,1,2,4,4,7,4,3,4,5,6,0,2,8,1,2,7,5,6,1,2,6,2] (by decide) (by decide) (by decide)
                      · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,7,1,3] (by decide) (by decide) (by decide)
                    · refine SplitCertificate.split (b := ⟨3,6,9,3,6,9⟩) ?_ ?_
                      · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,7,1,3,4,5,1,3] (by decide) (by decide) (by decide)
                      · exact SplitCertificate.colorZip (C := 7) [0,0,1,1,0,0,1,2,3,3,4,4,0,3,1,2,5,3,4,6,0,5,1,2,6,2] (by decide) (by decide) (by decide)
                · refine SplitCertificate.split (b := ⟨4,7,9,4,7,9⟩) ?_ ?_
                  · refine SplitCertificate.split (b := ⟨4,5,6,6,7,9⟩) ?_ ?_
                    · refine SplitCertificate.split (b := ⟨3,7,9,3,7,9⟩) ?_ ?_
                      · refine SplitCertificate.split (b := ⟨3,5,6,6,7,9⟩) ?_ ?_
                        · refine SplitCertificate.split (b := ⟨3,5,7,5,7,9⟩) ?_ ?_
                          · exact SplitCertificate.colorZip (C := 9) [0,0,1,0,0,0,1,2,0,0,3,1,2,3,4,4,5,4,3,4,5,6,0,2,3,1,2,4,4,7,8,4,3,4,5,6,0,2,7,1,2,6,6,2,2,6,2] (by decide) (by decide) (by decide)
                          · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,7,1,3,5,3,5,3] (by decide) (by decide) (by decide)
                        · refine SplitCertificate.split (b := ⟨2,5,8,5,8,11⟩) ?_ ?_
                          · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,2,1,0,1,3,2,4,3,5,1,1,5,1,0,1,3,2,4,3,6,1,7,5,7,0,4,2,4,7,4,7,4] (by decide) (by decide) (by decide)
                          · exact SplitCertificate.colorZip (C := 7) [0,0,0,1,1,0,1,2,3,3,3,4,4,0,1,2,5,4,6,1,2,6,2,6,2] (by decide) (by decide) (by decide)
                      · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,7,1,3] (by decide) (by decide) (by decide)
                    · refine SplitCertificate.split (b := ⟨2,5,8,5,8,11⟩) ?_ ?_
                      · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,2,1,0,1,3,2,4,3,5,1,1,5,1,0,1,3,2,4,3,6,1,7,5,7,0,4,2,4,7,7,4,4,7,4] (by decide) (by decide) (by decide)
                      · exact SplitCertificate.colorZip (C := 7) [0,0,0,1,1,0,1,2,3,3,3,4,4,0,1,2,5,4,6,1,2,6,6,2,6,2] (by decide) (by decide) (by decide)
                  · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,7,1,3,5,3] (by decide) (by decide) (by decide)
              · exact SplitCertificate.colorZip (C := 9) [0,0,1,0,0,0,1,2,0,0,1,2,3,3,3,4,3,3,3,3,4,5,0,2,1,2,6,6,6,7,6,3,5,5,4,5,0,2,1,2,8,8,8,5,5,5,2,2,8,8,5,5,2] (by decide) (by decide) (by decide)
            · refine SplitCertificate.split (b := ⟨4,7,9,4,7,9⟩) ?_ ?_
              · refine SplitCertificate.split (b := ⟨3,7,9,3,7,9⟩) ?_ ?_
                · refine SplitCertificate.split (b := ⟨3,5,7,5,7,9⟩) ?_ ?_
                  · exact SplitCertificate.colorZip (C := 9) [0,0,1,0,0,0,1,2,0,0,3,1,2,3,4,5,4,3,4,5,6,0,2,3,1,2,4,4,7,4,3,4,5,6,0,2,8,1,2,4,7,3,6,5,6,0,2,8,1,2,6,2] (by decide) (by decide) (by decide)
                  · refine SplitCertificate.split (b := ⟨3,6,9,3,6,9⟩) ?_ ?_
                    · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,7,1,3,4,5,1,3,5,3] (by decide) (by decide) (by decide)
                    · exact SplitCertificate.colorZip (C := 7) [0,0,1,1,0,0,1,2,3,3,4,4,0,3,1,2,5,3,4,6,0,5,1,2,6,2,6,2] (by decide) (by decide) (by decide)
                · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,7,1,3,7] (by decide) (by decide) (by decide)
              · refine SplitCertificate.split (b := ⟨3,6,9,3,6,9⟩) ?_ ?_
                · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,2,4,2,4,5,0,2,1,3,6,6,2,4,5,0,7,1,3,6,2,4,5,0,7,1,3] (by decide) (by decide) (by decide)
                · refine SplitCertificate.clash (core := {⟨4,6,7,7,8,9⟩,⟨4,5,6,6,8,10⟩,⟨4,7,9,4,7,9⟩,⟨3,6,9,3,6,9⟩}) (by decide) ?_
                  exact Clash.right (Equal.trans (Equal.trans (Equal.symm (Equal.ap (i := 6) (t := 8) (j := 10) ⟨⟨4,5,6,6,8,10⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩)) (Equal.symm (Equal.swap (Equal.half (Equal.ap (i := 4) (t := 6) (j := 7) ⟨⟨4,6,7,7,8,9⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 7) (t := 8) (j := 9) ⟨⟨4,6,7,7,8,9⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 4) (t := 7) (j := 9) ⟨⟨4,7,9,4,7,9⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))))) (Equal.ap (i := 4) (t := 7) (j := 9) ⟨⟨4,7,9,4,7,9⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩)) ⟨⟨4,5,6,6,8,10⟩, by decide, rfl,rfl⟩ ⟨⟨4,7,9,4,7,9⟩, by decide, rfl,rfl⟩ (by decide)
        · refine SplitCertificate.split (b := ⟨4,5,6,6,8,10⟩) ?_ ?_
          · exact SplitCertificate.colorZip (C := 10) [0,0,0,0,1,2,1,2,0,1,2,1,3,1,4,4,1,1,5,4,5,6,0,1,2,1,3,5,7,7,1,5,5,4,5,6,0,5,2,5,3,5,7,8,1,9,9,4,9,6,0,9,2,9,3] (by decide) (by decide) (by decide)
          · exact SplitCertificate.colorZip (C := 9) [0,0,0,0,1,1,0,2,1,3,2,4,4,2,4,5,0,2,1,3,6,6,6,2,4,5,0,7,1,3,6,8,8,2,4,5,0,7,1,3] (by decide) (by decide) (by decide)
      · exact SplitCertificate.colorZip (C := 10) [0,0,0,0,1,1,0,2,1,2,3,2,4,4,2,4,5,0,2,1,2,3,6,6,6,2,4,5,0,7,1,7,3,6,8,8,2,4,5,0,7,1,7,3,8,9,4,5,1,7,3] (by decide) (by decide) (by decide)
    · refine SplitCertificate.split (b := ⟨3,6,8,6,8,11⟩) ?_ ?_
      · exact SplitCertificate.colorZip (C := 10) [0,0,1,0,0,0,1,2,0,0,3,1,1,2,3,4,4,5,4,3,4,4,5,6,0,2,3,1,3,2,4,4,7,8,4,3,4,4,5,6,0,2,7,1,8,2,4,9,9,8,9,3,6,6,5,6,0,2,7,1,2,9,9,6,6,2] (by decide) (by decide) (by decide)
      · exact SplitCertificate.colorZip (C := 9) [0,0,1,0,0,0,1,2,0,0,1,2,3,3,3,4,3,3,3,3,4,5,0,2,1,2,6,6,6,7,6,3,5,5,4,5,0,2,1,2,8,8,8,5,5,5,2,2,8,8,5,5,2] (by decide) (by decide) (by decide)
  · exact SplitCertificate.colorZip (C := 9) [0,0,0,0,1,1,0,2,1,2,3,2,4,4,2,4,5,0,2,1,2,3,6,6,6,2,4,5,0,7,1,7,3,6,8,8,2,4,5,0,7,1,7,3] (by decide) (by decide) (by decide)

theorem arithmetic_12_5_9_1_coverage (S : Family) (h : Search 12 5 9 true 12 S) : Clash 12 S :=
  arithmetic_12_5_9_1.excludes h

#print axioms arithmetic_12_5_9_1_coverage
end PacketRanks

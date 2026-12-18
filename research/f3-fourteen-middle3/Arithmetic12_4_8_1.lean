import PacketSplit
namespace PacketRanks
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
theorem arithmetic_12_4_8_1 : SplitCertificate 12 12 ∅ (enum 12 4 8 true) := by
  refine SplitCertificate.split (b := ⟨3,4,5,5,7,10⟩) ?_ ?_
  · refine SplitCertificate.split (b := ⟨3,4,5,5,7,9⟩) ?_ ?_
    · refine SplitCertificate.split (b := ⟨3,6,8,3,6,8⟩) ?_ ?_
      · exact SplitCertificate.colorZip (C := 11) [0,0,0,0,1,0,1,2,0,0,0,0,0,1,0,1,2,0,0,0,0,0,1,0,1,2,0,0,0,0,0,1,0,1,2,0,3,3,3,3,3,3,3,4,3,4,4,5,3,3,3,3,3,3,6,3,4,3,4,4,5,3,3,3,3,3,3,6,3,4,3,4,4,5,3,0,1,2,3,1,2,4,2,3,6,6,6,6,6,6,6,7,7,7,7,8,7,6,6,6,6,6,6,6,7,7,7,7,8,7,3,4,5,5,6,6,6,4,5,7,7,5,6,0,1,2,6,1,2,7,2,6,9,9,9,9,9,9,9,10,9,10,10,9,6,7,8,8,9,9,7,8,10,10,8,9,3,4,5,5,9,9,4,5,10,10,5,9,0,1,2,9,1,2,10,2,9] (by decide) (by decide) (by decide)
      · refine SplitCertificate.split (b := ⟨3,5,7,5,7,11⟩) ?_ ?_
        · refine SplitCertificate.split (b := ⟨3,5,7,5,7,10⟩) ?_ ?_
          · refine SplitCertificate.split (b := ⟨3,5,7,5,7,9⟩) ?_ ?_
            · exact SplitCertificate.colorZip (C := 10) [0,0,1,0,0,0,1,0,2,0,0,1,0,2,0,0,1,0,2,3,3,3,3,4,3,3,3,3,5,3,4,4,3,6,3,3,5,3,4,4,3,6,0,3,1,4,2,5,5,5,5,7,5,7,5,5,5,5,7,7,7,8,3,5,5,5,4,7,5,6,0,5,1,7,2,9,9,9,9,9,9,9,9,9,9,9,9] (by decide) (by decide) (by decide)
            · refine SplitCertificate.split (b := ⟨3,4,6,6,7,8⟩) ?_ ?_
              · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,1,0,2,1,3,0,2,1,3,2,4,5,2,5,6,2,2,5,6,0,2,1,3,4,4,7,4,7,8,2,4,5,6,0,4,1,3] (by decide) (by decide) (by decide)
              · refine SplitCertificate.split (b := ⟨2,4,7,4,7,11⟩) ?_ ?_
                · refine SplitCertificate.split (b := ⟨2,4,7,4,7,10⟩) ?_ ?_
                  · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,0,2,1,3,2,4,2,4,5,2,2,4,5,0,2,1,3,6,6,6,7,7,2,4,5,0,1,3] (by decide) (by decide) (by decide)
                  · refine SplitCertificate.clash (core := {⟨3,6,8,3,6,8⟩,⟨3,5,7,5,7,9⟩,⟨3,4,6,6,7,8⟩,⟨2,4,7,4,7,10⟩}) (by decide) ?_
                    exact Clash.left (Equal.trans (Equal.swap (Equal.half (Equal.ap (i := 3) (t := 4) (j := 6) ⟨⟨3,4,6,6,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨3,4,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) (Equal.symm (Equal.ap (i := 2) (t := 4) (j := 7) ⟨⟨2,4,7,4,7,10⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) ⟨⟨3,6,8,3,6,8⟩, by decide, rfl,rfl⟩ ⟨⟨2,4,7,4,7,10⟩, by decide, rfl,rfl⟩ (by decide)
                · refine SplitCertificate.clash (core := {⟨3,6,8,3,6,8⟩,⟨3,5,7,5,7,9⟩,⟨3,4,6,6,7,8⟩,⟨2,4,7,4,7,11⟩}) (by decide) ?_
                  exact Clash.left (Equal.trans (Equal.swap (Equal.half (Equal.ap (i := 3) (t := 4) (j := 6) ⟨⟨3,4,6,6,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨3,4,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) (Equal.symm (Equal.ap (i := 2) (t := 4) (j := 7) ⟨⟨2,4,7,4,7,11⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) ⟨⟨3,6,8,3,6,8⟩, by decide, rfl,rfl⟩ ⟨⟨2,4,7,4,7,11⟩, by decide, rfl,rfl⟩ (by decide)
          · refine SplitCertificate.split (b := ⟨3,4,6,6,7,9⟩) ?_ ?_
            · refine SplitCertificate.split (b := ⟨3,4,6,6,7,8⟩) ?_ ?_
              · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,1,0,1,2,0,3,1,2,3,4,5,3,4,5,6,3,5,6,0,3,1,2,4,4,7,4,4,7,8,3,5,6,0,4,1,2] (by decide) (by decide) (by decide)
              · refine SplitCertificate.split (b := ⟨2,4,7,4,7,11⟩) ?_ ?_
                · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,1,2,0,3,1,2,3,4,3,4,5,3,4,5,0,3,1,2,6,6,6,7,7,3,4,5,0,1,2] (by decide) (by decide) (by decide)
                · refine SplitCertificate.clash (core := {⟨3,6,8,3,6,8⟩,⟨3,5,7,5,7,10⟩,⟨3,4,6,6,7,8⟩,⟨2,4,7,4,7,11⟩}) (by decide) ?_
                  exact Clash.left (Equal.trans (Equal.swap (Equal.half (Equal.ap (i := 3) (t := 4) (j := 6) ⟨⟨3,4,6,6,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨3,4,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) (Equal.symm (Equal.ap (i := 2) (t := 4) (j := 7) ⟨⟨2,4,7,4,7,11⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))) ⟨⟨3,6,8,3,6,8⟩, by decide, rfl,rfl⟩ ⟨⟨2,4,7,4,7,11⟩, by decide, rfl,rfl⟩ (by decide)
            · refine SplitCertificate.split (b := ⟨2,4,7,4,7,11⟩) ?_ ?_
              · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,1,2,0,3,1,2,3,4,3,4,5,3,4,5,0,3,1,2,6,6,6,7,7,3,4,5,0,1,2] (by decide) (by decide) (by decide)
              · refine SplitCertificate.split (b := ⟨2,6,9,2,6,9⟩) ?_ ?_
                · exact SplitCertificate.colorZip (C := 7) [0,0,0,1,1,0,1,2,0,1,2,3,3,3,4,4,3,4,5,0,1,2,6,6,4,5,1,2] (by decide) (by decide) (by decide)
                · refine SplitCertificate.clash (core := {⟨3,6,8,3,6,8⟩,⟨3,5,7,5,7,10⟩,⟨3,4,6,6,7,9⟩,⟨2,4,7,4,7,11⟩,⟨2,6,9,2,6,9⟩}) (by decide) ?_
                  exact Clash.nested (Equal.trans (Equal.trans (Equal.symm (Equal.ap (i := 2) (t := 6) (j := 9) ⟨⟨2,6,9,2,6,9⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩)) (Equal.cross (Equal.ap (i := 2) (t := 4) (j := 7) ⟨⟨2,4,7,4,7,11⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.symm (Equal.ap (i := 3) (t := 4) (j := 6) ⟨⟨3,4,6,6,7,9⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩)))) (Equal.swap (Equal.trans (Equal.ap (i := 3) (t := 5) (j := 7) ⟨⟨3,5,7,5,7,10⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 5) (t := 7) (j := 10) ⟨⟨3,5,7,5,7,10⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩)))) (by decide) (by decide) (by decide) (by decide) (by decide)
        · refine SplitCertificate.split (b := ⟨3,4,6,6,7,10⟩) ?_ ?_
          · refine SplitCertificate.split (b := ⟨3,4,6,6,7,9⟩) ?_ ?_
            · refine SplitCertificate.split (b := ⟨3,4,6,6,7,8⟩) ?_ ?_
              · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,1,0,1,2,0,1,2,3,3,4,3,3,4,5,3,3,4,5,0,1,2,6,6,7,6,6,7,8,3,6,4,5,0,1,2] (by decide) (by decide) (by decide)
              · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,1,2,0,1,2,3,3,3,4,4,3,4,5,0,1,2,6,6,6,7,7,3,4,5,0,1,2] (by decide) (by decide) (by decide)
            · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,1,2,0,1,2,3,3,3,4,4,3,4,5,0,1,2,6,6,6,7,7,3,4,5,0,1,2] (by decide) (by decide) (by decide)
          · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,1,2,0,1,2,3,3,3,4,4,3,4,5,0,1,2,6,6,6,7,7,3,4,5,0,1,2] (by decide) (by decide) (by decide)
    · refine SplitCertificate.split (b := ⟨3,6,8,3,6,8⟩) ?_ ?_
      · exact SplitCertificate.colorZip (C := 10) [0,0,1,0,0,0,0,0,1,2,0,0,3,1,2,0,0,3,1,2,3,4,4,5,4,4,5,4,3,4,5,6,3,4,3,5,6,0,2,3,1,2,4,4,4,7,7,7,8,4,4,4,7,8,3,4,4,5,6,0,2,4,1,2,9,9,9,9,7,8,5,6,1,2] (by decide) (by decide) (by decide)
      · refine SplitCertificate.split (b := ⟨3,5,6,6,7,8⟩) ?_ ?_
        · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,1,0,2,1,3,0,2,1,3,2,4,5,4,2,5,6,2,2,5,6,0,2,1,3,4,4,7,4,4,7,8,2,4,5,6,0,4,1,3] (by decide) (by decide) (by decide)
        · refine SplitCertificate.split (b := ⟨2,4,7,4,7,11⟩) ?_ ?_
          · refine SplitCertificate.split (b := ⟨2,4,7,4,7,10⟩) ?_ ?_
            · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,2,1,3,0,2,1,3,2,4,2,4,5,2,2,4,5,0,2,1,3,6,6,6,7,7,2,4,5,0,1,3] (by decide) (by decide) (by decide)
            · refine SplitCertificate.clash (core := {⟨3,4,5,5,7,9⟩,⟨3,6,8,3,6,8⟩,⟨3,5,6,6,7,8⟩,⟨2,4,7,4,7,10⟩}) (by decide) ?_
              exact Clash.right (Equal.trans (Equal.trans (Equal.symm (Equal.ap (i := 5) (t := 7) (j := 9) ⟨⟨3,4,5,5,7,9⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩)) (Equal.symm (Equal.swap (Equal.half (Equal.ap (i := 3) (t := 5) (j := 6) ⟨⟨3,5,6,6,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨3,5,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))))) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩)) ⟨⟨3,4,5,5,7,9⟩, by decide, rfl,rfl⟩ ⟨⟨3,6,8,3,6,8⟩, by decide, rfl,rfl⟩ (by decide)
          · refine SplitCertificate.clash (core := {⟨3,4,5,5,7,9⟩,⟨3,6,8,3,6,8⟩,⟨3,5,6,6,7,8⟩,⟨2,4,7,4,7,11⟩}) (by decide) ?_
            exact Clash.right (Equal.trans (Equal.trans (Equal.symm (Equal.ap (i := 5) (t := 7) (j := 9) ⟨⟨3,4,5,5,7,9⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩)) (Equal.symm (Equal.swap (Equal.half (Equal.ap (i := 3) (t := 5) (j := 6) ⟨⟨3,5,6,6,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨3,5,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))))) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩)) ⟨⟨3,4,5,5,7,9⟩, by decide, rfl,rfl⟩ ⟨⟨3,6,8,3,6,8⟩, by decide, rfl,rfl⟩ (by decide)
  · refine SplitCertificate.split (b := ⟨3,6,8,3,6,8⟩) ?_ ?_
    · exact SplitCertificate.colorZip (C := 10) [0,0,1,0,0,0,0,0,1,0,2,0,0,0,1,2,0,0,3,1,2,3,4,4,5,4,4,5,4,3,4,4,5,4,4,6,4,3,4,5,6,0,2,3,1,2,4,4,4,7,7,7,8,4,4,4,4,7,7,7,8,4,3,4,5,6,0,2,4,1,2,9,9,9,9,7,8,9,8,9,5,6,1,2] (by decide) (by decide) (by decide)
    · refine SplitCertificate.split (b := ⟨3,5,6,6,7,9⟩) ?_ ?_
      · refine SplitCertificate.split (b := ⟨3,5,6,6,7,8⟩) ?_ ?_
        · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,1,0,1,2,0,3,1,2,3,4,5,4,3,4,5,4,6,3,5,6,0,3,1,2,4,4,7,4,4,4,7,4,8,3,5,6,0,4,1,2] (by decide) (by decide) (by decide)
        · refine SplitCertificate.split (b := ⟨2,4,7,4,7,11⟩) ?_ ?_
          · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,1,2,0,3,1,2,3,4,3,4,5,3,4,5,0,3,1,2,6,6,6,7,7,3,4,5,0,1,2] (by decide) (by decide) (by decide)
          · refine SplitCertificate.clash (core := {⟨3,4,5,5,7,10⟩,⟨3,6,8,3,6,8⟩,⟨3,5,6,6,7,8⟩,⟨2,4,7,4,7,11⟩}) (by decide) ?_
            exact Clash.right (Equal.trans (Equal.trans (Equal.symm (Equal.ap (i := 5) (t := 7) (j := 10) ⟨⟨3,4,5,5,7,10⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩)) (Equal.symm (Equal.swap (Equal.half (Equal.ap (i := 3) (t := 5) (j := 6) ⟨⟨3,5,6,6,7,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 6) (t := 7) (j := 8) ⟨⟨3,5,6,6,7,8⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))))) (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩)) ⟨⟨3,4,5,5,7,10⟩, by decide, rfl,rfl⟩ ⟨⟨3,6,8,3,6,8⟩, by decide, rfl,rfl⟩ (by decide)
      · refine SplitCertificate.split (b := ⟨2,4,7,4,7,11⟩) ?_ ?_
        · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,1,0,1,2,0,3,1,2,3,4,3,4,5,3,4,5,0,3,1,2,6,6,6,7,7,3,4,5,0,1,2] (by decide) (by decide) (by decide)
        · refine SplitCertificate.split (b := ⟨2,6,9,2,6,9⟩) ?_ ?_
          · exact SplitCertificate.colorZip (C := 7) [0,0,0,1,1,0,1,2,0,1,2,3,3,3,4,4,3,4,5,0,1,2,6,6,4,5,1,2] (by decide) (by decide) (by decide)
          · refine SplitCertificate.clash (core := {⟨3,4,5,5,7,10⟩,⟨3,6,8,3,6,8⟩,⟨3,5,6,6,7,9⟩,⟨2,4,7,4,7,11⟩,⟨2,6,9,2,6,9⟩}) (by decide) ?_
            exact Clash.nested (Equal.trans (Equal.ap (i := 6) (t := 7) (j := 9) ⟨⟨3,5,6,6,7,9⟩, by decide, .inr ⟨rfl,rfl,rfl⟩⟩) (Equal.symm (Equal.swap (Equal.trans (Equal.symm (Equal.swap (Equal.cross (Equal.ap (i := 2) (t := 4) (j := 7) ⟨⟨2,4,7,4,7,11⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.symm (Equal.ap (i := 3) (t := 4) (j := 5) ⟨⟨3,4,5,5,7,10⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩))))) (Equal.swap (Equal.cross (Equal.ap (i := 2) (t := 6) (j := 9) ⟨⟨2,6,9,2,6,9⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩) (Equal.symm (Equal.ap (i := 3) (t := 6) (j := 8) ⟨⟨3,6,8,3,6,8⟩, by decide, .inl ⟨rfl,rfl,rfl⟩⟩)))))))) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem arithmetic_12_4_8_1_coverage (S : Family) (h : Search 12 4 8 true 12 S) : Clash 12 S :=
  arithmetic_12_4_8_1.excludes h

#print axioms arithmetic_12_4_8_1_coverage
end PacketRanks

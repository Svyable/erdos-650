import PacketSplit
namespace PacketRanks
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
theorem split_12_2_10_1 : SplitCertificate 12 12 ∅ (enum 12 2 10 true) := by
  refine SplitCertificate.split (b := ⟨1,8,10,1,8,10⟩) ?_ ?_
  · refine SplitCertificate.split (b := ⟨1,7,9,7,9,11⟩) ?_ ?_
    · refine SplitCertificate.split (b := ⟨1,7,8,8,9,10⟩) ?_ ?_
      · refine SplitCertificate.split (b := ⟨1,7,9,7,9,10⟩) ?_ ?_
        · refine SplitCertificate.split (b := ⟨1,7,10,1,7,10⟩) ?_ ?_
          · refine SplitCertificate.split (b := ⟨1,6,9,6,9,11⟩) ?_ ?_
            · refine SplitCertificate.split (b := ⟨1,6,8,8,9,10⟩) ?_ ?_
              · refine SplitCertificate.split (b := ⟨1,6,7,7,9,10⟩) ?_ ?_
                · refine SplitCertificate.split (b := ⟨1,6,9,6,9,10⟩) ?_ ?_
                  · refine SplitCertificate.split (b := ⟨1,6,7,7,8,10⟩) ?_ ?_
                    · refine SplitCertificate.split (b := ⟨1,6,8,6,8,10⟩) ?_ ?_
                      · refine SplitCertificate.split (b := ⟨1,6,10,1,6,10⟩) ?_ ?_
                        · exact SplitCertificate.colorZip (C := 11) [0,0,0,0,0,0,0,0,1,0,1,1,1,1,1,2,0,2,2,2,2,3,0,3,3,3,4,0,4,4,5,0,5,6,0,0,0,0,0,0,0,0,0,1,0,1,1,1,1,1,2,0,2,2,2,2,3,0,3,3,3,4,0,4,4,5,0,5,6,0,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,7,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,7,10,10,10,10,10,10,10,10,10,7,7,7,0,1,2,3,4,5,6,7,1,2,3,4,5,6,8,2,3,4,5,6,9,3,4,5,6,10,4,5,6,5,6,6,7] (by decide) (by decide) (by decide)
                        · exact SplitCertificate.colorZip (C := 10) [0,0,0,0,1,0,1,1,2,0,1,2,3,0,1,2,0,0,0,0,1,0,1,1,2,0,1,2,3,0,1,2,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,5,5,5,6,6,6,6,6,6,6,6,6,6,6,7,5,5,7,6,6,6,7,7,7,7,7,8,5,8,6,6,8,7,7,8,5,5,5,6,6,6,7,7,7,8,8,8,9,9] (by decide) (by decide) (by decide)
                      · exact SplitCertificate.colorZip (C := 8) [0,0,1,0,1,0,1,0,1,0,0,0,0,2,2,1,0,2,3,4,0,2,3,4,0,2,3,4,1,4,0,4,5,5,5,5,5,5,5,5,6,5,5,6,5,6,5,6,6,2,7,7] (by decide) (by decide) (by decide)
                    · exact SplitCertificate.colorZip (C := 7) [0,0,1,0,1,0,1,0,1,0,0,0,2,2,1,0,2,3,4,0,2,3,4,0,2,3,4,1,1,4,0,4,5,5,5,5,5,5,5,5,5,5,6,6] (by decide) (by decide) (by decide)
                  · exact SplitCertificate.colorZip (C := 10) [0,0,0,1,0,1,2,0,1,2,0,1,2,2,0,0,0,0,3,1,0,1,1,2,0,1,3,4,0,1,3,4,4,4,5,5,5,5,5,5,5,5,6,5,5,6,6,6,7,5,7,6,5,8,5,5,6,6,7,7,3,3,9,9] (by decide) (by decide) (by decide)
                · exact SplitCertificate.colorZip (C := 8) [0,0,0,1,0,1,2,0,1,2,0,1,2,1,2,0,0,0,0,3,1,0,1,1,2,0,1,3,4,0,1,3,4,1,3,4,4,5,5,5,5,5,5,5,5,5,5,5,6,6,6,5,5,6,6,5,6,7,7] (by decide) (by decide) (by decide)
              · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,0,1,2,0,1,2,0,1,2,2,0,0,0,0,3,1,0,1,1,2,0,1,3,4,0,1,3,4,3,4,2,4,5,5,5,5,5,5,5,5,5,5,6,5,5,5,6,6,6,6,7,5,5,6,6,6,7,5,6,6,5,6,7,7,8,8] (by decide) (by decide) (by decide)
            · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,0,1,2,0,1,2,0,1,2,2,0,0,0,0,1,0,1,2,0,1,3,0,1,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,5,4,4,4,5,5,5,5,5,5,5,6,4,4,6,5,5,5,6,6,6,4,7,5,5,6,7,4,4,5,5,6,6,6,7,8,8] (by decide) (by decide) (by decide)
          · exact SplitCertificate.colorZip (C := 9) [0,0,0,1,0,1,2,0,1,2,0,1,2,0,1,0,0,0,1,0,1,2,0,1,3,0,1,3,0,1,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,5,4,4,4,4,5,5,5,5,5,5,6,4,4,4,6,5,5,5,5,6,4,4,7,5,5,5,6,4,7,5,5,4,4,5,5,6,6,6,7,6,7,8] (by decide) (by decide) (by decide)
        · exact SplitCertificate.colorZip (C := 6) [0,0,1,0,1,0,1,0,1,0,1,0,0,0,2,1,0,2,3,0,2,3,0,2,3,0,2,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,2,5] (by decide) (by decide) (by decide)
      · exact SplitCertificate.colorZip (C := 6) [0,0,1,0,1,0,1,0,1,0,1,0,0,0,2,1,0,2,3,0,2,3,0,2,3,0,2,3,1,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5] (by decide) (by decide) (by decide)
    · exact SplitCertificate.colorZip (C := 6) [0,0,1,0,1,0,1,0,1,0,1,0,0,0,1,0,2,0,2,0,2,0,2,2,3,3,3,3,3,3,3,3,3,3,3,3,4,3,3,3,3,4,3,3,3,4,3,3,4,3,4,4,4,4,5] (by decide) (by decide) (by decide)
  · exact SplitCertificate.colorZip (C := 5) [0,0,1,0,1,0,1,0,1,0,1,0,0,0,1,0,2,0,2,0,2,0,2,0,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4] (by decide) (by decide) (by decide)

#print axioms split_12_2_10_1
end PacketRanks

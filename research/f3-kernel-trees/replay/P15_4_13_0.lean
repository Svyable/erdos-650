import PacketMirror
import P15_2_11_0.All

open PacketSixteen

theorem P15_4_13_0.closed (x : ℕ → ℤ) (S : Family)
    (hm : Model x 15 4 13 false S) (hs : Search 15 4 13 false 16 S) : False :=
  refuteLooseMirror (n := 15) (L := 4) (H := 13) (T := 16)
    (fun _ _ dm ds => P15_2_11_0.closed dm ds) x S hm hs

#print axioms P15_4_13_0.closed

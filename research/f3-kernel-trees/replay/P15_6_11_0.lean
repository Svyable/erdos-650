import PacketMirror
import P15_4_9_0.All

open PacketSixteen

theorem P15_6_11_0.closed (x : ℕ → ℤ) (S : Family)
    (hm : Model x 15 6 11 false S) (hs : Search 15 6 11 false 16 S) : False :=
  refuteLooseMirror (n := 15) (L := 6) (H := 11) (T := 16)
    (fun _ _ dm ds => P15_4_9_0.closed dm ds) x S hm hs

#print axioms P15_6_11_0.closed

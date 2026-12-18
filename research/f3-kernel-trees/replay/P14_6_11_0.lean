import PacketMirror
import P14_3_8_0.All

open PacketSixteen

theorem P14_6_11_0.closed (x : ℕ → ℤ) (S : Family)
    (hm : Model x 14 6 11 false S) (hs : Search 14 6 11 false 15 S) : False :=
  refuteLooseMirror (n := 14) (L := 6) (H := 11) (T := 15)
    (fun _ _ dm ds => P14_3_8_0.closed dm ds) x S hm hs

#print axioms P14_6_11_0.closed

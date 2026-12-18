import PacketMirror
import P15_5_9_0.All
namespace P15_6_10_0
open PacketSixteen
theorem closed (x : ℕ → ℤ) (S : Family) (h : Model x 15 6 10 false S)
    (hs : Search 15 6 10 false 16 S) : False :=
  refuteLooseMirror (fun _ _ hd sd => P15_5_9_0.closed hd sd) x S h hs
end P15_6_10_0
#print axioms P15_6_10_0.closed

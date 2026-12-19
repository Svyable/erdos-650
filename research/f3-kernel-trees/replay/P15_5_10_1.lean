import StrictReflect
import P15_6_11_1.All

open PacketSixteen WindowBudget

theorem P15_5_10_1.closed_ranked (k : ℤ) (D A : Marks) (x : ℕ → ℤ)
    (h : Ranked k D A x 15 5 10 true) (sz : D.card = 15) : False :=
  h.closeViaStrictMirror (by decide) sz (fun _ _ hm hs => P15_6_11_1.closed hm hs)

#print axioms P15_5_10_1.closed_ranked

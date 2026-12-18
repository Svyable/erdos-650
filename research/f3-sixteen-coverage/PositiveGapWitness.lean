/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Lean

set_option autoImplicit false

namespace PacketSixteen

/-- A positivity refutation extracted from a fourteen-mark packet.
It needs neither the window frame nor distinctness of the selected steps. -/
theorem positiveGapWitness (x : Nat → Int)
    (g9 : x 9 < x 10) (g11 : x 11 < x 12)
    (e1 : (x 8 - x 2) - (x 12 - x 8) = 0)
    (e2 : (x 7 - x 2) - (x 11 - x 7) = 0)
    (e3 : (x 5 - x 2) - (x 8 - x 5) = 0)
    (e4 : (x 8 - x 5) - (x 9 - x 8) = 0)
    (e5 : (x 7 - x 1) - (x 12 - x 7) = 0)
    (e6 : (x 4 - x 1) - (x 7 - x 4) = 0)
    (e7 : (x 7 - x 4) - (x 10 - x 7) = 0) :
    False := by
  have cert : 4 * (x 10 - x 9) + (x 12 - x 11) = 0 := by omega
  omega

end PacketSixteen

#print axioms PacketSixteen.positiveGapWitness

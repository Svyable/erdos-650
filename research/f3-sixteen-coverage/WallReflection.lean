/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Lean

set_option autoImplicit false

namespace PacketSixteen

/-- Reflecting a weak-left strict-right crossing reverses which endpoint
owns a wall. An edge starting at the wall must advance by one step after
reflection. -/
theorem reflectCrossing (C w l a : Int)
    (hl : l ≤ w) (hr : w < l + a) :
    let r := C - (l + a) + if l = w then a else 0
    r ≤ C - w ∧ C - w < r + a := by
  by_cases he : l = w
  · simp only [if_pos he]; omega
  · simp only [if_neg he]; omega

/-- When the old left mark lies on a wall, the reflected right mark is
the reflection of the old predecessor. For the walls N and 2N it is
an interior offset whenever the step is strictly smaller than N. -/
theorem wallPredecessor (N w a : Int)
    (hN : 0 < N) (ha : 0 < a) (hs : a < N)
    (hw : w = N ∨ w = 2 * N) :
    0 < w - a ∧ w - a < 3 * N := by
  rcases hw with h | h <;> omega

/-- The signed offset in the reflected middle span comes from both
wall corrections, not from negating the original span. -/
theorem reflectMiddleSpan (C first last a : Int) (leftWall rightWall : Bool) :
    (C - first + (if leftWall then a else 0)) -
      (C - last + (if rightWall then a else 0)) =
      last - first + (if leftWall then a else 0) -
        (if rightWall then a else 0) := by omega

end PacketSixteen

#print axioms PacketSixteen.reflectCrossing
#print axioms PacketSixteen.wallPredecessor
#print axioms PacketSixteen.reflectMiddleSpan

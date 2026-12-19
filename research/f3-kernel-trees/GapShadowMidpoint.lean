/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import PacketClosure

set_option autoImplicit false

namespace PacketSixteen

/-- Two selected triples centered at the same rank force equality of the
crossed step lengths. No window-frame inequalities enter the argument. -/
theorem commonMidpoint_crossedSteps {x : ℕ → ℤ} {a b : Block}
    (ha : RowEquations x a) (hb : RowEquations x b) (center : a.u = b.u) :
    x b.t - x a.i = x a.t - x b.i := by
  obtain ⟨_, ha₁, ha₂, _, _⟩ := ha
  obtain ⟨_, hb₁, hb₂, _, _⟩ := hb
  rw [center] at ha₁ ha₂
  omega

/-- Reuse the common-midpoint shape in any full packet containing the two
midpoint rows and the two distinct crossed-step rows. -/
theorem Model.reject_commonMidpoint {x : ℕ → ℤ} {n L H : ℕ} {s : Bool} {S : Family}
    (h : Model x n L H s S) {a b d e : Block}
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (center : a.u = b.u)
    (di : d.i = a.i) (du : d.u = b.t) (ei : e.i = b.i) (eu : e.u = a.t)
    (different : d ≠ e) : False := by
  obtain ⟨ka, hka⟩ := h.blocks a ha
  obtain ⟨kb, hkb⟩ := h.blocks b hb
  apply different
  apply h.unique d hd e he
  rw [di, du, ei, eu]
  exact commonMidpoint_crossedSteps ⟨ka, hka.ap⟩ ⟨kb, hkb.ap⟩ center

end PacketSixteen

#print axioms PacketSixteen.commonMidpoint_crossedSteps
#print axioms PacketSixteen.Model.reject_commonMidpoint

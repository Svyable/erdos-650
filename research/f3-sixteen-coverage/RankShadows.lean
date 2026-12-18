/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import PacketClosure

set_option autoImplicit false

namespace PacketSixteen

/-- A finite contradiction uses the order of its ranks, not the gaps between them. -/
def Block.reindex (f : ℕ → ℕ) (b : Block) : Block :=
  ⟨f b.i, f b.u, f b.t, f b.s, f b.v, f b.j⟩

/-- Projection of a realized larger packet onto a list of abstract ranks.
The distinctness hypothesis is about step lengths, not just endpoint pairs. -/
def ShadowRealizes (x : ℕ → ℤ) (n : ℕ) (S : Family) : Prop :=
  (∀ i j, i < j → j < n → x i < x j) ∧
  (∀ b ∈ S, RowEquations x b) ∧
  (∀ b ∈ S, ∀ d ∈ S, x b.u - x b.i = x d.u - x d.i → b = d)

theorem Model.shadow {x : ℕ → ℤ} {m n L H : ℕ} {s : Bool} {S T : Family}
    (h : Model x n L H s T) (f : ℕ → ℕ)
    (order : ∀ i j, i < j → j < m → f i < f j)
    (inside : ∀ j, j < m → f j < n)
    (rows : ∀ b ∈ S, b.reindex f ∈ T)
    (injectRows : ∀ b ∈ S, ∀ d ∈ S, b.reindex f = d.reindex f → b = d) :
    ShadowRealizes (x ∘ f) m S := by
  refine ⟨fun i j hij hj => h.frame.increasing _ _ (order i j hij hj) (inside j hj), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha⟩ := h.blocks _ (rows b hb)
    exact ⟨a,ha.ap⟩
  · intro b hb d hd e
    exact injectRows b hb d hd (h.unique _ (rows b hb) _ (rows d hd) e)

/-- Reuse one refutation at any order-preserving embedding, regardless of
the larger packet's split points, number of marks, and unused rows. -/
theorem Model.reject_shadow {x : ℕ → ℤ} {m n L H : ℕ} {s : Bool} {S T : Family}
    (h : Model x n L H s T) (f : ℕ → ℕ)
    (order : ∀ i j, i < j → j < m → f i < f j)
    (inside : ∀ j, j < m → f j < n)
    (rows : ∀ b ∈ S, b.reindex f ∈ T)
    (injectRows : ∀ b ∈ S, ∀ d ∈ S, b.reindex f = d.reindex f → b = d)
    (refute : ∀ y, ShadowRealizes y m S → False) : False :=
  refute _ (h.shadow f order inside rows injectRows)

/-- Reflect both exterior/interior roles and the rank direction. -/
def Block.reflect (f : ℕ → ℕ) (b : Block) : Block :=
  ⟨f b.j, f b.v, f b.s, f b.t, f b.u, f b.i⟩

/-- Reversing the order of the selected ranks and negating the coordinates
preserves the shadow, including distinct step lengths. -/
theorem Model.mirrorShadow {x : ℕ → ℤ} {m n L H : ℕ} {s : Bool} {S T : Family}
    (h : Model x n L H s T) (f : ℕ → ℕ)
    (order : ∀ i j, i < j → j < m → f j < f i)
    (inside : ∀ i, i < m → f i < n)
    (rows : ∀ b ∈ S, b.reflect f ∈ T)
    (injectRows : ∀ b ∈ S, ∀ d ∈ S, b.reflect f = d.reflect f → b = d) :
    ShadowRealizes (fun i => -x (f i)) m S := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    have small := h.frame.increasing _ _ (order i j hi hj) (inside i (hi.trans hj))
    change -x (f i) < -x (f j)
    omega
  · intro b hb
    obtain ⟨a, ha⟩ := h.blocks _ (rows b hb)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ha.ap
    simp only [Block.reflect] at h₁ h₂ h₃ h₄
    refine ⟨a, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega
  · intro b hb d hd e
    apply injectRows b hb d hd
    apply h.unique _ (rows b hb) _ (rows d hd)
    obtain ⟨_, p⟩ := h.blocks _ (rows b hb)
    obtain ⟨_, q⟩ := h.blocks _ (rows d hd)
    have a := p.ap.1
    have b' := p.ap.2.2.2
    have c := q.ap.1
    have d' := q.ap.2.2.2
    simp only [Block.reflect] at a b' c d' ⊢
    dsimp at e
    omega

end PacketSixteen

#print axioms PacketSixteen.Model.shadow
#print axioms PacketSixteen.Model.reject_shadow

#print axioms PacketSixteen.Model.mirrorShadow

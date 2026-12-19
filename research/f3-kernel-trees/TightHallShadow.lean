/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace TightHallShadow

theorem card_lt_of_double_hit
    {E L R : Type*} [DecidableEq L] [DecidableEq R]
    (F : Finset E) (C : Finset (L ⊕ R)) (l : E → L) (r : E → R)
    (hl : (F : Set E).InjOn l) (hr : (F : Set E).InjOn r)
    (covers : ∀ e ∈ F, Sum.inl (l e) ∈ C ∨ Sum.inr (r e) ∈ C)
    {b : E} (hb : b ∈ F) (hbl : Sum.inl (l b) ∈ C) (hbr : Sum.inr (r b) ∈ C) :
    F.card < C.card := by
  let pick (e : E) : L ⊕ R :=
    if Sum.inl (l e) ∈ C then Sum.inl (l e) else Sum.inr (r e)
  have hmap : Set.MapsTo pick (F : Set E) (↑(C.erase (Sum.inr (r b))) : Set (L ⊕ R)) := by
    intro e he
    simp only [Finset.mem_coe] at he ⊢
    unfold pick
    split
    · rename_i u
      exact Finset.mem_erase.mpr ⟨by simp, u⟩
    · rename_i u
      refine Finset.mem_erase.mpr ⟨?_, (covers e he).resolve_left u⟩
      intro v
      have ev : e = b := hr he hb (Sum.inr.inj v)
      exact u (ev ▸ hbl)
  have hinj : (F : Set E).InjOn pick := by
    intro a ha d hd h
    unfold pick at h
    split at h <;> split at h
    · exact hl ha hd (Sum.inl.inj h)
    · cases h
    · cases h
    · exact hr ha hd (Sum.inr.inj h)
  have hcard := Finset.card_le_card_of_injOn pick hmap hinj
  rw [Finset.card_erase_of_mem hbr] at hcard
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨_, hbr⟩
  omega

theorem excludes_of_tight_cover
    {E L R : Type*} [DecidableEq L] [DecidableEq R]
    (F : Finset E) (C : Finset (L ⊕ R)) (l : E → L) (r : E → R)
    (hl : (F : Set E).InjOn l) (hr : (F : Set E).InjOn r)
    (covers : ∀ e ∈ F, Sum.inl (l e) ∈ C ∨ Sum.inr (r e) ∈ C)
    (tight : C.card ≤ F.card)
    {b : E} (hbl : Sum.inl (l b) ∈ C) (hbr : Sum.inr (r b) ∈ C) : b ∉ F := by
  intro hb
  exact (Nat.not_lt_of_ge tight) (card_lt_of_double_hit F C l r hl hr covers hb hbl hbr)

end TightHallShadow

#print axioms TightHallShadow.card_lt_of_double_hit
#print axioms TightHallShadow.excludes_of_tight_cover

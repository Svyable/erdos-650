/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import PacketRanks

set_option autoImplicit false

namespace WindowBudget
open Finset

/-- Both wall hits determine the label up to two choices in a small Hall packet. -/
theorem Data.two_wall_step {k N a : ℤ} {D A : Marks} (h : Data k N D A)
    (ha : a ∈ D) (hm : A.card ≤ 15) (hl : A.card ≤ D.card)
    (left : a ∣ k + N) (right : a ∣ k + 2 * N) :
    2 * a = N ∨ 3 * a = N := by
  have hd : a ∣ N := by
    have q := Int.dvd_sub right left
    rwa [show k + 2*N - (k + N) = N by omega] at q
  have hk : a ∣ k := by
    have q := Int.dvd_sub left hd
    rwa [show k + N - N = k by omega] at q
  obtain ⟨pa, qa⟩ := h.bounds a ha
  have lower := h.step_lower ha hm hl
  have strict : a < N := by
    by_contra! hn
    have eq : a = N := by omega
    subst a
    exact h.active ha hk
  obtain ⟨j, hj⟩ := hd
  rw [Int.mul_comm] at hj
  have lo : 2 ≤ j := by
    by_contra! z
    have := Int.mul_le_mul_of_nonneg_right (show j ≤ 1 by omega) pa.le
    omega
  have hi : j ≤ 3 := by
    by_contra! z
    have := Int.mul_le_mul_of_nonneg_right (show 4 ≤ j by omega) pa.le
    omega
  have ej : j = 2 ∨ j = 3 := by omega
  rcases ej with rfl | rfl
  · exact Or.inl hj.symm
  · exact Or.inr hj.symm

/-- A pair of doubly aligned steps forces eleven specified marks at once. -/
theorem Data.two_wall_grids {k N a b : ℤ} {D A : Marks} (h : Data k N D A)
    (ha : a ∈ D) (hb : b ∈ D) (hm : A.card ≤ 15) (hl : A.card ≤ D.card)
    (hne : a ≠ b) (aL : a ∣ k + N) (aR : a ∣ k + 2*N)
    (bL : b ∣ k + N) (bR : b ∣ k + 2*N) :
    ∃ t : ℤ, 0 < t ∧ N = 6*t ∧
      ∀ i ∈ ({2,3,4,6,8,9,10,12,14,15,16} : Finset ℤ), k+i*t ∈ A := by
  have ea := h.two_wall_step ha hm hl aL aR
  have eb := h.two_wall_step hb hm hl bL bR
  have key (x y : ℤ) (hx : x ∈ D) (hy : y ∈ D)
      (xL : x ∣ k + N) (yL : y ∣ k + N)
      (ex : 2*x = N) (ey : 3*y = N) :
      ∃ t : ℤ, 0 < t ∧ N = 6*t ∧
        ∀ i ∈ ({2,3,4,6,8,9,10,12,14,15,16} : Finset ℤ), k+i*t ∈ A := by
    let t := x-y
    have ht : 0 < t := by have := (h.bounds y hy).1; dsimp [t]; omega
    have et : N = 6*t := by dsimp [t]; omega
    have xt : x = 3*t := by omega
    have yt : y = 2*t := by omega
    have xk : x ∣ k := by
      have d := Int.dvd_sub xL (show x ∣ N from ⟨2, by omega⟩)
      simpa using d
    have yk : y ∣ k := by
      have d := Int.dvd_sub yL (show y ∣ N from ⟨3, by omega⟩)
      simpa using d
    have hitX (i q : ℤ) (hi : 0 < i*t) (hu : i*t < 3*N)
        (eq : i*t = x*q) : k+i*t ∈ A :=
      h.covers x hx _ (Int.dvd_add xk ⟨q,eq⟩) (by omega) (by omega)
    have hitY (i q : ℤ) (hi : 0 < i*t) (hu : i*t < 3*N)
        (eq : i*t = y*q) : k+i*t ∈ A :=
      h.covers y hy _ (Int.dvd_add yk ⟨q,eq⟩) (by omega) (by omega)
    refine ⟨t,ht,et,?_⟩
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hitY 2 1 (by omega) (by omega) (by omega)
    · exact hitX 3 1 (by omega) (by omega) (by omega)
    · exact hitY 4 2 (by omega) (by omega) (by omega)
    · exact hitY 6 3 (by omega) (by omega) (by omega)
    · exact hitY 8 4 (by omega) (by omega) (by omega)
    · exact hitX 9 3 (by omega) (by omega) (by omega)
    · exact hitY 10 5 (by omega) (by omega) (by omega)
    · exact hitY 12 6 (by omega) (by omega) (by omega)
    · exact hitY 14 7 (by omega) (by omega) (by omega)
    · exact hitX 15 5 (by omega) (by omega) (by omega)
    · exact hitY 16 8 (by omega) (by omega) (by omega)
  rcases ea with e | e <;> rcases eb with f | f
  · exact False.elim (hne (by omega))
  · exact key a b ha hb aL bL e f
  · exact key b a hb ha bL aL f e
  · exact False.elim (hne (by omega))

/-- In the doubly aligned case the search has at most four free marks. -/
theorem Data.two_wall_free_budget {k N a b : ℤ} {D A : Marks} (h : Data k N D A)
    (ha : a ∈ D) (hb : b ∈ D) (hm : A.card ≤ 15) (hl : A.card ≤ D.card)
    (hne : a ≠ b) (aL : a ∣ k + N) (aR : a ∣ k + 2*N)
    (bL : b ∣ k + N) (bR : b ∣ k + 2*N) :
    ∃ t : ℤ, 0 < t ∧ N = 6*t ∧
      let G := ({2,3,4,6,8,9,10,12,14,15,16} : Finset ℤ).image (fun i => k+i*t)
      G ⊆ A ∧ (A \ G).card ≤ 4 := by
  obtain ⟨t, ht, eq, hf⟩ := h.two_wall_grids ha hb hm hl hne aL aR bL bR
  refine ⟨t,ht,eq,?_⟩
  let I : Finset ℤ := {2,3,4,6,8,9,10,12,14,15,16}
  let G := I.image (fun i => k+i*t)
  change G ⊆ A ∧ (A \ G).card ≤ 4
  have sub : G ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hf i hi
  have inj : Function.Injective (fun i : ℤ => k+i*t) := by
    intro i j e
    exact Int.eq_of_mul_eq_mul_right ht.ne' (add_left_cancel e)
  have cards : G.card = 11 := by
    rw [show G = I.image (fun i => k+i*t) by rfl, card_image_of_injective _ inj]
    decide
  have remaining := card_sdiff_add_card_eq_card sub
  exact ⟨sub, by omega⟩

end WindowBudget

#print axioms WindowBudget.Data.two_wall_step
#print axioms WindowBudget.Data.two_wall_grids

#print axioms WindowBudget.Data.two_wall_free_budget

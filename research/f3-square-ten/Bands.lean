import Projection
import Optimize

namespace Erdos650Twelve
open Finset ThreeCuts
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The left cut fixes the first point in L and the midpoint in M.
Reflection forces the last point into M ∪ R. The right cut gives the
other asymmetric inequality. -/
theorem band_projection {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) {q : ℕ} (he : E.card=q) (hf : F.card=q) :
    6424*q^6 ≤ (L.card+M.card+R.card)^11 := by
  apply ThreeCuts.optimize
  · let a : E → L := fun e => ⟨e.val.1,(mem_product.mp (h.left_sub e.property)).1⟩
    let c : E → M := fun e => ⟨e.val.2,(mem_product.mp (h.left_sub e.property)).2⟩
    have endpt (e : E) : 2*e.val.2-e.val.1 ∈ M ∪ R := by
      have order := h.LM _ (a e).property _ (c e).property
      rcases mem_union.mp (h.succ _ _ e.property) with hl|hr
      · rcases mem_union.mp hl with hl|hm
        · have := h.LM _ hl _ (c e).property
          dsimp [a,c] at *
          linarith only [order,this]
        exact mem_union_left _ hm
      exact mem_union_right _ hr
    let b : E → ↥(M ∪ R) := fun e => ⟨_,endpt e⟩
    have bound := projection a b c (by intro e; dsimp [a,b,c];ring)
      (by
        intro e t eq
        apply Subtype.ext
        apply h.gap_left _ e.property _ t.property
        dsimp [a,b] at eq
        omega)
    rw [Fintype.card_coe,he] at bound
    exact bound.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (card_union_le M R)) _))
  · let b : F → R := fun e => ⟨e.val.2,(mem_product.mp (h.right_sub e.property)).2⟩
    let c : F → M := fun e => ⟨e.val.1,(mem_product.mp (h.right_sub e.property)).1⟩
    have endpt (e : F) : 2*e.val.1-e.val.2 ∈ L ∪ M := by
      have order := h.MR _ (c e).property _ (b e).property
      rcases mem_union.mp (h.pred _ _ e.property) with hl|hr
      · exact hl
      have := h.MR _ (c e).property _ hr
      dsimp [b,c] at *
      linarith only [order,this]
    let a : F → ↥(L ∪ M) := fun e => ⟨_,endpt e⟩
    have bound := projection a b c (by intro e; dsimp [a,b,c];ring)
      (by
        intro e t eq
        apply Subtype.ext
        apply h.gap_right _ e.property _ t.property
        dsimp [a,b] at eq
        omega)
    rw [Fintype.card_coe,hf] at bound
    exact bound.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (card_union_le L M)) _))

theorem regular_projection {S G : Finset ℤ} {k N : ℤ} (h : Window S G k N) (hn : 0 < N)
    (reg : ∀ a∈S, a<N ∨ ¬ N∣k) : 6424*S.card^6 ≤ G.card^11 := by
  have w := band_projection (actual_geometry h hn reg)
    (cut_card h hn reg _ (Or.inl rfl)) (cut_card h hn reg _ (Or.inr rfl))
  rwa [(cut_partition G k N hn).2] at w

theorem window_projection {S G : Finset ℤ} {k N : ℤ} (h : Window S G k N) :
    6424*(S.card-1)^6 ≤ G.card^11 := by
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have hn : 0 < N := (h.labels a ha).1.trans_le (h.labels a ha).2
    have small : Window (S.erase N) G k N :=
      ⟨fun _ hu => h.labels _ (mem_erase.mp hu).2,h.interior,
        fun _ hu => h.multiples _ (mem_erase.mp hu).2⟩
    have le := regular_projection small hn (by
      intro u hu
      obtain ⟨ne,hm⟩ := mem_erase.mp hu
      exact Or.inl (lt_of_le_of_ne (h.labels u hm).2 ne))
    have loss : S.card-1 ≤ (S.erase N).card := by
      by_cases hN : N ∈ S
      · rw [card_erase_of_mem hN]
      rw [erase_eq_of_notMem hN]
      omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left loss _)).trans le
  simp [not_nonempty_iff_eq_empty.mp hs]

end Erdos650Twelve
#print axioms Erdos650Twelve.band_projection
#print axioms Erdos650Twelve.regular_projection
#print axioms Erdos650Twelve.window_projection

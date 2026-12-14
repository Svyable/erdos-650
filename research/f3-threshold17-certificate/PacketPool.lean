import PacketSearchCert
import Mathlib.Data.Finset.Range
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
namespace PacketRanks
open Finset

/-- Every search family injects into both cut grids. This filter works even if the
long middle packet has distinct second and penultimate middle ranks. -/
theorem Search.cellCaps {n L H T : ℕ} {s : Bool} {S : Family}
    (h : Search n L H s T S) :
    T ≤ L * (H - L - (if s then 1 else 0)) ∧ T ≤ (H - L) * (n - H) := by
  have li : Set.InjOn (fun b : Block => (b.i,b.u)) S := by
    intro a ha b hb e
    exact h.uniqueL a ha b hb (congrArg Prod.fst e) (congrArg Prod.snd e)
  have ri : Set.InjOn (fun b : Block => (b.v,b.j)) S := by
    intro a ha b hb e
    exact h.uniqueR a ha b hb (congrArg Prod.fst e) (congrArg Prod.snd e)
  have lp : S.image (fun b => (b.i,b.u)) ⊆
      (range L) ×ˢ (Ico L (H - (if s then 1 else 0))) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have ⟨i,u,uv,v,_,_,align,_⟩ := h.shape b hb
    apply mem_product.mpr
    refine ⟨mem_range.mpr i,mem_Ico.mpr ⟨u,?_⟩⟩
    cases s <;> simp_all <;> omega
  have rp : S.image (fun b => (b.v,b.j)) ⊆ (Ico L H) ×ˢ (Ico H n) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have ⟨_,u,uv,v,j,jn,_,_⟩ := h.shape b hb
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨u.trans uv,v⟩,mem_Ico.mpr ⟨j,jn⟩⟩
  have hl := card_le_card lp
  have hr := card_le_card rp
  rw [card_image_of_injOn li, h.count, card_product, card_range, Nat.card_Ico] at hl
  rw [card_image_of_injOn ri, h.count, card_product, Nat.card_Ico, Nat.card_Ico] at hr
  rw [Nat.sub_sub, Nat.add_comm, ← Nat.sub_sub] at hl
  exact ⟨hl,hr⟩


/-- The sixteen-label problem needs a genuine fourth-middle branch, but need
not consider five middle multiples after the aligned exceptional deletion. -/
theorem middle_at_most_four {k N a : ℤ} {D A : WindowBudget.Marks}
    (h : WindowBudget.Data k N D A) (ha : a ∈ D) (small : A.card ≤ 15)
    (many : A.card ≤ D.card) :
    (WindowBudget.part a (WindowBudget.bandM k N A)).card ≤ 4 := by
  by_contra! bad
  have z := h.budget ha 4 (by omega)
  have cap : ∀ m t : Fin 16, m.val+t.val ≤ 15 →
      m.val*t.val < 32+2*(m.val+t.val) := by decide
  have bc := WindowBudget.band_count k N A
  have zz := cap ⟨(WindowBudget.bandM k N A).card,by omega⟩
    ⟨(WindowBudget.bandL k N A).card+(WindowBudget.bandR k N A).card,by omega⟩
    (by dsimp; omega)
  dsimp at zz
  omega


/-- Tiny certificate acceptance control, exercising both branches. -/
theorem split_control (b : Block) : Refute 3 3 ∅ {b} := by
  apply Refute.split b (by simp) (V := ∅)
  · simp
  · apply Refute.color (c := 1) (fun _ => 0)
    · simp
    · simp
  · apply Refute.color (c := 1) (fun _ => 0)
    · simp
    · simp

end PacketRanks
#print axioms PacketRanks.Search.cellCaps

#print axioms PacketRanks.middle_at_most_four

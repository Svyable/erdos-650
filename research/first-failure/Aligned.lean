import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
open Finset
namespace FirstFailure
-- In an aligned window the top middle column can only contain the unit edge.
-- Each other edge from the boundary row reflects to a strict left mark.
theorem aligned_capacity (N : ℤ) (L M : Finset ℤ) (E : Finset (ℤ × ℤ))
    (hl : N ∈ L) (hm : 2*N ∈ M)
    (bands : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ M ∧ e.1 ≤ N ∧ N < e.2 ∧ e.2 ≤ 2*N ∧ e.2-e.1 ≤ N)
    (pred : ∀ e ∈ E, 0 < 2*e.1-e.2 → 2*e.1-e.2 ∈ L) :
    E.card ≤ (L.card-1)*(M.card-1) + min (L.card-1) (M.card-1) + 1 := by
  let A := L.erase N
  let B := M.erase (2*N)
  let D := B.filter (fun y => 2*N-y ∈ A)
  have small : D.card ≤ min A.card B.card := by
    apply le_min
    · apply card_le_card_of_injOn (fun y => 2*N-y)
      · intro y hy
        exact (mem_filter.mp hy).2
      · intro y _ z _ h
        dsimp at h
        omega
    · exact card_le_card (filter_subset _ _)
  have sub : E ⊆ insert (N,2*N) ((A ×ˢ B) ∪ D.image (fun y => (N,y))) := by
    rintro ⟨x,y⟩ he
    obtain ⟨a,b,c,d,f,g⟩ := bands _ he
    dsimp at *
    by_cases hy : y = 2*N
    · exact mem_insert.mpr (.inl (Prod.ext (by dsimp; omega) hy))
    have yb : y ∈ B := mem_erase.mpr ⟨hy,b⟩
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    by_cases hx : x = N
    · subst x
      right
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨yb, mem_erase.mpr ⟨by omega, ?_⟩⟩, rfl⟩
      exact pred _ he (by dsimp; omega)
    · exact .inl (mem_product.mpr ⟨mem_erase.mpr ⟨hx,a⟩,yb⟩)
  have h := (card_le_card sub).trans (card_insert_le _ _)
  have u := card_union_le (A ×ˢ B) (D.image (fun y => (N,y)))
  have i : (D.image (fun y => (N,y))).card ≤ D.card := card_image_le
  rw [card_product] at u
  rw [← card_erase_of_mem hl, ← card_erase_of_mem hm]
  change E.card ≤ A.card*B.card + min A.card B.card + 1
  omega
#print axioms aligned_capacity
end FirstFailure

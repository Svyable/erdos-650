import F3Book.Fiber456Sharp
import F3Book.Fiber456

/-! Transport the sharp separated-cell bound (#187) through the exact
center-triple extraction of #186. The only exceptional center-single case is
the aligned endpoint pair, which is explicitly excluded by CenterSingle. -/
namespace F3Book
open Finset

/-- At most thirteen nonaligned center-single rows in an actual open 3N
window with exact band inventory (4,5,6), even with other rows present. -/
theorem window_456_at_most13 {x : ℝ} {N : ℕ} {S M U : Finset ℕ}
    (W : Window x N S M) (b : ℕ → ℕ) (sub : U ⊆ S)
    (single : ∀ d ∈ U, CenterSingle x N d (b d))
    (hl : (leftBand x N M).card = 4)
    (hm : (midBand x N M).card = 5)
    (hr : (rightBand x N M).card = 6) : U.card ≤ 13 := by
  have tri := fun d (hd : d ∈ U) => window_center_triple W (sub hd) (single d hd)
  have injf : Set.InjOn (fun d => (b d-d,b d+d)) U := by
    intro d1 hd1 d2 hd2 e
    have h1 := (tri d1 (mem_coe.mp hd1)).1
    have h2 := (tri d2 (mem_coe.mp hd2)).1
    simp only [Prod.mk.injEq] at e
    omega
  have midcard : ((midBand x N M).image fun z => 2*z).card = 5 := by
    rw [card_image_of_injective _ (show Function.Injective (fun z : ℕ => 2*z) by
      intro a b h
      dsimp only at h
      omega),hm]
  rw [← card_image_of_injOn injf]
  apply Sharp456.fiber_456_at_most13 (L := leftBand x N M) (R := rightBand x N M)
      (T := (midBand x N M).image fun z => 2*z)
      (E := U.image fun d => (b d-d,b d+d))
  · intro e hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(tri d hd).2.1,(tri d hd).2.2.2⟩
  · intro a ha c hc
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hc).2
    have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : (a : ℝ) < c := by linarith
    exact Nat.cast_lt.mp this
  · intro e hz e' hz' h
    obtain ⟨d1,hd1,rfl⟩ := mem_image.mp hz
    obtain ⟨d2,hd2,rfl⟩ := mem_image.mp hz'
    have h1 := (tri d1 hd1).1
    have h2 := (tri d2 hd2).1
    dsimp only at h
    rw [show d1 = d2 by omega]
  · intro e hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    have hb := (tri d hd).1
    exact mem_image.mpr ⟨b d,(tri d hd).2.2.1,by dsimp only; omega⟩
  · exact hl
  · exact midcard
  · exact hr


/-- In a sixteen-row inventory, at least three rows lie outside every
specified set of center-single rows. In particular fourteen such rows
plus two mixed rows cannot occur. -/
theorem window_456_exception_budget {x : ℝ} {N : ℕ} {S M U : Finset ℕ}
    (W : Window x N S M) (b : ℕ → ℕ) (sub : U ⊆ S)
    (single : ∀ d ∈ U, CenterSingle x N d (b d))
    (hl : (leftBand x N M).card = 4)
    (hm : (midBand x N M).card = 5)
    (hr : (rightBand x N M).card = 6)
    (hs : 16 ≤ S.card) : 3 ≤ (S \ U).card := by
  have cap := window_456_at_most13 W b sub single hl hm hr
  have hc := card_sdiff_add_card_eq_card sub
  omega

/-- No externally supplied center choices are required for the exception
budget. The counted exceptions have no CenterSingle witness. -/
theorem window_456_at_least_three_exceptions {x : ℝ} {N : ℕ} {S M : Finset ℕ}
    (W : Window x N S M)
    (hl : (leftBand x N M).card = 4)
    (hm : (midBand x N M).card = 5)
    (hr : (rightBand x N M).card = 6)
    (hs : 16 ≤ S.card) :
    3 ≤ (@Finset.filter ℕ (fun d => ¬ ∃ b, CenterSingle x N d b)
      (fun _ => Classical.propDecidable _) S).card := by
  classical
  let U := S.filter fun d => ∃ b, CenterSingle x N d b
  let b : ℕ → ℕ := fun d =>
    if h : ∃ z, CenterSingle x N d z then Classical.choose h else 0
  have sub : U ⊆ S := filter_subset _ _
  have single : ∀ d ∈ U, CenterSingle x N d (b d) := by
    intro d hd
    have h := (mem_filter.mp hd).2
    simpa only [b, dif_pos h] using Classical.choose_spec h
  have h := window_456_exception_budget W b sub single hl hm hr hs
  have eq : S \ U = @Finset.filter ℕ (fun d => ¬ ∃ b, CenterSingle x N d b)
      (fun _ => Classical.propDecidable _) S := by
    ext d
    simp only [U, mem_sdiff, mem_filter]
    tauto
  rw [eq] at h
  exact h

#print axioms window_456_at_most13
#print axioms window_456_exception_budget
#print axioms window_456_at_least_three_exceptions
end F3Book

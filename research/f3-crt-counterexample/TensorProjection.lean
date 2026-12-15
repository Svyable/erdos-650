import ProjectionExponent

/-!
# Three projections of a finite set of words

Choose an integer linear form that separates just the difference words.
The three projected word sets may shrink under that form, which is enough
for the scalar projection bound to apply with constant one.
-/

set_option autoImplicit false
namespace Erdos650Three
open Real Finset

/-- Signed positional encoding. At each step the width of the first
coordinate determines the radix, with no restriction on the other coordinates. -/
private theorem separate_words {n : ℕ} (V : Finset (Fin n → ℤ)) (hV : V.Nonempty) :
    ∃ L : (Fin n → ℤ) →+ ℤ, Set.InjOn L ↑V := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    intro u _ v _ _
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    let tail (v : Fin (n+1) → ℤ) (i : Fin n) := v i.succ
    obtain ⟨L, hL⟩ := ih (V.image tail) (hV.image tail)
    let H := V.image (fun v => v 0)
    have hn : H.Nonempty := hV.image _
    let B := H.max' hn - H.min' hn + 1
    have bounds (v : Fin (n+1) → ℤ) (hv : v ∈ V) :
        H.min' hn ≤ v 0 ∧ v 0 ≤ H.max' hn := by
      have h : v 0 ∈ H := mem_image.mpr ⟨v,hv,rfl⟩
      exact ⟨min'_le _ _ h, le_max' _ _ h⟩
    let F : (Fin (n+1) → ℤ) →+ ℤ :=
      { toFun := fun v => v 0 + B * L (tail v)
        map_zero' := by change (0:ℤ) + B * L 0 = 0; simp
        map_add' := by
          intro u v
          change u 0 + v 0 + B * L (tail u + tail v) = _
          rw [map_add, mul_add]
          ring }
    have mono (u v : Fin (n+1) → ℤ) (hu : u ∈ V) (hv : v ∈ V)
        (h : L (tail u) < L (tail v)) : F u < F v := by
      obtain ⟨hu₁,hu₂⟩ := bounds u hu
      obtain ⟨hv₁,hv₂⟩ := bounds v hv
      have hB : 0 ≤ B := by unfold B; omega
      have step := mul_le_mul_of_nonneg_left (show L (tail u) + 1 ≤ L (tail v) by omega) hB
      rw [mul_add, mul_one] at step
      change u 0 + B * L (tail u) < v 0 + B * L (tail v)
      have hwidth : u 0 < v 0 + B := by unfold B; omega
      omega
    refine ⟨F, ?_⟩
    intro u hu v hv huv
    have heq : L (tail u) = L (tail v) := by
      rcases lt_trichotomy (L (tail u)) (L (tail v)) with h|h|h
      · exact ((mono u v hu hv h).ne huv).elim
      · exact h
      · exact ((mono v u hv hu h).ne huv.symm).elim
    have ht := hL (mem_image.mpr ⟨u,hu,rfl⟩) (mem_image.mpr ⟨v,hv,rfl⟩) heq
    change u 0 + B * L (tail u) = v 0 + B * L (tail v) at huv
    rw [heq] at huv
    exact funext fun i => Fin.cases (motive := fun j => u j = v j)
      (add_right_cancel huv) (fun j => congrFun ht j) i

private theorem log_max_le (a b : ℕ) : log (max a b : ℕ) ≤ max (log a) (log b) := by
  rcases max_choice a b with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

/-- At any word length, the full set of distinct differences forces one
of the three coordinate projections to have the required logarithmic size. -/
theorem tensor_projection {α : Type} [DecidableEq α] {n : ℕ}
    (x y : α → ℤ) (hinj : Function.Injective (fun a => x a - y a))
    (T : Finset (Fin n → α)) (hne : T.Nonempty) :
    kitExponent * log T.card ≤
      max (max (log (T.image (fun w i => x (w i))).card)
               (log (T.image (fun w i => y (w i))).card))
        (log (T.image (fun w i => x (w i) + y (w i))).card) := by
  let X (w : Fin n → α) (i : Fin n) := x (w i)
  let Y (w : Fin n → α) (i : Fin n) := y (w i)
  let S (w : Fin n → α) := X w + Y w
  let D (w : Fin n → α) := X w - Y w
  obtain ⟨L, hL⟩ := separate_words (T.image D) (hne.image D)
  let G := T.image (fun w => (L (X w), L (Y w)))
  have hd : (differences G).card = T.card := by
    unfold differences G
    rw [image_image]
    apply card_image_of_injOn
    intro u hu v hv huv
    change L (X u) - L (Y u) = L (X v) - L (Y v) at huv
    rw [← map_sub, ← map_sub] at huv
    have h : D u = D v := hL (mem_image.mpr ⟨u,hu,rfl⟩) (mem_image.mpr ⟨v,hv,rfl⟩) huv
    exact funext fun i => hinj (congrFun h i)
  let r := max (max (T.image X).card (T.image Y).card) (T.image S).card
  have lim (f : (Fin n → α) → Fin n → ℤ) :
      (T.image (fun w => L (f w))).card ≤ (T.image f).card := by
    rw [show (fun w => L (f w)) = L ∘ f from rfl, ← image_image]
    exact card_image_le
  suffices kitExponent * log T.card ≤ log r by
    exact this.trans ((log_max_le _ _).trans (max_le_max (log_max_le _ _) le_rfl))
  by_cases ht : 2 ≤ T.card
  · have h := optimal_projection G r (by omega)
    have hx : (G.image Prod.fst).card ≤ r := by
      unfold G
      rw [image_image]
      exact (lim X).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hy : (G.image Prod.snd).card ≤ r := by
      unfold G
      rw [image_image]
      exact (lim Y).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hs : (G.image (fun z => z.1 + z.2)).card ≤ r := by
      unfold G
      rw [image_image]
      simp only [Function.comp_def, ← map_add]
      exact (lim S).trans (le_max_right _ _)
    have hb := h hx hy hs
    rw [hd] at hb
    exact (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < T.card by omega)))).mp hb
  · have hT := card_pos.mpr hne
    have hr : 1 ≤ r := (card_pos.mpr (hne.image S)).trans_le (le_max_right _ _)
    rw [show T.card = 1 by omega, Nat.cast_one, log_one, mul_zero]
    exact log_nonneg (by exact_mod_cast hr)

end Erdos650Three

#print axioms Erdos650Three.tensor_projection

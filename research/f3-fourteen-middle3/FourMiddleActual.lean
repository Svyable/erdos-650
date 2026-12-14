import WindowBudget

/-!
An actual-window bridge at the unresolved sixteen-label symmetric profile.
Unlike the numeric-only lemma, the hypotheses are the literal finite
multiple-window Data, cuts, bands and labels of PacketRanks.
No assumption about existence of a Hall deficit or an SMT certificate.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Erdos650FourMiddleActual
open WindowBudget Finset

variable {k N a : ℤ} {D A : Marks}

/-- For a genuine 16-active-label three-band window with exactly five
marks in each band, any label having four middle multiples must have
exactly three left and three right multiples. The two missing-cell
inequalities are then equalities, i.e. there is zero extra slack.

This theorem does NOT assert such a deficient window exists, nor exclude
it. It is a necessary equality case of the actual-window budget. -/
theorem symmetric_555_window
    (h : Data k N D A) (ha : a ∈ D)
    (hd : D.card = 16)
    (hl : (bandL k N A).card = 5)
    (hm : (bandM k N A).card = 5)
    (hr : (bandR k N A).card = 5)
    (hy : 4 ≤ (part a (bandM k N A)).card) :
    (part a (bandL k N A)).card = 3 ∧
    (part a (bandM k N A)).card = 4 ∧
    (part a (bandR k N A)).card = 3 := by
  have hne : (part a (bandM k N A)).Nonempty :=
    card_pos.mp (by omega)
  obtain ⟨⟨c,hc⟩,⟨d,hd'⟩⟩ := h.cuts
  obtain ⟨hleftCount,hrightCount,hleftCut,_,hrightCut⟩ :=
    budgets (h.window ha) c d hne
  dsimp only at hleftCount hrightCount hleftCut hrightCut
  have hleft :
      (part a (bandL k N A)).card *
        (part a (bandM k N A)).card + 16 ≤
      25 + (part a (bandL k N A)).card := by
    simpa [hc, hd, hl, hm] using hleftCut
  have hright :
      (part a (bandM k N A)).card *
        (part a (bandR k N A)).card + 16 ≤
      25 + (part a (bandL k N A)).card := by
    simpa [hd', hd, hm, hr, hl] using hrightCut
  have boundLeft :
      4 * (part a (bandL k N A)).card ≤
      (part a (bandL k N A)).card * (part a (bandM k N A)).card := by
    calc
      4 * (part a (bandL k N A)).card =
        (part a (bandL k N A)).card * 4 := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hy
  have boundRight :
      4 * (part a (bandR k N A)).card ≤
      (part a (bandM k N A)).card * (part a (bandR k N A)).card :=
    Nat.mul_le_mul_right _ hy
  omega

/-- In the same real arithmetic window both cut inequalities are
necessarily tight. This exposes the precise missing-cell equality
condition for the next packet-closure attack. -/
theorem symmetric_555_cut_saturation
    (h : Data k N D A) (ha : a ∈ D)
    (hd : D.card = 16)
    (hl : (bandL k N A).card = 5)
    (hm : (bandM k N A).card = 5)
    (hr : (bandR k N A).card = 5)
    (hy : 4 ≤ (part a (bandM k N A)).card) :
    (part a (bandL k N A)).card *
        (part a (bandM k N A)).card + D.card =
      (bandL k N A).card * (bandM k N A).card +
        (part a (bandL k N A)).card ∧
    (part a (bandM k N A)).card *
        (part a (bandR k N A)).card + D.card =
      (bandM k N A).card * (bandR k N A).card +
        (part a (bandL k N A)).card := by
  obtain ⟨hleft,hmiddle,hright⟩ :=
    symmetric_555_window h ha hd hl hm hr hy
  simp [hleft, hmiddle, hright, hd, hl, hm, hr]

end Erdos650FourMiddleActual

#print axioms Erdos650FourMiddleActual.symmetric_555_window
#print axioms Erdos650FourMiddleActual.symmetric_555_cut_saturation

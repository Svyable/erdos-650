import Lean

namespace F3Book.SevenSeam

def inBand (n a : Int) : Prop :=
  (3 * n ≤ 4 * a ∧ a ≤ n) ∨ (3 * n ≤ -4 * a ∧ -a ≤ n)

-- Three ways of attaching one exterior mark cannot all give valid steps.
theorem not_three_attachments (n a b : Int) (hn : 0 < n)
    (ha : inBand n a) (hb : inBand n b) :
    ¬ inBand n (2 * (a - b)) := by
  unfold inBand at *
  intro hc
  rcases ha with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩ <;>
    rcases hb with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩ <;>
    rcases hc with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩ <;> omega

-- The two-exterior case allows an additional pair of labels.
theorem no_deficient_seven_seam (q t : Nat) (ht : t ≤ 2)
    (hdef : 13 + t < q) (hq : q ≤ 9 + 2 * t + (if t = 2 then 2 else 0)) :
    False := by
  by_cases heq : t = 2 <;> simp [heq] at hq <;> omega

end F3Book.SevenSeam

#print axioms F3Book.SevenSeam.not_three_attachments
#print axioms F3Book.SevenSeam.no_deficient_seven_seam

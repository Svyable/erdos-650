import Lean

namespace F3Book.TenAnchor

/-- The saturated five-off ledger needs all five slots and every pair. -/
theorem no_deficiency (q off slots blocked : Nat)
    (hq : q ≤ 16) (hmarks : 10 + off < q) (hslots : slots ≤ 5)
    (hcharge : q + blocked ≤ slots + off * (off - 1) / 2 + 1)
    (hvoid : slots = 5 → 1 ≤ blocked) : False := by
  have hcases : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 := by
    omega
  rcases hcases with h | h | h | h | h | h <;> subst off
  all_goals simp at hcharge
  all_goals omega

end F3Book.TenAnchor

#print axioms F3Book.TenAnchor.no_deficiency

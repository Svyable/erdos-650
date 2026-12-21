namespace Erdos650MirrorRigidity

/-!
# Mirror-symmetric rigidity of two exterior marks in a triple-covered row

Pure core Lean 4 (no Mathlib) formalization tightening §4 of
`research/f3-book-anchor/README.md` (PR #145):

Suppose a row has `h` hits indexed `0, 1, ..., h - 1`, two distinct exterior
marks sit at positions `a < b < h`, and every three consecutive hits
`{i, i + 1, i + 2}` contain at least one of `a`, `b`:

1. `two_mark_positions_rigid`: `a ≤ 2`, `b - a ≤ 3`, and `h ≤ b + 3`.
   In particular, the exterior-mark separation `y₂ - y₁ = j * d` satisfies
   `j ≤ 3` — ruling out `j ∈ {4, 5, 6, 7, 8, 9}` immediately.
2. `eight_hit_unique_placement`: when `h = 8`, the placement is *uniquely*
   `a = 2 ∧ b = 5` (mirror-symmetric around the midpoint, forcing `y₂ - y₁ = 3d`).
3. `seven_hit_gap_in_two_three`: when `h = 7`, `b - a = 2 ∨ b - a = 3`
   (forcing `y₂ - y₁ ∈ {2d, 3d}`), and `(a, b) ∈ {(1, 4), (2, 4), (2, 5)}`.
4. `six_hit_gap_le_three`: when `h = 6`, `1 ≤ b - a ∧ b - a ≤ 3`.
-/

/-- If `a < b < h` and every three consecutive hits in `[0, h)` contain `a` or `b`,
then `a ≤ 2`, `b - a ≤ 3`, and `h ≤ b + 3`. -/
theorem two_mark_positions_rigid {h a b : Nat}
    (hab : a < b) (hbh : b < h)
    (hcov : ∀ i, i + 2 < h →
      (a = i ∨ a = i + 1 ∨ a = i + 2) ∨ (b = i ∨ b = i + 1 ∨ b = i + 2)) :
    a ≤ 2 ∧ b - a ≤ 3 ∧ h ≤ b + 3 := by
  have ha : a ≤ 2 := by
    by_cases hh : 3 ≤ h
    · have := hcov 0 (by omega); omega
    · omega
  have hba : b - a ≤ 3 := by
    by_cases hg : a + 4 ≤ b
    · have := hcov (a + 1) (by omega); omega
    · omega
  have hb : h ≤ b + 3 := by
    by_cases ht : b + 4 ≤ h
    · have := hcov (b + 1) (by omega); omega
    · omega
  exact ⟨ha, hba, hb⟩

/-- At `h = 8`, the only valid two-exterior-mark placement is the mirror-symmetric
pair `(a, b) = (2, 5)`, forcing `y₂ - y₁ = 3d`. -/
theorem eight_hit_unique_placement {a b : Nat}
    (hab : a < b) (hbh : b < 8)
    (hcov : ∀ i, i + 2 < 8 →
      (a = i ∨ a = i + 1 ∨ a = i + 2) ∨ (b = i ∨ b = i + 1 ∨ b = i + 2)) :
    a = 2 ∧ b = 5 := by
  have ⟨ha, hba, hb⟩ := two_mark_positions_rigid hab hbh hcov
  omega

/-- At `h = 7`, only three placements survive: `(1, 4)`, `(2, 4)`, `(2, 5)`;
in every case `b - a ∈ {2, 3}`. -/
theorem seven_hit_placements {a b : Nat}
    (hab : a < b) (hbh : b < 7)
    (hcov : ∀ i, i + 2 < 7 →
      (a = i ∨ a = i + 1 ∨ a = i + 2) ∨ (b = i ∨ b = i + 1 ∨ b = i + 2)) :
    (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 5) := by
  have ⟨ha, hba, hb⟩ := two_mark_positions_rigid hab hbh hcov
  omega

theorem seven_hit_gap_in_two_three {a b : Nat}
    (hab : a < b) (hbh : b < 7)
    (hcov : ∀ i, i + 2 < 7 →
      (a = i ∨ a = i + 1 ∨ a = i + 2) ∨ (b = i ∨ b = i + 1 ∨ b = i + 2)) :
    b - a = 2 ∨ b - a = 3 := by
  rcases seven_hit_placements hab hbh hcov with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- At `h = 6`, the exterior-mark gap satisfies `1 ≤ b - a ≤ 3`. -/
theorem six_hit_gap_le_three {a b : Nat}
    (hab : a < b) (hbh : b < 6)
    (hcov : ∀ i, i + 2 < 6 →
      (a = i ∨ a = i + 1 ∨ a = i + 2) ∨ (b = i ∨ b = i + 1 ∨ b = i + 2)) :
    1 ≤ b - a ∧ b - a ≤ 3 := by
  have ⟨_, hba, _⟩ := two_mark_positions_rigid hab hbh hcov
  omega

#print axioms two_mark_positions_rigid
#print axioms eight_hit_unique_placement
#print axioms seven_hit_placements
#print axioms seven_hit_gap_in_two_three
#print axioms six_hit_gap_le_three

end Erdos650MirrorRigidity

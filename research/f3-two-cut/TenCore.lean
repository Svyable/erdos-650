module

public import Lean
set_option warningAsError true
set_option maxHeartbeats 1000000
@[expose] public section

namespace Erdos650Ten

private theorem four_mul_le_square (a b : Nat) :
    4 * (a * b) ≤ (a + b) * (a + b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d a]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d b]
    omega

theorem two_cut_capacity (s l m r : Nat) (hs : 2 ≤ s)
    (hl : s ≤ l * m) (hr : s ≤ m * r + 1) :
    8 * s ≤ (l + m + r) * (l + m + r) := by
  by_cases hm0 : m = 0
  · subst m
    simp only [Nat.mul_zero] at hl
    omega
  by_cases hm1 : m = 1
  · subst m
    simp only [Nat.mul_one, Nat.one_mul] at hl hr
    have hsg : 2 * s ≤ l + 1 + r := by omega
    have hg : 4 ≤ l + 1 + r := by omega
    have hmul := Nat.mul_le_mul_right (l + 1 + r) hg
    omega
  have hm : 2 ≤ m := by omega
  have hl' : s ≤ m * l := by simpa only [Nat.mul_comm l m] using hl
  have hhalf : 2 * s ≤ m * (l + r) := by
    by_cases h : l ≤ r
    · have hmul := Nat.mul_le_mul_left m h
      have hexp : m * (l + r) = m * l + m * r := Nat.mul_add _ _ _
      omega
    · have hlr : r + 1 ≤ l := by omega
      have hmul := Nat.mul_le_mul_left m hlr
      have hexp : m * (r + 1) = m * r + m := by
        simp only [Nat.mul_add, Nat.mul_one]
      have hexp' : m * (l + r) = m * l + m * r := Nat.mul_add _ _ _
      omega
  have hfour := four_mul_le_square m (l + r)
  have hsame : m + (l + r) = l + m + r := by omega
  rw [hsame] at hfour
  omega

/-- Separate two-cut capacities leave just one deficient profile. -/
theorem unique_deficiency (s m l r : Nat)
    (hs : s ≤ 10) (hd : m+l+r < s)
    (hl : s ≤ m*l) (hr : s ≤ m*r+1) :
    s=10 ∧ m=5 ∧ l=2 ∧ r=2 := by
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨
      m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  rcases hm with h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega

def Nine (l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ z : Nat) : Prop :=
  z=l₁ ∨ z=l₂ ∨ z=m₁ ∨ z=m₂ ∨ z=m₃ ∨ z=m₄ ∨ z=m₅ ∨ z=r₁ ∨ z=r₂

/-- Backwards doubling forces a missing intermediate multiple. -/
theorem saturated_impossible (l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ : Nat)
    (h₁ : l₁ < l₂) (h₂ : l₂ < m₁) (h₃ : m₁ < m₂)
    (h₄ : m₂ < m₃) (h₅ : m₃ < m₄) (h₆ : m₄ < m₅)
    (h₇ : m₅ < r₁) (h₈ : r₁ < r₂)
    (htop : r₁ = 2*m₅-l₂)
    (ha : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (2*m₁-l₂))
    (hb : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (2*m₂-l₂))
    (hc : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (2*m₃-l₂))
    (hd : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (2*m₄-l₂))
    (he : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (l₂+3*(m₁-l₂))) : False := by
  have e₄ : 2*m₄-l₂=m₅ := by
    unfold Nine at hd
    omega
  have e₃ : 2*m₃-l₂=m₄ := by
    unfold Nine at hc
    omega
  have e₂ : 2*m₂-l₂=m₃ := by
    unfold Nine at hb
    omega
  have e₁ : 2*m₁-l₂=m₂ := by
    unfold Nine at ha
    omega
  unfold Nine at he
  omega

theorem closure_falsifier :
    Nine 10 11 12 13 15 19 27 43 44 13 ∧
    Nine 10 11 12 13 15 19 27 43 44 15 ∧
    Nine 10 11 12 13 15 19 27 43 44 19 ∧
    Nine 10 11 12 13 15 19 27 43 44 27 ∧
    ¬ Nine 10 11 12 13 15 19 27 43 44 14 := by
  unfold Nine
  decide

theorem pooled_count_falsifier : 2*10 ≤ 4*5+1 ∧
    ¬ (10 ≤ 4*2 ∧ 10 ≤ 4*3+1) := by decide

theorem capacity_boundary : 10 ≤ 5*2 ∧ 10 ≤ 5*2+1 ∧ 5+2+2<10 := by decide

#print axioms two_cut_capacity
#print axioms unique_deficiency
#print axioms saturated_impossible
#print axioms closure_falsifier
#print axioms pooled_count_falsifier
#print axioms capacity_boundary
end Erdos650Ten

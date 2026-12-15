import Lean
set_option warningAsError true

namespace Erdos650FourMiddle

private theorem cap15 (n middle : Nat) (hn : n ≤ 15)
    (hm : middle ≤ n) :
    middle * (n - middle) < 32 + 2 * n := by
  have table : ∀ i : Fin 16, ∀ j : Fin 16,
      j.val ≤ i.val →
        j.val * (i.val - j.val) < 32 + 2 * i.val := by decide
  exact table ⟨n, by omega⟩ ⟨middle, by omega⟩ hm

private theorem cap13 (n middle : Nat) (hn : n ≤ 13)
    (hm : middle ≤ n) :
    middle * (n - middle) < 18 + 2 * n := by
  have table : ∀ i : Fin 14, ∀ j : Fin 14,
      j.val ≤ i.val →
        j.val * (i.val - j.val) < 18 + 2 * i.val := by decide
  exact table ⟨n, by omega⟩ ⟨middle, by omega⟩ hm

/-- For at most fifteen marks, the joint two-cut deficit forbids any
label from occurring five times in the middle band. -/
theorem middle_at_most_four {n l middle r labels s : Nat}
    (hn : n ≤ 15) (hsize : l + middle + r ≤ n)
    (hlabels : n ≤ labels)
    (hbudget : 2 * (s - 1) * (s - 1) + 2 * labels ≤
      middle * (l + r)) : s ≤ 4 := by
  by_cases hs : s ≤ 4
  · exact hs
  have hs4 : 4 ≤ s - 1 := by omega
  have hq : 16 ≤ (s - 1) * (s - 1) := by
    calc
      16 = 4 * 4 := by decide
      _ ≤ (s - 1) * (s - 1) := Nat.mul_le_mul hs4 hs4
  have hm : middle ≤ n := by omega
  have hle : l + r ≤ n - middle := by omega
  have hp := Nat.mul_le_mul_left middle hle
  have hb : 2 * ((s - 1) * (s - 1)) + 2 * labels ≤ middle * (l + r) := by
    simpa only [Nat.mul_assoc] using hbudget
  have bound := cap15 n middle hn hm
  omega

/-- For at most thirteen marks the same proof recovers the sharp
three-middle bound used by the fourteen-label packet reduction. -/
theorem middle_at_most_three {n l middle r labels s : Nat}
    (hn : n ≤ 13) (hsize : l + middle + r ≤ n)
    (hlabels : n ≤ labels)
    (hbudget : 2 * (s - 1) * (s - 1) + 2 * labels ≤
      middle * (l + r)) : s ≤ 3 := by
  by_cases hs : s ≤ 3
  · exact hs
  have hs3 : 3 ≤ s - 1 := by omega
  have hq : 9 ≤ (s - 1) * (s - 1) := by
    calc
      9 = 3 * 3 := by decide
      _ ≤ (s - 1) * (s - 1) := Nat.mul_le_mul hs3 hs3
  have hm : middle ≤ n := by omega
  have hle : l + r ≤ n - middle := by omega
  have hp := Nat.mul_le_mul_left middle hle
  have hb : 2 * ((s - 1) * (s - 1)) + 2 * labels ≤ middle * (l + r) := by
    simpa only [Nat.mul_assoc] using hbudget
  have bound := cap13 n middle hn hm
  omega

/-- At fourteen or fifteen marks, having four middle multiples
already forces the middle-band size into a short numeric menu. -/
theorem four_middle_shapes {n l middle r labels s : Nat}
    (hn : n ≤ 15) (hsize : l + middle + r ≤ n)
    (hlabels : n ≤ labels)
    (hbudget : 2 * (s - 1) * (s - 1) + 2 * labels ≤
      middle * (l + r))
    (hs : 4 ≤ s) :
    (n = 14 ∧ 6 ≤ middle ∧ middle ≤ 8) ∨
    (n = 15 ∧ 5 ≤ middle ∧ middle ≤ 10) := by
  have hlarge : 14 ≤ n := by
    by_cases hsmall : n ≤ 13
    · have ht := middle_at_most_three hsmall hsize hlabels hbudget
      omega
    · omega
  have hs3 : 3 ≤ s - 1 := by omega
  have hq : 9 ≤ (s - 1) * (s - 1) := by
    calc
      9 = 3 * 3 := by decide
      _ ≤ (s - 1) * (s - 1) := Nat.mul_le_mul hs3 hs3
  have hm : middle ≤ n := by omega
  have hle : l + r ≤ n - middle := by omega
  have hp := Nat.mul_le_mul_left middle hle
  have hb : 2 * ((s - 1) * (s - 1)) + 2 * labels ≤ middle * (l + r) := by
    simpa only [Nat.mul_assoc] using hbudget
  have hnecessary : 18 + 2 * n ≤ middle * (n - middle) := by omega
  have table : ∀ i : Fin 16, ∀ j : Fin 16,
      14 ≤ i.val →
      18 + 2 * i.val ≤ j.val * (i.val - j.val) →
      (i.val = 14 ∧ 6 ≤ j.val ∧ j.val ≤ 8) ∨
      (i.val = 15 ∧ 5 ≤ j.val ∧ j.val ≤ 10) := by decide
  exact table ⟨n, by omega⟩ ⟨middle, by omega⟩ hlarge hnecessary

/-- In a fifteen-mark 5/5/5 window, if a label has four middle
multiples, all missing-cell budgets saturate: it has precisely
three left and three right multiples. -/
theorem symmetric_555_rigidity {left middle right : Nat}
    (hy : 4 ≤ middle)
    (hl : middle ≤ left + 1)
    (hr : middle ≤ right + 1)
    (hcutLeft : left * middle + 16 ≤ 25 + left)
    (hcutRight : middle * right + 16 ≤ 25 + left) :
    left = 3 ∧ middle = 4 ∧ right = 3 := by
  have hleft : 4 * left ≤ left * middle := by
    calc
      4 * left = left * 4 := Nat.mul_comm _ _
      _ ≤ left * middle := Nat.mul_le_mul_left left hy
  have hright : 4 * right ≤ middle * right :=
    Nat.mul_le_mul_right right hy
  omega

/-- The symmetric sixteen-label profile has precisely zero numeric slack
when a middle label has four multiples. Not an arithmetic-window witness. -/
theorem symmetric_budget_sharp :
    2 * (4 - 1) * (4 - 1) + 2 * 16 = 5 * (5 + 5) := by decide

/-- A fifth middle multiple is impossible even as a numeric profile. -/
theorem symmetric_budget_five_impossible :
    ¬ (2 * (5 - 1) * (5 - 1) + 2 * 16 ≤ 5 * (5 + 5)) := by decide

#print axioms Erdos650FourMiddle.middle_at_most_four
#print axioms Erdos650FourMiddle.middle_at_most_three
#print axioms Erdos650FourMiddle.four_middle_shapes
#print axioms Erdos650FourMiddle.symmetric_555_rigidity
#print axioms Erdos650FourMiddle.symmetric_budget_sharp
#print axioms Erdos650FourMiddle.symmetric_budget_five_impossible

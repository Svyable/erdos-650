/-! Disjoint-charge arithmetic for the 4:1 overlap in a strict open 3N window.
The packet-to-ledger bridge is justified in RATIO-EIGHT.md. -/
namespace Erdos650RatioEight

set_option autoImplicit false

/-- Unordered pair capacities for the at most four off-lattice marks. -/
def pairCap : Nat → Nat
  | 0 | 1 => 0
  | 2 => 1
  | 3 => 3
  | _ => 6

/-- A short adjacent-pair charge and a long outer-pair charge never collide. -/
theorem disjoint_charge_lengths (N f g : Nat)
    (hf : f ≤ N) (hg : 0 < N) (hthree : 3 * N ≤ 4 * g) : f ≠ 2 * g := by
  omega

/-- If on-lattice points cannot occur one or two positions apart,
four consecutive hits contain an adjacent off-lattice pair. -/
theorem four_hits_have_off_pair {a b c e : Prop}
    (ab : ¬ (a ∧ b)) (ac : ¬ (a ∧ c)) (bc : ¬ (b ∧ c))
    (be : ¬ (b ∧ e)) :
    (¬ a ∧ ¬ b) ∨ (¬ b ∧ ¬ c) ∨ (¬ c ∧ ¬ e) := by
  classical
  by_cases ha : a
  · have hb : ¬ b := fun hb => ab ⟨ha, hb⟩
    have hc : ¬ c := fun hc => ac ⟨ha, hc⟩
    exact Or.inr (Or.inl ⟨hb, hc⟩)
  · by_cases hb : b
    · exact Or.inr (Or.inr ⟨fun hc => bc ⟨hb, hc⟩, fun he => be ⟨hb, he⟩⟩)
    · exact Or.inl ⟨ha, hb⟩

/-- The load-bearing counting step, including the aligned case.
`c` counts commensurate labels (those with step `f` satisfying `d ∣ 2*f`).
`e` counts the noncommensurate two-hit exception. -/
theorem no_deficient_ledger
    (N d q on off c e : Nat)
    (hd : 0 < d) (hscale : 4*d ≤ N)
    (hq : q ≤ 16) (hdef : on + off < q)
    (hspan : 3*N ≤ (on+1)*d)
    (hcomm : c*d ≤ 2*N) (he : e ≤ 1)
    (halign : N = 4*d → e = 0)
    (hcharge : q ≤ c + pairCap off + e) : False := by
  rw [Nat.add_mul, Nat.one_mul] at hspan
  have hon : 11 ≤ on := by
    by_cases hx : 11 ≤ on
    · exact hx
    · have hm := Nat.mul_le_mul_right d (show on ≤ 10 by omega)
      omega
  have hc10 : c ≤ 10 := by
    by_cases hx : c ≤ 10
    · exact hx
    · have hm := Nat.mul_le_mul_right d (show 11 ≤ c by omega)
      have hM := Nat.mul_le_mul_right d (show on ≤ 15 by omega)
      omega
  by_cases h12 : on ≤ 12
  · have hM := Nat.mul_le_mul_right d h12
    have hc8 : c ≤ 8 := by
      by_cases hx : c ≤ 8
      · exact hx
      · have hm := Nat.mul_le_mul_right d (show 9 ≤ c by omega)
        omega
    by_cases h11 : on = 11
    · have hs : N = 4*d := by
        rw [h11] at hspan
        omega
      have he0 := halign hs
      have ho : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 := by omega
      rcases ho with h | h | h | h | h <;> simp [h, pairCap] at hcharge <;> omega
    · have ho : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 := by omega
      rcases ho with h | h | h | h <;> simp [h, pairCap] at hcharge <;> omega
  · have ho : off = 0 ∨ off = 1 ∨ off = 2 := by omega
    rcases ho with h | h | h <;> simp [h, pairCap] at hcharge <;> omega

#print axioms disjoint_charge_lengths
#print axioms four_hits_have_off_pair
#print axioms no_deficient_ledger

end Erdos650RatioEight

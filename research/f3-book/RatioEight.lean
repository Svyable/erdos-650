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

/-- A charge on an off pair with gap divisible by the anchor is not a
noncommensurate charge, whether it uses one step or two. -/
theorem anchor_gap_not_charge (d f gap : Nat)
    (hg : d ∣ gap) (hn : ¬ d ∣ 2*f) : gap ≠ f ∧ gap ≠ 2*f := by
  constructor
  · intro h
    apply hn
    rw [h] at hg
    exact Nat.dvd_trans hg ⟨2, by omega⟩
  · intro h
    exact hn (h ▸ hg)

/-- The short-step ledger, after removing same-residue pairs from the
five-off-mark capacity. The flags indicate the steps 3*d/2 and 5*d/2.
The implications express inclusion of these steps and their unusable pairs. -/
theorem no_deficient_short_step_ledger
    (N d q on off c e charged : Nat) (third fifth : Bool)
    (hscale : 10*d < 3*N)
    (hq : q ≤ 16) (hdef : on + off < q) (hspan : 3*N ≤ (on+1)*d)
    (hcomm : c*d ≤ 2*N) (he : e ≤ 1)
    (hcharge : q ≤ c + charged + e)
    (hsmall : off ≤ 4 → charged ≤ pairCap off)
    (hfive : off = 5 → charged ≤ 10)
    (hslots : on = 10 → c ≤ 6)
    (hmiss3 : on = 10 → third = false → c ≤ 5)
    (hmiss35 : on = 10 → third = false → fifth = false → c ≤ 4)
    (hloss3 : off = 5 → third = true → charged ≤ 7)
    (hloss5 : off = 5 → fifth = true → charged ≤ 9) : False := by
  rw [Nat.add_mul, Nat.one_mul] at hspan
  have hon : 10 ≤ on := by
    by_cases h : 10 ≤ on
    · exact h
    · have hm := Nat.mul_le_mul_right d (show on ≤ 9 by omega)
      omega
  by_cases h10 : on = 10
  · have hc := hslots h10
    by_cases h5 : off = 5
    · have hm := hfive h5
      cases ht : third
      · have hc5 := hmiss3 h10 ht
        cases hf : fifth
        · have hc4 := hmiss35 h10 ht hf
          omega
        · have hm9 := hloss5 h5 hf
          omega
      · have hm7 := hloss3 h5 ht
        omega
    · have hm := hsmall (by omega)
      have ho : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 := by omega
      rcases ho with h | h | h | h | h <;> simp [h, pairCap] at hm <;> omega
  · have hc10 : c ≤ 10 := by
      by_cases hx : c ≤ 10
      · exact hx
      · have hm := Nat.mul_le_mul_right d (show 11 ≤ c by omega)
        have hM := Nat.mul_le_mul_right d (show on ≤ 15 by omega)
        omega
    have hm := hsmall (by omega)
    by_cases h12 : on ≤ 12
    · have hM := Nat.mul_le_mul_right d h12
      have hc8 : c ≤ 8 := by
        by_cases hx : c ≤ 8
        · exact hx
        · have hmin := Nat.mul_le_mul_right d (show 9 ≤ c by omega)
          omega
      have ho : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 := by omega
      rcases ho with h | h | h | h | h <;> simp [h, pairCap] at hm <;> omega
    · have ho : off = 0 ∨ off = 1 ∨ off = 2 := by omega
      rcases ho with h | h | h <;> simp [h, pairCap] at hm <;> omega

/-- Under the strict short-step condition the two odd commensurate
slots have enough hits to force repeated off residues. -/
theorem odd_slot_hits (N d f h : Nat) (hs : 10*d < 3*N)
    (hw : 3*N ≤ (h+1)*f) :
    (2*f = 3*d → 6 ≤ h) ∧ (2*f = 5*d → 4 ≤ h) := by
  constructor
  · intro hslot
    by_cases hh : 6 ≤ h
    · exact hh
    · have hm := Nat.mul_le_mul_right f (show h+1 ≤ 6 by omega)
      omega
  · intro hslot
    by_cases hh : 4 ≤ h
    · exact hh
    · have hm := Nat.mul_le_mul_right f (show h+1 ≤ 4 by omega)
      omega

#print axioms odd_slot_hits
#print axioms anchor_gap_not_charge
#print axioms no_deficient_short_step_ledger

end Erdos650RatioEight

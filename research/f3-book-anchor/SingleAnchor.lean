/-! A single short anchor in [3N/10, N/3] for the open-3N Book lower bound.
Arithmetic core only. The window-to-ledger bridge is written in README.md and
reuses the charges of research/f3-book/RATIO-EIGHT.md and SHORT-STEP.md. -/
namespace Erdos650SingleAnchor

set_option autoImplicit false

/-- Unordered pair capacities for at most four off-lattice marks. -/
def pairCap : Nat → Nat
  | 0 | 1 => 0
  | 2 => 1
  | 3 => 3
  | _ => 6

/-- An anchor `d` with `3N/10 ≤ d ≤ N/3` has 8, 9 or 10 hits in the strict
window, and 8 only when `3d = N`. `hspan`: the hits reach within one step of
both ends; `hfit`: the hits fit strictly inside the window. -/
theorem anchor_hit_range (N d on : Nat) (hd : 0 < d)
    (hlow : 3*N ≤ 10*d) (hhigh : 3*d ≤ N)
    (hspan : 3*N ≤ (on+1)*d) (hfit : on*d < 3*N + d) :
    (on = 8 ∧ 3*d = N) ∨ on = 9 ∨ on = 10 := by
  have _hd0 : 0 < d := hd
  rw [Nat.add_mul, Nat.one_mul] at hspan
  have hge : 8 ≤ on := by
    by_cases h : 8 ≤ on
    · exact h
    · have hm := Nat.mul_le_mul_right d (show on ≤ 7 by omega)
      omega
  have hle : on ≤ 10 := by
    by_cases h : on ≤ 10
    · exact h
    · have hm := Nat.mul_le_mul_right d (show 11 ≤ on by omega)
      omega
  have h3 : on = 8 ∨ on = 9 ∨ on = 10 := by omega
  rcases h3 with h | h | h
  · subst h
    exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Commensurate slots `k = 2f/d` lie in `{2, …, ⌊2N/d⌋}` (slot 1 is a step
below 3N/10), so `(c+1)d ≤ 2N`, which leaves at most five. -/
theorem anchor_slots (N d c : Nat) (hd : 0 < d)
    (hlow : 3*N ≤ 10*d) (hcomm : (c+1)*d ≤ 2*N) : c ≤ 5 := by
  have _hd0 : 0 < d := hd
  by_cases h : c ≤ 5
  · exact h
  · have hm := Nat.mul_le_mul_right d (show 7 ≤ c+1 by omega)
    omega

/-- The slot `f = 3d/2` has at least five hits when `d ≤ N/3`, so two of its
odd-indexed hits (both at residue `d/2`) are off-lattice and share a residue. -/
theorem odd_slot_three_hits (N d f h : Nat) (hd : 0 < d)
    (hhigh : 3*d ≤ N) (hw : 3*N ≤ (h+1)*f) (hslot : 2*f = 3*d) : 5 ≤ h := by
  have _hd0 : 0 < d := hd
  by_cases hh : 5 ≤ h
  · exact hh
  · have hm := Nat.mul_le_mul_right f (show h+1 ≤ 5 by omega)
    omega

/-- Five consecutive indices contain two odd ones. -/
theorem five_consecutive_two_odd (j : Nat) :
    ∃ a b, j ≤ a ∧ a < b ∧ b ≤ j+4 ∧ a % 2 = 1 ∧ b % 2 = 1 := by
  by_cases hj : j % 2 = 1
  · exact ⟨j, j+2, by omega, by omega, by omega, hj, by omega⟩
  · exact ⟨j+1, j+3, by omega, by omega, by omega, by omega, by omega⟩

/-- The single-anchor ledger. Everything closes except an anchor with nine
hits (or eight, when `3d = N`) and at least five off-lattice marks.
`third` records whether the slot `f = 3d/2` is present. -/
theorem single_anchor_residual
    (N d q on off c e charged : Nat) (third : Bool)
    (hd : 0 < d) (hlow : 3*N ≤ 10*d) (hhigh : 3*d ≤ N)
    (hq : q ≤ 16) (hdef : on + off < q)
    (hspan : 3*N ≤ (on+1)*d) (hfit : on*d < 3*N + d)
    (hcomm : (c+1)*d ≤ 2*N) (he : e ≤ 1)
    (hcharge : q ≤ c + charged + e)
    (hsmall : off ≤ 4 → charged ≤ pairCap off)
    (hfive : off = 5 → charged ≤ 10)
    (hmiss3 : third = false → c ≤ 4)
    (hloss3 : off = 5 → third = true → charged ≤ 9) :
    5 ≤ off ∧ ((on = 8 ∧ 3*d = N) ∨ on = 9) := by
  have hr := anchor_hit_range N d on hd hlow hhigh hspan hfit
  have hc := anchor_slots N d c hd hlow hcomm
  have hon : 8 ≤ on := by omega
  have hoff : 5 ≤ off := by
    by_cases h : 5 ≤ off
    · exact h
    · have hm := hsmall (by omega)
      have ho : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 := by omega
      rcases ho with h | h | h | h | h <;> simp [h, pairCap] at hm <;> omega
  refine ⟨hoff, ?_⟩
  rcases hr with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have h5 : off = 5 := by omega
    have hm := hfive h5
    cases ht : third
    · have hc4 := hmiss3 ht
      omega
    · have hm9 := hloss3 h5 ht
      omega

#print axioms anchor_hit_range
#print axioms anchor_slots
#print axioms odd_slot_three_hits
#print axioms five_consecutive_two_odd
#print axioms single_anchor_residual

/-! ## Third row against a 13-mark pair -/

/-- A light row (step at least 3N/8, so at most seven hits) without the
half-step slot has at most four commensurate slots `k = 2f/a ∈ {2,…,5}`. -/
theorem light_slots (N a c : Nat) (ha : 0 < a)
    (hlight : 3*N ≤ 8*a) (hcomm : (c+1)*a ≤ 2*N) : c ≤ 4 := by
  have _ha0 : 0 < a := ha
  by_cases h : c ≤ 4
  · exact h
  · have hm := Nat.mul_le_mul_right a (show 6 ≤ c+1 by omega)
    omega

/-- With the half-step slot present (`a/2 ≥ 3N/10`, so `a ≥ 3N/5`) the slots are
`k ∈ {1,2,3}`. -/
theorem wide_slots (N a c : Nat) (ha : 0 < a)
    (hwide : 3*N ≤ 5*a) (hcomm : c*a ≤ 2*N) : c ≤ 3 := by
  have _ha0 : 0 < a := ha
  by_cases h : c ≤ 3
  · exact h
  · have hm := Nat.mul_le_mul_right a (show 4 ≤ c by omega)
    omega

/-- A 13-mark pair leaves room only for a full family: 15 marks, 16 labels.
`c ≤ 9` counts labels commensurate with either row (five for the one row
allowed eight or more hits, four for the other). `b` counts the remaining
rows with three or more hits: none without an exterior mark, at most four
(two residue slots per row) with exactly one. `e` is the two-hit row `f = N`. -/
theorem thirteen_pair_full (m q c b e : Nat)
    (hm : 13 ≤ m) (hdef : m < q) (hq : q ≤ 16)
    (hc : c ≤ 9) (he : e ≤ 1) (hcount : q ≤ c + b + e)
    (hzero : m = 13 → b = 0) (hone : m = 14 → b ≤ 4) :
    m = 15 ∧ q = 16 := by
  by_cases h13 : m = 13
  · have := hzero h13
    omega
  · by_cases h14 : m = 14
    · have := hone h14
      omega
    · omega

#print axioms light_slots
#print axioms wide_slots
#print axioms thirteen_pair_full

end Erdos650SingleAnchor

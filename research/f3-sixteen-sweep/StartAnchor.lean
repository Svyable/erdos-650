import Mathlib

/-! Integer starts and owned-boundary anchors for strict matching windows. -/

namespace Erdos650Start

noncomputable def between (M : Finset ℤ) (x : ℝ) (L : ℤ) : Finset ℤ :=
  M.filter (fun m => x < (m : ℝ) ∧ (m : ℝ) < x + (L : ℝ))

theorem floor_marks_subset (M : Finset ℤ) {x : ℝ} {z L : ℤ}
    (h0 : (z : ℝ) < x) (h1 : x < (z : ℝ) + 1) :
    between M (z : ℝ) L ⊆ between M x L := by
  intro m hm
  simp only [between, Finset.mem_filter] at hm ⊢
  have hzm : z < m := by exact_mod_cast hm.2.1
  have hzm' : z + 1 ≤ m := by omega
  have hc : (z : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hzm'
  exact ⟨hm.1, lt_of_lt_of_le h1 hc, by linarith [hm.2.2]⟩

theorem ceil_marks_subset (M : Finset ℤ) {x : ℝ} {z L : ℤ}
    (h0 : (z : ℝ) < x) (h1 : x < (z : ℝ) + 1) :
    between M ((z : ℝ) + 1) L ⊆ between M x L := by
  intro m hm
  simp only [between, Finset.mem_filter] at hm ⊢
  have hc : m < z + 1 + L := by exact_mod_cast hm.2.2
  have hc' : m ≤ z + L := by omega
  have hd : (m : ℝ) ≤ (z : ℝ) + (L : ℝ) := by exact_mod_cast hc'
  exact ⟨hm.1, by linarith [hm.2.1], by linarith⟩

theorem both_roundings_preserve (M : Finset ℤ) {x : ℝ} {z L : ℤ} {q : ℕ}
    (h0 : (z : ℝ) < x) (h1 : x < (z : ℝ) + 1)
    (hbad : (between M x L).card < q)
    (hmin : ∀ t : ℝ, (between M t L).card < q → q ≤ (between M t L).card + 1) :
    between M (z : ℝ) L = between M x L ∧
    between M ((z : ℝ) + 1) L = between M x L := by
  constructor
  · have hsub := floor_marks_subset M (L := L) h0 h1
    have hle := Finset.card_le_card hsub
    have hcard := hmin (z : ℝ) (lt_of_le_of_lt hle hbad)
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · have hsub := ceil_marks_subset M (L := L) h0 h1
    have hle := Finset.card_le_card hsub
    have hcard := hmin ((z : ℝ) + 1) (lt_of_le_of_lt hle hbad)
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

def intBetween (M : Finset ℤ) (z L : ℤ) : Finset ℤ :=
  M.filter (fun m => z < m ∧ m < z + L)

theorem boundary_owned_of_card_drop (M : Finset ℤ) {z L : ℤ} {q : ℕ}
    (hgood : q ≤ (intBetween M (z - 1) L).card)
    (hbad : (intBetween M z L).card < q) :
    z ∈ M := by
  by_contra h
  have hs : intBetween M (z - 1) L ⊆ intBetween M z L := by
    intro m hm
    simp only [intBetween, Finset.mem_filter] at hm ⊢
    have hn : m ≠ z := by
      intro he
      exact h (he ▸ hm.1)
    exact ⟨hm.1, by omega, by omega⟩
  have hc := Finset.card_le_card hs
  omega

theorem canonical_owned_bad_start (M : Finset ℤ) (L base : ℤ) (q : ℕ)
    (hgood : q ≤ (intBetween M base L).card)
    (hbad : ∃ k : ℕ, (intBetween M (base + (k : ℤ)) L).card < q) :
    ∃ z : ℤ, base < z ∧ (intBetween M z L).card < q ∧
      q ≤ (intBetween M (z - 1) L).card ∧ z ∈ M := by
  let k := Nat.find hbad
  have hk : (intBetween M (base + (k : ℤ)) L).card < q := Nat.find_spec hbad
  have kp : 0 < k := by
    by_contra hn
    have hz : k = 0 := by omega
    have hcontra : (intBetween M base L).card < q := by simpa [hz] using hk
    omega
  have hprev : q ≤ (intBetween M (base + ((k - 1 : ℕ) : ℤ)) L).card := by
    apply Nat.le_of_not_gt
    exact Nat.find_min hbad (by omega : k - 1 < Nat.find hbad)
  have heq : base + (k : ℤ) - 1 = base + ((k - 1 : ℕ) : ℤ) := by omega
  rw [← heq] at hprev
  exact ⟨base + (k : ℤ), by omega, hk, hprev, boundary_owned_of_card_drop M hprev hk⟩

#print axioms canonical_owned_bad_start
#print axioms both_roundings_preserve
#print axioms boundary_owned_of_card_drop
end Erdos650Start

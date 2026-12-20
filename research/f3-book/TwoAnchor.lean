/-! The two-anchor reduction for the open-3N Book proof. -/
namespace Erdos650TwoAnchor
set_option autoImplicit false

theorem three_dvd_of_dvd_three_mul {a f : Nat} (h : a ∣ 3*f)
    (hn : ¬ a ∣ f) : 3 ∣ a := by
  obtain ⟨b,c,hb,hc,rfl⟩ := Nat.dvd_mul.mp h
  have hb3 := Nat.le_of_dvd (by decide : 0 < 3) hb
  have hb0 : b ≠ 0 := by intro he; simp [he] at hb
  have hb2 : b ≠ 2 := by intro he; rw [he] at hb; exact (by decide : ¬ 2 ∣ 3) hb
  have hb1 : b ≠ 1 := by intro he; exact hn (by simpa [he] using hc)
  have he : b = 3 := by omega
  exact ⟨c, by rw [he]⟩

/-- An adjacent pair on the two lattices makes two simultaneous
three-step divisibilities collapse to a one-step divisibility. -/
theorem three_collapses (d e f : Nat) (hd : 0 < d)
    (hg : d.gcd e ∣ f) (h₁ : d ∣ 3*f) (h₂ : e ∣ 3*f) :
    d ∣ f ∨ e ∣ f := by
  let g := d.gcd e
  have gp : 0 < g := Nat.gcd_pos_of_pos_left e hd
  obtain ⟨F,hF⟩ := hg
  change f = g * F at hF
  let D := d/g
  let E := e/g
  have hD : g * D = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hE : g * E = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hcop : D.gcd E = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hd
  rw [← hD, hF, ← Nat.mul_assoc, Nat.mul_comm 3 g, Nat.mul_assoc] at h₁
  rw [← hE, hF, ← Nat.mul_assoc, Nat.mul_comm 3 g, Nat.mul_assoc] at h₂
  by_cases hDf : D ∣ F
  · exact Or.inl (hD ▸ hF ▸ Nat.mul_dvd_mul_left g hDf)
  by_cases hEf : E ∣ F
  · exact Or.inr (hE ▸ hF ▸ Nat.mul_dvd_mul_left g hEf)
  have h3d := three_dvd_of_dvd_three_mul (Nat.dvd_of_mul_dvd_mul_left gp h₁) hDf
  have h3e := three_dvd_of_dvd_three_mul (Nat.dvd_of_mul_dvd_mul_left gp h₂) hEf
  have h3 := Nat.dvd_gcd h3d h3e
  rw [hcop] at h3
  exact ((by decide : ¬ 3 ∣ 1) h3).elim

/-- No residue bucket can contain three labels in the shared short interval. -/
theorem no_three_in_bucket (N d a b c : Nat)
    (hN : 0 < N) (hd : 3*N ≤ 10*d) (ha : 3*N ≤ 5*a) (hc : c ≤ N)
    (hab : a+d ≤ b) (hbc : b+d ≤ c) : False := by
  omega

/-- With two anchors and at most one exterior mark, five
commensurate slots and two other slots per anchor suffice. -/
theorem two_anchor_ledger (m q cd ce nd ne z : Nat)
    (hm : 14 ≤ m) (hf : m < q)
    (hc₁ : cd ≤ 5) (hc₂ : ce ≤ 5)
    (hn₁ : nd ≤ 2) (hn₂ : ne ≤ 2) (hz : z ≤ 1)
    (hout : m ≤ 14 → q ≤ 15 → nd + ne = 0)
    (hcount : q ≤ cd + ce + nd + ne + z) : False := by
  have hmq : m = 14 ∧ q = 15 := by omega
  have hzero := hout (by omega) (by omega)
  omega

/-- Positions 0,1,3,4 of a five-hit row, with the sole exterior mark
at position 2. Different colors at distances one and two force the
two repeated colors at distance three. -/
theorem alternating_seam (a b c d : Bool)
    (h01 : a ≠ b) (h13 : b ≠ c) (h34 : c ≠ d) :
    a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

#print axioms alternating_seam
#print axioms three_collapses
#print axioms no_three_in_bucket
#print axioms two_anchor_ledger

end Erdos650TwoAnchor

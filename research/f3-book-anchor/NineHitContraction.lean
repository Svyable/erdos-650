import NineHitWindow

set_option autoImplicit false

namespace Erdos650NineHit

def centeredFloorCount (L R s : Nat) : Nat := 1 + L/s + R/s

private theorem side_mono {B f d : Nat} (hf : 0 < f) (hfd : f ≤ d) :
    B/d ≤ B/f := by
  apply (Nat.le_div_iff_mul_le hf).mpr
  exact Nat.le_trans (Nat.mul_le_mul_left (B/d) hfd) (Nat.div_mul_le_self B d)

/-- A second common hit forces a strictly larger count on its side of
the center when the row step decreases. -/
theorem common_side_strict {B f d p q : Nat} (hf : 0 < f) (hfd : f < d)
    (hp : 0 < p) (hgap : p*d = q*f) (hin : p*d ≤ B) : B/d < B/f := by
  have hd : 0 < d := by omega
  have hpq : p < q := by
    by_cases h : p < q
    · exact h
    · have hle := Nat.mul_le_mul_right f (show q ≤ p by omega)
      have hlt := Nat.mul_lt_mul_of_pos_left hfd hp
      omega
  let k := B/d
  have hpk : p ≤ k := (Nat.le_div_iff_mul_le hd).mpr hin
  let t := k-p
  have hkt : k = p+t := by omega
  have hfirst : (p+1)*f ≤ p*d := by
    rw [hgap]
    exact Nat.mul_le_mul_right f (by omega)
  have htail := Nat.mul_le_mul_left t (show f ≤ d by omega)
  have hbound : (k+1)*f ≤ k*d := by
    calc
      (k+1)*f = (p+1)*f+t*f := by
        rw [hkt, ← Nat.add_mul]
        have hindices : p+t+1 = p+1+t := by omega
        rw [hindices]
      _ ≤ p*d+t*d := Nat.add_le_add hfirst htail
      _ = k*d := by rw [hkt, Nat.add_mul]
  have hfit : k+1 ≤ B/f := (Nat.le_div_iff_mul_le hf).mpr
    (Nat.le_trans hbound (Nat.div_mul_le_self B d))
  exact Nat.lt_of_succ_le hfit

/-- Contraction about a common center gains at least one mark if there is
another common hit on either side. The endpoint is strict: L and R count
available integer displacements, not the distance to the excluded boundary. -/
theorem centered_contraction_strict {L R f d : Nat} (hf : 0 < f) (hfd : f < d)
    (hsecond : ∃ p q : Nat, 0 < p ∧ p*d = q*f ∧ (p*d ≤ L ∨ p*d ≤ R)) :
    centeredFloorCount L R d < centeredFloorCount L R f := by
  obtain ⟨p, q, hp, heq, hside⟩ := hsecond
  have hL : L/d ≤ L/f := side_mono hf (Nat.le_of_lt hfd)
  have hR : R/d ≤ R/f := side_mono hf (Nat.le_of_lt hfd)
  unfold centeredFloorCount
  rcases hside with hl | hr
  · have h := common_side_strict hf hfd hp heq hl
    omega
  · have h := common_side_strict hf hfd hp heq hr
    omega

/-- If a center is shared and a smaller row has no more marks, there
can be no nonzero additional common displacement on either side. -/
theorem centered_no_second_common {L R f d : Nat} (hf : 0 < f) (hfd : f < d)
    (hcap : centeredFloorCount L R f ≤ centeredFloorCount L R d)
    {p q : Nat} (hp : 0 < p) (heq : p*d = q*f) :
    L < p*d ∧ R < p*d := by
  constructor
  · by_cases hn : L < p*d
    · exact hn
    · have h := centered_contraction_strict (L := L) (R := R) hf hfd
        ⟨p,q,hp,heq,Or.inl (by omega)⟩
      omega
  · by_cases hn : R < p*d
    · exact hn
    · have h := centered_contraction_strict (L := L) (R := R) hf hfd
        ⟨p,q,hp,heq,Or.inr (by omega)⟩
      omega

#print axioms common_side_strict
#print axioms centered_contraction_strict
#print axioms centered_no_second_common

end Erdos650NineHit

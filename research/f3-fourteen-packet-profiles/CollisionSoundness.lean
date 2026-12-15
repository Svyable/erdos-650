set_option autoImplicit false
set_option warningAsError true

/-!
Soundness of the collision certificates checked by
`check_packet_profiles.py`, at the level of pure linear algebra.

The Python checker verifies, for every accepted packet, that a gap
difference is a rational combination of the packet's progression
equations `x i + x z = 2 * x t`.  This file certifies the implication
that such a combination really forces the two gaps to be equal for
every mark assignment `x` satisfying the progression equations: any
integer-weighted sum of progression residuals vanishes.  (Rational
coefficients are cleared by scaling; the checker verifies the
combination over `ℚ` by Bareiss elimination.)

The finite enumeration itself is computational, not yet a Lean
`decide`; see README.md for the exact residual.
-/

namespace Erdos650Fourteen.PacketProfiles

abbrev Triple := Nat × Nat × Nat

/-- Integer-weighted sum of progression residuals `x i + x z - 2 * x t`. -/
def residualSum (x : Nat → Int) : List (Int × Triple) → Int
  | [] => 0
  | (c, i, t, z) :: rest => c * (x i + x z - 2 * x t) + residualSum x rest

/-- A weighted sum of progression residuals vanishes when every triple
in the certificate satisfies the progression equation. -/
theorem residualSum_eq_zero (x : Nat → Int) (cert : List (Int × Triple))
    (hap : ∀ p ∈ cert, x p.2.1 + x p.2.2.2 = 2 * x p.2.2.1) :
    residualSum x cert = 0 := by
  induction cert with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨c, i, t, z⟩ := p
      have hhead : x i + x z = 2 * x t := hap (c, i, t, z) (by simp)
      have htail : residualSum x rest = 0 :=
        ih (fun q hq => hap q (List.mem_cons_of_mem _ hq))
      show c * (x i + x z - 2 * x t) + residualSum x rest = 0
      have hres : x i + x z - 2 * x t = 0 := by omega
      rw [htail, hres]
      simp

/-- If the certificate's residual sum is *formally* the difference of
two first-cut gaps (the identity the checker verifies over `ℚ`, here
hypothesised as an equation in the mark values), the gaps are equal. -/
theorem gap_eq_of_certificate (x : Nat → Int) (cert : List (Int × Triple))
    (hap : ∀ p ∈ cert, x p.2.1 + x p.2.2.2 = 2 * x p.2.2.1)
    {i t i' t' : Nat}
    (hform : residualSum x cert = (x t - x i) - (x t' - x i')) :
    x t - x i = x t' - x i' := by
  have h := residualSum_eq_zero x cert hap
  omega

/-- Positive control: the (5,3,5) dense core forces `x 5 - x 0 = x 7 - x 1`
(the same collision as `DenseFive.core_forces_equal_left_gaps`). -/
theorem core535_control (x : Nat → Int)
    (h1 : x 0 + x 11 = 2 * x 5) (h2 : x 1 + x 11 = 2 * x 6)
    (h3 : x 0 + x 12 = 2 * x 6) (h4 : x 1 + x 12 = 2 * x 7) :
    x 5 - x 0 = x 7 - x 1 := by omega

#print axioms residualSum_eq_zero
#print axioms gap_eq_of_certificate
#print axioms core535_control

end Erdos650Fourteen.PacketProfiles

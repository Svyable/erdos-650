import Matching
import Mathlib.Tactic.Positivity

namespace ThreeCuts
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Integer form of the weighted AM–GM inequality with weights 8 and 3.
The square factor vanishes at the optimal ratio 3x = 2y. -/
theorem weighted (u v : ℕ) : 11^11 * u^8 * v^3 ≤ 6912 * (4*u+v)^11 := by
  let x : ℤ := u
  let y : ℤ := v
  have hx : 0 ≤ x := Int.natCast_nonneg _
  have hy : 0 ≤ y := Int.natCast_nonneg _
  let P := 3221225472*x^9 + 13153337344*x^8*y + 27179089920*x^7*y^2 +
    6996284037*x^6*y^3 + 1401144156*x^5*y^4 + 212058972*x^4*y^5 +
    23346144*x^3*y^6 + 1760400*x^2*y^7 + 81216*x*y^8 + 1728*y^9
  have pos : 0 ≤ P := by unfold P; positivity
  have id : 6912*(4*x+y)^11 - 11^11*x^8*y^3 = (3*x-2*y)^2 * P := by
    unfold P
    ring
  have h := sub_nonneg.mp (id.symm ▸ mul_nonneg (sq_nonneg (3*x-2*y)) pos :
    (0:ℤ) ≤ 6912*(4*x+y)^11 - 11^11*x^8*y^3)
  unfold x y at h
  exact_mod_cast h

theorem optimize (l m r q : ℕ) (left : q^6 ≤ (l*(m+r))^4*m^3)
    (right : q^6 ≤ ((l+m)*r)^4*m^3) : 6424*(q^6) ≤ (l+m+r)^11 := by
  let x := min (l*(m+r)) ((l+m)*r)
  have small : q^6 ≤ x^4*m^3 := by
    unfold x
    rcases min_choice (l*(m+r)) ((l+m)*r) with e|e
    · rwa [e]
    · rwa [e]
  have cap : 4*x+m^2 ≤ (l+m+r)^2 := by
    rcases le_total l r with le|le
    · have a : x ≤ l*(m+r) := min_le_left _ _
      nlinarith [Nat.mul_le_mul_left m le,sq_nonneg ((r:ℤ)-l)]
    · have a : x ≤ (l+m)*r := min_le_right _ _
      nlinarith [Nat.mul_le_mul_left m le,sq_nonneg ((l:ℤ)-r)]
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6912 by decide)
  calc
    6912*(6424*q^6)^2 ≤ 6912*(6424*(x^4*m^3))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ small) _)
    _ = (6912*6424^2)*x^8*(m^2)^3 := by ring
    _ ≤ 11^11*x^8*(m^2)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ _ := weighted x (m^2)
    _ ≤ 6912*((l+m+r)^2)^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
    _ = _ := by ring

end ThreeCuts
#print axioms ThreeCuts.optimize

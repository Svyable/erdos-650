import TomarTransferCore
import EntropyBounds.GlueG.Certs.CL3B6SC.Final

/-!
# Concrete open-window lower bound from Tomar's CL3B6SC certificate

The finite-set input is Tejasvi Tomar's, with the ported Kleinwaks library
credited in the donor's NOTICE. The new composition uses the exact signed
matching equivalence, and loses no multiplicative constant.
-/
set_option autoImplicit false

namespace Erdos650Three
open Finset Pointwise Real

/-- The pinned semantic finite-set inequality supplies the transfer premise. -/
theorem tomar_projection_bound : ProjectionBound tomarMatchingExponent := by
  let c : ℝ := 4785864240814563464816432634036471899 / 2619096017836492522862695316182077572
  have hc : 0 < c := by norm_num [c]
  have he : tomarMatchingExponent = 1 / c := by norm_num [tomarMatchingExponent, c]
  rw [he]
  apply projection_bound_of_power c hc
  intro A B P hP
  exact EntropyBounds.GlueG.Certs.CL3B6SC.set_ineq' (G := ℤ)
    (fun x hx => by omega) A B P hP

/-- Constant-one open-3N bound, valid for every matching size at least two. -/
theorem tomar_signed_matching_power (m : ℕ) (hm : 2 ≤ m) :
    ((2*m-1 : ℕ) : ℝ) ^ tomarMatchingExponent ≤ (f3 m : ℝ) :=
  signed_power_of_ratio hm
    ((projection_iff_signed_matching _).mp tomar_projection_bound m hm)

/-- The same estimate works at any (possibly size-dependent) width at least three. -/
theorem tomar_width_matching_power (c : ℝ) (hc : 3 ≤ c) (m : ℕ) (hm : 2 ≤ m) :
    ((2*m-1 : ℕ) : ℝ) ^ tomarMatchingExponent ≤ (widthRank c m : ℝ) :=
  width_power_of_projection tomar_projection_bound hc m hm

#print axioms EntropyBounds.GlueG.Certs.CL3B6SC.set_ineq'
#print axioms tomar_projection_bound
#print axioms tomar_signed_matching_power
#print axioms tomar_width_matching_power

end Erdos650Three

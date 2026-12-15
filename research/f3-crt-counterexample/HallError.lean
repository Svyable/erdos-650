import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic transfer for the finite error in the open-window matching problem. -/
set_option autoImplicit false

namespace Erdos650Three

/-- Transfer the polynomial saving through a minimizing Hall set.
Here m is the label count, s the size of that set, n the matching rank,
and t its neighborhood size. The bound for labels with fewer middle
hits enters only through the two values a and b of a comparison function
at t and n. This statement does not assume an entropy theorem. -/
theorem hall_error {t k r s n m a b : ℝ}
    (ht : 0 < t) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (tn : t ≤ n) (deficient : t ≤ s - 1) (hall : n + s = t + m)
    (small : s - 1 ≤ a + r) (scale : a*n ≤ b*t)
    (window : 729*r^4 + t^4*(k + 4*r) ≤ t^7) :
    let e := max 0 (m-1-b)
    729*e^4 + n^4*(k + 4*e) ≤ n^7 := by
  let e := max 0 (m-1-b)
  change 729*e^4 + n^4*(k + 4*e) ≤ n^7
  have hn : 0 < n := ht.trans_le tn
  have he : 0 ≤ e := le_max_left _ _
  have et : e*t ≤ r*n := by
    change max 0 (m-1-b)*t ≤ r*n
    rw [max_mul_of_nonneg _ _ ht.le, zero_mul]
    refine max_le (mul_nonneg hr hn.le) ?_
    have key : (m-1)*t ≤ (s-1)*n := by
      have h : m = n + s - t := by linarith
      rw [h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr tn) (sub_nonneg.mpr deficient)]
    nlinarith only [key,scale,mul_le_mul_of_nonneg_right small hn.le]
  apply le_of_mul_le_mul_left _ (pow_pos ht 5)
  have a1 := pow_le_pow_left₀ (mul_nonneg he ht.le) et 4
  have a2 : k*t + 4*(e*t) ≤ k*n + 4*(r*n) :=
    add_le_add (mul_le_mul_of_nonneg_left tn hk) (mul_le_mul_of_nonneg_left et (by norm_num))
  calc
    _ = 729*t*(e*t)^4 + n^4*t^4*(k*t + 4*(e*t)) := by ring
    _ ≤ 729*n*(r*n)^4 + n^4*t^4*(k*n + 4*(r*n)) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left tn (by norm_num)) a1
        (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left a2 (by positivity))
    _ = n^5*(729*r^4 + t^4*(k + 4*r)) := by ring
    _ ≤ n^5*t^7 := mul_le_mul_of_nonneg_left window (by positivity)
    _ = (n^5*t^5)*t^2 := by ring
    _ ≤ (n^5*t^5)*n^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le tn 2) (by positivity)
    _ = _ := by ring

/-- An explicit replacement for the quartic root. If n = z^4, take
a = z^7/(3√3) to obtain e ≤ n³/(1+3√3 z^5). -/
theorem error_tangent {n k e a : ℝ} (hk : 0 ≤ k)
    (anchor : 729*a^4 = n^7)
    (bound : 729*e^4 + n^4*(k+4*e) ≤ n^7) :
    (729*a^3 + n^4)*e ≤ n^7 := by
  have tangent : 4*a^3*e ≤ e^4 + 3*a^4 := by
    have pos := mul_nonneg (sq_nonneg (e-a)) (add_nonneg (sq_nonneg (e+a))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg a)))
    apply sub_nonneg.mp
    refine le_trans pos (le_of_eq ?_)
    ring
  have drop : 0 ≤ n^4*k := mul_nonneg (by positivity) hk
  nlinarith only [tangent,drop,bound,anchor]

end Erdos650Three

#print axioms Erdos650Three.hall_error
#print axioms Erdos650Three.error_tangent

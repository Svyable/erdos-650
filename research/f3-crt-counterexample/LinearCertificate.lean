import Mathlib

open scoped BigOperators

namespace Erdos650RankCertificate

/-- A rational row-span witness forces a linear form to vanish. The
underlying field may be the reals: exact rational coefficients embed. -/
theorem linear_form_zero {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (A : I → J → K) (x u : J → K) (c : I → K)
    (hrows : ∀ i, (∑ j, A i j * x j) = 0)
    (hcoef : ∀ j, u j = ∑ i, c i * A i j) :
    (∑ j, u j * x j) = 0 := by
  calc
    (∑ j, u j * x j) = ∑ j, ∑ i, (c i * A i j) * x j := by
      simp_rw [hcoef, Finset.sum_mul]
    _ = ∑ i, ∑ j, (c i * A i j) * x j := by rw [Finset.sum_comm]
    _ = ∑ i, c i * (∑ j, A i j * x j) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = 0 := by simp [hrows]

/-- A difference of two code rows in the span certifies a collision. -/
theorem forced_collision {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (A : I → J → K) (x u v : J → K) (c : I → K)
    (hrows : ∀ i, (∑ j, A i j * x j) = 0)
    (hcoef : ∀ j, u j - v j = ∑ i, c i * A i j) :
    (∑ j, u j * x j) = ∑ j, v j * x j := by
  have h := linear_form_zero A x (fun j => u j - v j) c hrows hcoef
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h

/-- A positive order increment in the span certifies impossibility. -/
theorem strict_increment_impossible {K I J : Type*}
    [Field K] [LinearOrder K] [Fintype I] [Fintype J]
    (A : I → J → K) (x u : J → K) (c : I → K)
    (hrows : ∀ i, (∑ j, A i j * x j) = 0)
    (hcoef : ∀ j, u j = ∑ i, c i * A i j)
    (hstrict : 0 < ∑ j, u j * x j) : False := by
  rw [linear_form_zero A x u c hrows hcoef] at hstrict
  exact (lt_irrefl 0) hstrict

end Erdos650RankCertificate

#print axioms Erdos650RankCertificate.linear_form_zero
#print axioms Erdos650RankCertificate.forced_collision
#print axioms Erdos650RankCertificate.strict_increment_impossible

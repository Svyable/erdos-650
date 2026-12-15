module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer certificates for dyadic bounds on logarithms

To certify e ≤ 2^k log₂(x/y), compute a lower estimate for
A (x/y)^(2^k) / 2^e. The integer A is a fixed precision scale.
Each of k squarings accounts for one bit of e and rounds down.
The cap keeps even failed comparisons from repeated unbounded squaring.
Thus no truncation or precision assumption enters the conclusion.
For the upper bound on log₂ n, use the same test with x/y = 2^t/n.
-/
@[expose] public section

set_option autoImplicit false
namespace Erdos650Three

def floorPow (A x y : ℕ) : ℕ → ℕ → ℕ
  | 0, e => min (2*A) ((A*x) / (y * 2^e))
  | k+1, e => min (2*A) ((floorPow A x y k (e/2))^2 / (A * 2^(e%2)))

def checkLog (n lo hi k : ℕ) : Bool :=
  let A := 2^(2*k+8)
  let t := hi / (2^k) + 1
  decide (0 < n ∧ A ≤ floorPow A n 1 k lo ∧ A ≤ floorPow A (2^t) n k (t*2^k-hi))

private theorem floorPow_le (A x y : ℕ) (hA : 0 < A) (k e : ℕ) :
    floorPow A x y k e * (y^(2^k) * 2^e) ≤ A * x^(2^k) := by
  induction k generalizing e with
  | zero =>
    rw [floorPow, Nat.pow_zero, Nat.pow_one, Nat.pow_one]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
  | succ k ih =>
    let z := floorPow A x y k (e/2)
    have split : (2 : ℕ)^e = 2^(e%2) * (2^(e/2))^2 := by
      rw [← Nat.pow_mul, Nat.mul_comm (e/2), ← Nat.pow_add, Nat.mod_add_div]
    have hz : floorPow A x y (k+1) e * (A * 2^(e%2)) ≤ z^2 := by
      rw [floorPow]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
    apply Nat.le_of_mul_le_mul_left _ hA
    calc
      _ = (floorPow A x y (k+1) e * (A * 2^(e%2))) * (y^(2^k) * 2^(e/2))^2 := by
        rw [split, Nat.pow_succ 2 k, Nat.pow_mul]
        ring
      _ ≤ z^2 * (y^(2^k) * 2^(e/2))^2 := Nat.mul_le_mul_right _ hz
      _ = (z * (y^(2^k) * 2^(e/2)))^2 := (Nat.mul_pow _ _ _).symm
      _ ≤ (A * x^(2^k))^2 := Nat.pow_le_pow_left (ih (e/2)) _
      _ = _ := by rw [Nat.pow_succ 2 k, Nat.pow_mul]; ring

private theorem floorPow_cert (A x y k e : ℕ) (hA : 0 < A)
    (h : A ≤ floorPow A x y k e) : y^(2^k) * 2^e ≤ x^(2^k) :=
  Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ h) (floorPow_le A x y hA k e)) hA

theorem binary_log_bounds (n lo hi k : ℕ) (h : checkLog n lo hi k = true) :
    (lo : ℝ) * Real.log 2 ≤ (2 : ℝ)^k * Real.log n ∧
    (2 : ℝ)^k * Real.log n ≤ (hi : ℝ) * Real.log 2 := by
  let A := 2^(2*k+8)
  let t := hi / (2^k) + 1
  have hA : 0 < A := by unfold A; positivity
  have h0 : 0 < n ∧ A ≤ floorPow A n 1 k lo ∧ A ≤ floorPow A (2^t) n k (t*2^k-hi) := of_decide_eq_true h
  obtain ⟨hn,hlo,hhi⟩ := h0
  have h1 := floorPow_cert A n 1 k lo hA hlo
  rw [Nat.one_pow, Nat.one_mul] at h1
  have h2 := floorPow_cert A (2^t) n k (t*2^k-hi) hA hhi
  have ht : hi ≤ t * 2^k := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ hi (by positivity : 0 < (2:ℕ)^k)).le
  have h3 : n^(2^k) ≤ 2^hi := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(t*2^k-hi))
    rw [← Nat.pow_add, Nat.add_sub_of_le ht, Nat.pow_mul 2 t]
    exact h2
  have hlo' : (2 : ℝ)^lo ≤ (n : ℝ)^((2 : ℕ)^k) := by exact_mod_cast h1
  have hhi' : (n : ℝ)^((2 : ℕ)^k) ≤ (2 : ℝ)^hi := by exact_mod_cast h3
  have hL := Real.log_le_log (by positivity) hlo'
  have hU := Real.log_le_log (by positivity) hhi'
  rw [Real.log_pow, Real.log_pow] at hL hU
  push_cast at hL hU
  exact ⟨hL,hU⟩

end Erdos650Three

#print axioms Erdos650Three.binary_log_bounds

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic

/-! Exact local AP obstructions for the (3,5,4) regular #650 rank model.
Global rank enumeration and the actual-window transfer are separate. -/
set_option autoImplicit false
set_option warningAsError true

namespace Erdos650RegularRank

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction000 (x : ℕ → ℤ)
    (h0 : x 0 + x 5 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 9 = 2 * x 5)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (-1 : ℤ) * h3
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction001 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 8 = 2 * x 4)
    (h2 : x 2 + x 5 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (5 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (-2 : ℤ) * h2 + (-3 : ℤ) * h3 + (2 : ℤ) * h4 + (3 : ℤ) * h5 + (-4 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction002 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 4 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-2 : ℤ) * h2 + (-3 : ℤ) * h3 + (2 : ℤ) * h4 + (3 : ℤ) * h5 + (-2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction003 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 0 + x 9 = 2 * x 4)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 5 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 0 + x 11 = 2 * x 6)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 1 + x 11 = 2 * x 7)
    (h9 : x 3 + x 9 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (5 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (4 : ℤ) * h1 + (-2 : ℤ) * h2 + (-2 : ℤ) * h3 + (-3 : ℤ) * h4 + (2 : ℤ) * h5 + (-4 : ℤ) * h6 + (3 : ℤ) * h7 + (4 : ℤ) * h8 + (-4 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction004 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 0 + x 11 = 2 * x 6)
    (h8 : x 1 + x 10 = 2 * x 6)
    (h9 : x 1 + x 11 = 2 * x 7)
    (h10 : x 4 + x 9 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (2 : ℤ) * h2 + (-2 : ℤ) * h3 + (-2 : ℤ) * h4 + (-3 : ℤ) * h5 + (2 : ℤ) * h6 + (-2 : ℤ) * h7 + (3 : ℤ) * h8 + (2 : ℤ) * h9 + (-2 : ℤ) * h10
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction005 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 0 + x 11 = 2 * x 6)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 1 + x 11 = 2 * x 7)
    (h8 : x 6 + x 8 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (4 : ℤ) * h0 + (-4 : ℤ) * h1 + (-2 : ℤ) * h2 + (-3 : ℤ) * h3 + (2 : ℤ) * h4 + (-2 : ℤ) * h5 + (3 : ℤ) * h6 + (2 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction006 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 8 = 2 * x 4)
    (h2 : x 2 + x 6 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (2 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (1 : ℤ) * h1 + (-1 : ℤ) * h2 + (-1 : ℤ) * h3 + (1 : ℤ) * h4 + (1 : ℤ) * h5 + (-2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction007 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 0 + x 9 = 2 * x 4)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 0 + x 11 = 2 * x 6)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 1 + x 11 = 2 * x 7)
    (h9 : x 3 + x 9 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (2 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (2 : ℤ) * h1 + (-1 : ℤ) * h2 + (-1 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5 + (-2 : ℤ) * h6 + (1 : ℤ) * h7 + (2 : ℤ) * h8 + (-2 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction008 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 2 + x 6 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 0 + x 11 = 2 * x 6)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 1 + x 11 = 2 * x 7)
    (h8 : x 5 + x 8 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (4 : ℤ) * h0 + (-4 : ℤ) * h1 + (-2 : ℤ) * h2 + (-3 : ℤ) * h3 + (2 : ℤ) * h4 + (-2 : ℤ) * h5 + (3 : ℤ) * h6 + (2 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction009 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 8 = 2 * x 4)
    (h2 : x 2 + x 6 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    : x 3 = x 2 := by
  have he : (2 : ℤ) * (x 3 - x 2) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (1 : ℤ) * h1 + (-1 : ℤ) * h2 + (1 : ℤ) * h3 + (-1 : ℤ) * h4 + (-1 : ℤ) * h5
  have hzero : x 3 - x 2 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction010 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 8 = 2 * x 4)
    (h2 : x 2 + x 7 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 0 + x 11 = 2 * x 6)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 3 + x 8 = 2 * x 6)
    (h8 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (3 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (-2 : ℤ) * h2 + (-2 : ℤ) * h3 + (2 : ℤ) * h4 + (1 : ℤ) * h5 + (2 : ℤ) * h6 + (-4 : ℤ) * h7 + (-1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction011 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 2 + x 7 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 0 + x 11 = 2 * x 6)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 4 + x 8 = 2 * x 6)
    (h8 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (2 : ℤ) * h2 + (2 : ℤ) * h3 + (-2 : ℤ) * h4 + (-1 : ℤ) * h5 + (-2 : ℤ) * h6 + (2 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction012 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 2 + x 7 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 0 + x 11 = 2 * x 6)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 5 + x 8 = 2 * x 6)
    (h8 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (2 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (2 : ℤ) * h2 + (3 : ℤ) * h3 + (-2 : ℤ) * h4 + (-1 : ℤ) * h5 + (-3 : ℤ) * h6 + (2 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction013 (x : ℕ → ℤ)
    (h0 : x 1 + x 4 = 2 * x 3)
    (h1 : x 0 + x 9 = 2 * x 4)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 5 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (5 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (-1 : ℤ) * h1 + (2 : ℤ) * h2 + (-2 : ℤ) * h3 + (-4 : ℤ) * h4 + (1 : ℤ) * h5 + (2 : ℤ) * h6 + (4 : ℤ) * h7 + (-4 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction014 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 4)
    (h1 : x 2 + x 5 = 2 * x 4)
    (h2 : x 0 + x 10 = 2 * x 5)
    (h3 : x 1 + x 9 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 4 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (-2 : ℤ) * h1 + (-2 : ℤ) * h2 + (-1 : ℤ) * h3 + (2 : ℤ) * h4 + (2 : ℤ) * h5 + (-2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction015 (x : ℕ → ℤ)
    (h0 : x 0 + x 7 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 1 + x 9 = 2 * x 5)
    (h5 : x 0 + x 11 = 2 * x 6)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-1 : ℤ) * h2 + (-1 : ℤ) * h3 + (1 : ℤ) * h4 + (-1 : ℤ) * h5 + (1 : ℤ) * h6 + (1 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction016 (x : ℕ → ℤ)
    (h0 : x 1 + x 6 = 2 * x 4)
    (h1 : x 2 + x 5 = 2 * x 4)
    (h2 : x 0 + x 10 = 2 * x 5)
    (h3 : x 1 + x 9 = 2 * x 5)
    (h4 : x 1 + x 10 = 2 * x 6)
    (h5 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (-1 : ℤ) * h2 + (2 : ℤ) * h3 + (1 : ℤ) * h4 + (-2 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction017 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 2 + x 5 = 2 * x 4)
    (h4 : x 1 + x 9 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-3 : ℤ) * h2 + (2 : ℤ) * h3 + (3 : ℤ) * h4 + (-2 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction018 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 2 + x 6 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (-4 : ℤ) * h2 + (4 : ℤ) * h3 + (2 : ℤ) * h4 + (7 : ℤ) * h5 + (-6 : ℤ) * h6 + (-7 : ℤ) * h7 + (4 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction019 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-1 : ℤ) * h2 + (-2 : ℤ) * h3 + (2 : ℤ) * h4 + (-2 : ℤ) * h5 + (3 : ℤ) * h6 + (2 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction020 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (2 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-3 : ℤ) * h2 + (2 : ℤ) * h3 + (-1 : ℤ) * h4 + (3 : ℤ) * h5 + (-2 : ℤ) * h6 + (1 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction021 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (2 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-1 : ℤ) * h2 + (-2 : ℤ) * h3 + (2 : ℤ) * h4 + (-3 : ℤ) * h5 + (3 : ℤ) * h6 + (3 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction022 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 2 + x 7 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 0 + x 11 = 2 * x 6)
    (h8 : x 1 + x 10 = 2 * x 6)
    (h9 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (3 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-3 : ℤ) * h2 + (2 : ℤ) * h3 + (-1 : ℤ) * h4 + (3 : ℤ) * h5 + (-2 : ℤ) * h6 + (-1 : ℤ) * h7 + (1 : ℤ) * h8 + (1 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction023 (x : ℕ → ℤ)
    (h0 : x 0 + x 6 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (-1 : ℤ) * h3 + (1 : ℤ) * h4 + (-1 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction024 (x : ℕ → ℤ)
    (h0 : x 1 + x 5 = 2 * x 3)
    (h1 : x 1 + x 8 = 2 * x 4)
    (h2 : x 2 + x 5 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (2 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (1 : ℤ) * h1 + (-1 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (2 : ℤ) * h5 + (-2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction025 (x : ℕ → ℤ)
    (h0 : x 0 + x 7 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 3 + x 9 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (2 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (3 : ℤ) * h1 + (2 : ℤ) * h2 + (-1 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5 + (-2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction026 (x : ℕ → ℤ)
    (h0 : x 0 + x 7 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 4 + x 9 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (3 : ℤ) * h2 + (-2 : ℤ) * h3 + (-2 : ℤ) * h4 + (-1 : ℤ) * h5 + (2 : ℤ) * h6 + (-2 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction027 (x : ℕ → ℤ)
    (h0 : x 0 + x 7 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 2 + x 5 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 6 + x 8 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (2 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (-2 : ℤ) * h5 + (2 : ℤ) * h6 + (-1 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction028 (x : ℕ → ℤ)
    (h0 : x 1 + x 5 = 2 * x 3)
    (h1 : x 1 + x 8 = 2 * x 4)
    (h2 : x 2 + x 6 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (3 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (-2 : ℤ) * h2 + (-3 : ℤ) * h3 + (2 : ℤ) * h4 + (3 : ℤ) * h5 + (-4 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction029 (x : ℕ → ℤ)
    (h0 : x 0 + x 7 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 3 + x 9 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (3 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-8 : ℤ) * h0 + (6 : ℤ) * h1 + (4 : ℤ) * h2 + (-2 : ℤ) * h3 + (-2 : ℤ) * h4 + (1 : ℤ) * h5 + (2 : ℤ) * h6 + (-1 : ℤ) * h7 + (-4 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction030 (x : ℕ → ℤ)
    (h0 : x 0 + x 7 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 5 + x 8 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (2 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (-2 : ℤ) * h5 + (2 : ℤ) * h6 + (-1 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated left-gap collision. -/
theorem reflectObstruction031 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 4)
    (h1 : x 0 + x 10 = 2 * x 5)
    (h2 : x 1 + x 9 = 2 * x 5)
    (h3 : x 1 + x 10 = 2 * x 6)
    : x 4 - x 0 = x 6 - x 1 := by
  have he : (2 : ℤ) * (x 4 - x 0 - (x 6 - x 1)) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-1 : ℤ) * h1 + (1 : ℤ) * h2 + (1 : ℤ) * h3
  have hzero : x 4 - x 0 - (x 6 - x 1) = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction032 (x : ℕ → ℤ)
    (h0 : x 1 + x 5 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 5 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 4 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (1 : ℤ) * h1 + (1 : ℤ) * h2 + (-1 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5 + (-1 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction033 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 2 + x 8 = 2 * x 5)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-1 : ℤ) * h1 + (2 : ℤ) * h2 + (2 : ℤ) * h3 + (-1 : ℤ) * h4 + (-1 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction034 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-2 : ℤ) * h2 + (2 : ℤ) * h3 + (-3 : ℤ) * h4 + (2 : ℤ) * h5 + (3 : ℤ) * h6 + (-2 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction035 (x : ℕ → ℤ)
    (h0 : x 1 + x 5 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 1 + x 9 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (-1 : ℤ) * h3 + (1 : ℤ) * h4 + (-1 : ℤ) * h5 + (1 : ℤ) * h6 + (-1 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction036 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 9 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 6 = 2 * x 4)
    (h6 : x 0 + x 10 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (-2 : ℤ) * h1 + (4 : ℤ) * h2 + (2 : ℤ) * h3 + (2 : ℤ) * h4 + (-2 : ℤ) * h5 + (-1 : ℤ) * h6 + (1 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction037 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 9 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 6 = 2 * x 4)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (-2 : ℤ) * h1 + (6 : ℤ) * h2 + (3 : ℤ) * h3 + (4 : ℤ) * h4 + (-4 : ℤ) * h5 + (-1 : ℤ) * h6 + (-2 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction038 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 1 + x 10 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (2 : ℤ) * h3 + (-2 : ℤ) * h4 + (-1 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction039 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (-2 : ℤ) * h1 + (-1 : ℤ) * h2 + (-2 : ℤ) * h3 + (2 : ℤ) * h4 + (2 : ℤ) * h5 + (-2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction040 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 5 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 2 + x 10 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (-4 : ℤ) * h1 + (6 : ℤ) * h2 + (5 : ℤ) * h3 + (-2 : ℤ) * h4 + (1 : ℤ) * h5 + (-3 : ℤ) * h6 + (-1 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction041 (x : ℕ → ℤ)
    (h0 : x 1 + x 5 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 1 + x 9 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (-1 : ℤ) * h2 + (2 : ℤ) * h3 + (1 : ℤ) * h4 + (-2 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction042 (x : ℕ → ℤ)
    (h0 : x 1 + x 5 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 1 + x 9 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (-1 : ℤ) * h2 + (3 : ℤ) * h3 + (1 : ℤ) * h4 + (-3 : ℤ) * h5 + (1 : ℤ) * h6 + (-1 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction043 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 4 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-2 : ℤ) * h1 + (3 : ℤ) * h2 + (3 : ℤ) * h3 + (-2 : ℤ) * h4 + (-1 : ℤ) * h5 + (-1 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction044 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (-2 : ℤ) * h1 + (4 : ℤ) * h2 + (4 : ℤ) * h3 + (-2 : ℤ) * h4 + (1 : ℤ) * h5 + (-2 : ℤ) * h6 + (-1 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction045 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 0 + x 11 = 2 * x 6)
    (h8 : x 1 + x 10 = 2 * x 6)
    (h9 : x 1 + x 11 = 2 * x 7)
    (h10 : x 3 + x 9 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (3 : ℤ) * h0 + (-2 : ℤ) * h1 + (-2 : ℤ) * h2 + (-3 : ℤ) * h3 + (2 : ℤ) * h4 + (-2 : ℤ) * h5 + (2 : ℤ) * h6 + (-2 : ℤ) * h7 + (2 : ℤ) * h8 + (2 : ℤ) * h9 + (-2 : ℤ) * h10
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction046 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 5)
    (h3 : x 0 + x 11 = 2 * x 6)
    (h4 : x 1 + x 10 = 2 * x 6)
    (h5 : x 1 + x 11 = 2 * x 7)
    (h6 : x 5 + x 8 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-1 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (2 : ℤ) * h5 + (-2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated left-gap collision. -/
theorem reflectObstruction047 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    : x 3 - x 0 = x 5 - x 1 := by
  have he : (2 : ℤ) * (x 3 - x 0 - (x 5 - x 1)) = 0 := by
    linear_combination (-3 : ℤ) * h0 + (2 : ℤ) * h1 + (3 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (-1 : ℤ) * h5
  have hzero : x 3 - x 0 - (x 5 - x 1) = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction048 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 0 + x 11 = 2 * x 6)
    (h8 : x 1 + x 10 = 2 * x 6)
    (h9 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (2 : ℤ) * h1 + (-4 : ℤ) * h2 + (-4 : ℤ) * h3 + (2 : ℤ) * h4 + (-2 : ℤ) * h5 + (2 : ℤ) * h6 + (-1 : ℤ) * h7 + (2 : ℤ) * h8 + (1 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction049 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 9 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (4 : ℤ) * h1 + (-2 : ℤ) * h2 + (1 : ℤ) * h3 + (-2 : ℤ) * h4 + (-3 : ℤ) * h5 + (2 : ℤ) * h6 + (2 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction050 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (3 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (10 : ℤ) * h1 + (-6 : ℤ) * h2 + (1 : ℤ) * h3 + (-4 : ℤ) * h4 + (-6 : ℤ) * h5 + (4 : ℤ) * h6 + (-1 : ℤ) * h7 + (6 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction051 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 9 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 6 = 2 * x 4)
    (h6 : x 0 + x 11 = 2 * x 6)
    (h7 : x 1 + x 11 = 2 * x 7)
    (h8 : x 3 + x 9 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-2 : ℤ) * h1 + (2 : ℤ) * h2 + (2 : ℤ) * h3 + (1 : ℤ) * h4 + (-2 : ℤ) * h5 + (-2 : ℤ) * h6 + (2 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated left-gap collision. -/
theorem reflectObstruction052 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 0 + x 11 = 2 * x 6)
    (h5 : x 1 + x 11 = 2 * x 7)
    : x 3 - x 0 = x 7 - x 2 := by
  have he : (2 : ℤ) * (x 3 - x 0 - (x 7 - x 2)) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-2 : ℤ) * h1 + (2 : ℤ) * h2 + (1 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5
  have hzero : x 3 - x 0 - (x 7 - x 2) = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction053 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-2 : ℤ) * h1 + (2 : ℤ) * h2 + (3 : ℤ) * h3 + (-2 : ℤ) * h4 + (-2 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction054 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 0 + x 11 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 1 + x 11 = 2 * x 7)
    (h8 : x 2 + x 10 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (3 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (-1 : ℤ) * h5 + (-1 : ℤ) * h6 + (-1 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction055 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 9 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (-4 : ℤ) * h1 + (2 : ℤ) * h2 + (-2 : ℤ) * h3 + (3 : ℤ) * h4 + (2 : ℤ) * h5 + (-2 : ℤ) * h6 + (-2 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction056 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 10 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-3 : ℤ) * h2 + (1 : ℤ) * h3 + (2 : ℤ) * h4 + (3 : ℤ) * h5 + (-3 : ℤ) * h6 + (-1 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction057 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 7 = 2 * x 4)
    (h6 : x 0 + x 11 = 2 * x 5)
    (h7 : x 2 + x 8 = 2 * x 5)
    (h8 : x 1 + x 10 = 2 * x 6)
    (h9 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (-2 : ℤ) * h1 + (6 : ℤ) * h2 + (1 : ℤ) * h3 + (6 : ℤ) * h4 + (-4 : ℤ) * h5 + (2 : ℤ) * h6 + (-2 : ℤ) * h7 + (-1 : ℤ) * h8 + (-2 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction058 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-4 : ℤ) * h1 + (4 : ℤ) * h2 + (4 : ℤ) * h3 + (-2 : ℤ) * h4 + (1 : ℤ) * h5 + (-2 : ℤ) * h6 + (-2 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction059 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 4 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-6 : ℤ) * h1 + (7 : ℤ) * h2 + (6 : ℤ) * h3 + (-4 : ℤ) * h4 + (1 : ℤ) * h5 + (-3 : ℤ) * h6 + (-3 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction060 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 2 + x 8 = 2 * x 5)
    (h8 : x 1 + x 10 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (6 : ℤ) * h1 + (-8 : ℤ) * h2 + (-6 : ℤ) * h3 + (2 : ℤ) * h4 + (-3 : ℤ) * h5 + (-2 : ℤ) * h6 + (6 : ℤ) * h7 + (3 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction061 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (-3 : ℤ) * h1 + (2 : ℤ) * h2 + (1 : ℤ) * h3 + (-2 : ℤ) * h4 + (2 : ℤ) * h5 + (2 : ℤ) * h6 + (-3 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction062 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (2 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (2 : ℤ) * h1 + (-4 : ℤ) * h2 + (-2 : ℤ) * h3 + (-3 : ℤ) * h4 + (-1 : ℤ) * h5 + (4 : ℤ) * h6 + (3 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction063 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 4 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (2 : ℤ) * h1 + (-3 : ℤ) * h2 + (-2 : ℤ) * h3 + (-2 : ℤ) * h4 + (-1 : ℤ) * h5 + (3 : ℤ) * h6 + (2 : ℤ) * h7 + (-1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction064 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 5 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (2 : ℤ) * h1 + (-4 : ℤ) * h2 + (-2 : ℤ) * h3 + (-3 : ℤ) * h4 + (-2 : ℤ) * h5 + (4 : ℤ) * h6 + (3 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction065 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (6 : ℤ) * h1 + (-2 : ℤ) * h2 + (3 : ℤ) * h3 + (-4 : ℤ) * h4 + (-2 : ℤ) * h5 + (-3 : ℤ) * h6 + (6 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction066 (x : ℕ → ℤ)
    (h0 : x 1 + x 6 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (2 : ℤ) * h1 + (-1 : ℤ) * h2 + (4 : ℤ) * h3 + (-2 : ℤ) * h4 + (1 : ℤ) * h5 + (-4 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction067 (x : ℕ → ℤ)
    (h0 : x 1 + x 6 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 0 + x 11 = 2 * x 6)
    (h4 : x 1 + x 10 = 2 * x 6)
    (h5 : x 1 + x 11 = 2 * x 7)
    (h6 : x 2 + x 10 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (2 : ℤ) * h5 + (-2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction068 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 0 + x 11 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 1 + x 11 = 2 * x 7)
    (h9 : x 3 + x 9 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (4 : ℤ) * h0 + (-6 : ℤ) * h1 + (-1 : ℤ) * h2 + (-4 : ℤ) * h3 + (2 : ℤ) * h4 + (-4 : ℤ) * h5 + (4 : ℤ) * h6 + (1 : ℤ) * h7 + (4 : ℤ) * h8 + (-4 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction069 (x : ℕ → ℤ)
    (h0 : x 1 + x 6 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 0 + x 11 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 1 + x 11 = 2 * x 7)
    (h9 : x 5 + x 8 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (3 : ℤ) * h2 + (2 : ℤ) * h3 + (-4 : ℤ) * h4 + (-4 : ℤ) * h5 + (2 : ℤ) * h6 + (-3 : ℤ) * h7 + (4 : ℤ) * h8 + (-4 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated left-gap collision. -/
theorem reflectObstruction070 (x : ℕ → ℤ)
    (h0 : x 1 + x 6 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 0 + x 11 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 1 + x 11 = 2 * x 7)
    : x 3 - x 0 = x 7 - x 1 := by
  have he : (2 : ℤ) * (x 3 - x 0 - (x 7 - x 1)) = 0 := by
    linear_combination (1 : ℤ) * h0 + (-2 : ℤ) * h1 + (-1 : ℤ) * h2 + (-1 : ℤ) * h3 + (1 : ℤ) * h4 + (-1 : ℤ) * h5 + (1 : ℤ) * h6 + (1 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 3 - x 0 - (x 7 - x 1) = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction071 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-2 : ℤ) * h2 + (-3 : ℤ) * h3 + (2 : ℤ) * h4 + (-2 : ℤ) * h5 + (2 : ℤ) * h6 + (3 : ℤ) * h7 + (-4 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction072 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 7 = 2 * x 4)
    (h6 : x 0 + x 11 = 2 * x 5)
    (h7 : x 1 + x 9 = 2 * x 5)
    (h8 : x 2 + x 8 = 2 * x 5)
    (h9 : x 1 + x 10 = 2 * x 6)
    (h10 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (4 : ℤ) * h0 + (6 : ℤ) * h1 + (-10 : ℤ) * h2 + (-3 : ℤ) * h3 + (-6 : ℤ) * h4 + (4 : ℤ) * h5 + (-2 : ℤ) * h6 + (-4 : ℤ) * h7 + (6 : ℤ) * h8 + (3 : ℤ) * h9 + (2 : ℤ) * h10
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction073 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 5 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (3 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (-1 : ℤ) * h5 + (-1 : ℤ) * h6 + (-1 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction074 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 0 + x 11 = 2 * x 6)
    (h8 : x 1 + x 10 = 2 * x 6)
    (h9 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (1 : ℤ) * h1 + (-2 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (-1 : ℤ) * h5 + (1 : ℤ) * h6 + (-1 : ℤ) * h7 + (1 : ℤ) * h8 + (1 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction075 (x : ℕ → ℤ)
    (h0 : x 1 + x 7 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 2 + x 10 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-1 : ℤ) * h2 + (-1 : ℤ) * h3 + (1 : ℤ) * h4 + (1 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction076 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (2 : ℤ) * h3 + (-2 : ℤ) * h4 + (-1 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction077 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (3 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (1 : ℤ) * h2 + (5 : ℤ) * h3 + (-4 : ℤ) * h4 + (-1 : ℤ) * h5 + (-1 : ℤ) * h6 + (-1 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction078 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-3 : ℤ) * h0 + (2 : ℤ) * h1 + (2 : ℤ) * h2 + (3 : ℤ) * h3 + (-4 : ℤ) * h4 + (-2 : ℤ) * h5 + (2 : ℤ) * h6 + (-2 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction079 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 1 + x 9 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 0 + x 11 = 2 * x 6)
    (h7 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (2 : ℤ) * h2 + (-2 : ℤ) * h3 + (-2 : ℤ) * h4 + (2 : ℤ) * h5 + (-1 : ℤ) * h6 + (1 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction080 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 9 = 2 * x 6)
    (h5 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (-2 : ℤ) * h1 + (-2 : ℤ) * h2 + (1 : ℤ) * h3 + (2 : ℤ) * h4 + (-2 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction081 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 9 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 7 = 2 * x 4)
    (h6 : x 0 + x 11 = 2 * x 6)
    (h7 : x 2 + x 9 = 2 * x 6)
    (h8 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (1 : ℤ) * h1 + (-2 : ℤ) * h2 + (-1 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5 + (-1 : ℤ) * h6 + (1 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction082 (x : ℕ → ℤ)
    (h0 : x 1 + x 7 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 10 = 2 * x 6)
    (h4 : x 2 + x 9 = 2 * x 6)
    (h5 : x 2 + x 10 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-1 : ℤ) * h2 + (-1 : ℤ) * h3 + (1 : ℤ) * h4 + (1 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction083 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (1 : ℤ) * h3 + (-2 : ℤ) * h4 + (-1 : ℤ) * h5 + (1 : ℤ) * h6 + (-1 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction084 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 5 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (3 : ℤ) * h2 + (3 : ℤ) * h3 + (-4 : ℤ) * h4 + (1 : ℤ) * h5 + (-3 : ℤ) * h6 + (-3 : ℤ) * h7 + (3 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction085 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 2 + x 4 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 1 + x 9 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (4 : ℤ) * h0 + (-6 : ℤ) * h1 + (-5 : ℤ) * h2 + (2 : ℤ) * h3 + (-4 : ℤ) * h4 + (4 : ℤ) * h5 + (5 : ℤ) * h6 + (-4 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction086 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 6 = 2 * x 4)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 2 + x 8 = 2 * x 5)
    (h8 : x 0 + x 11 = 2 * x 6)
    (h9 : x 1 + x 10 = 2 * x 6)
    (h10 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (2 : ℤ) * h1 + (-4 : ℤ) * h2 + (-2 : ℤ) * h3 + (-2 : ℤ) * h4 + (2 : ℤ) * h5 + (-2 : ℤ) * h6 + (2 : ℤ) * h7 + (-1 : ℤ) * h8 + (2 : ℤ) * h9 + (1 : ℤ) * h10
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction087 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 6 = 2 * x 4)
    (h6 : x 0 + x 11 = 2 * x 5)
    (h7 : x 1 + x 9 = 2 * x 5)
    (h8 : x 2 + x 8 = 2 * x 5)
    (h9 : x 1 + x 10 = 2 * x 6)
    (h10 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (4 : ℤ) * h1 + (-6 : ℤ) * h2 + (-1 : ℤ) * h3 + (-4 : ℤ) * h4 + (2 : ℤ) * h5 + (-2 : ℤ) * h6 + (-2 : ℤ) * h7 + (4 : ℤ) * h8 + (1 : ℤ) * h9 + (2 : ℤ) * h10
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction088 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 7 = 2 * x 4)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 2 + x 8 = 2 * x 5)
    (h8 : x 1 + x 10 = 2 * x 6)
    (h9 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (3 : ℤ) * h0 + (-1 : ℤ) * h1 + (-4 : ℤ) * h2 + (-4 : ℤ) * h3 + (1 : ℤ) * h4 + (1 : ℤ) * h5 + (-3 : ℤ) * h6 + (3 : ℤ) * h7 + (4 : ℤ) * h8 + (-4 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction089 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 7 = 2 * x 4)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 2 + x 8 = 2 * x 5)
    (h8 : x 0 + x 11 = 2 * x 6)
    (h9 : x 1 + x 10 = 2 * x 6)
    (h10 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (1 : ℤ) * h1 + (-2 : ℤ) * h2 + (-1 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5 + (-1 : ℤ) * h6 + (1 : ℤ) * h7 + (-1 : ℤ) * h8 + (1 : ℤ) * h9 + (1 : ℤ) * h10
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction090 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 4 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 0 + x 11 = 2 * x 5)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 2 + x 8 = 2 * x 5)
    (h8 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (3 : ℤ) * h1 + (-4 : ℤ) * h2 + (-3 : ℤ) * h3 + (1 : ℤ) * h4 + (-2 : ℤ) * h5 + (-1 : ℤ) * h6 + (3 : ℤ) * h7 + (2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction091 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 5 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (2 : ℤ) * h2 + (-2 : ℤ) * h3 + (1 : ℤ) * h4 + (-1 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction092 (x : ℕ → ℤ)
    (h0 : x 1 + x 6 = 2 * x 3)
    (h1 : x 2 + x 5 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 5)
    (h3 : x 1 + x 9 = 2 * x 5)
    (h4 : x 1 + x 10 = 2 * x 6)
    (h5 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (-1 : ℤ) * h2 + (2 : ℤ) * h3 + (1 : ℤ) * h4 + (-2 : ℤ) * h5
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction093 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-1 : ℤ) * h1 + (2 : ℤ) * h2 + (1 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5 + (-1 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction094 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-2 : ℤ) * h2 + (-3 : ℤ) * h3 + (2 : ℤ) * h4 + (3 : ℤ) * h5 + (-4 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction095 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 4 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (2 : ℤ) * h1 + (2 : ℤ) * h2 + (2 : ℤ) * h3 + (3 : ℤ) * h4 + (-2 : ℤ) * h5 + (-3 : ℤ) * h6 + (4 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction096 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 6 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 5)
    (h3 : x 1 + x 10 = 2 * x 6)
    (h4 : x 5 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (-1 : ℤ) * h3 + (2 : ℤ) * h4
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction097 (x : ℕ → ℤ)
    (h0 : x 1 + x 6 = 2 * x 3)
    (h1 : x 2 + x 5 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 1 + x 9 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (-1 : ℤ) * h2 + (1 : ℤ) * h3 + (2 : ℤ) * h4 + (-1 : ℤ) * h5 + (-1 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction098 (x : ℕ → ℤ)
    (h0 : x 1 + x 6 = 2 * x 3)
    (h1 : x 2 + x 5 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 1 + x 9 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (-1 : ℤ) * h2 + (1 : ℤ) * h3 + (3 : ℤ) * h4 + (-1 : ℤ) * h5 + (1 : ℤ) * h6 + (-3 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction099 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 4 + x 8 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-1 : ℤ) * h1 + (2 : ℤ) * h2 + (2 : ℤ) * h3 + (-3 : ℤ) * h4 + (1 : ℤ) * h5 + (-2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated left-gap collision. -/
theorem reflectObstruction100 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 7 = 2 * x 4)
    (h4 : x 2 + x 8 = 2 * x 5)
    : x 3 - x 0 = x 5 - x 1 := by
  have he : (2 : ℤ) * (x 3 - x 0 - (x 5 - x 1)) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (1 : ℤ) * h1 + (1 : ℤ) * h2 + (-1 : ℤ) * h3 + (1 : ℤ) * h4
  have hzero : x 3 - x 0 - (x 5 - x 1) = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction101 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 5 = 2 * x 3)
    (h2 : x 0 + x 9 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (1 : ℤ) * h3 + (-2 : ℤ) * h4 + (1 : ℤ) * h5 + (-1 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction102 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 2 + x 5 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (3 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (1 : ℤ) * h2 + (3 : ℤ) * h3 + (-4 : ℤ) * h4 + (1 : ℤ) * h5 + (1 : ℤ) * h6 + (-1 : ℤ) * h7 + (-1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated left-gap collision. -/
theorem reflectObstruction103 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 2 + x 8 = 2 * x 5)
    : x 3 - x 0 = x 7 - x 2 := by
  have he : (2 : ℤ) * (x 3 - x 0 - (x 7 - x 2)) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (-1 : ℤ) * h1 + (2 : ℤ) * h2 + (1 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5
  have hzero : x 3 - x 0 - (x 7 - x 2) = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction104 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 2 + x 5 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 6 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 2 + x 8 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (2 : ℤ) * h0 + (-2 : ℤ) * h1 + (-2 : ℤ) * h2 + (2 : ℤ) * h3 + (-3 : ℤ) * h4 + (2 : ℤ) * h5 + (3 : ℤ) * h6 + (-2 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction105 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 1 + x 8 = 2 * x 4)
    (h3 : x 2 + x 7 = 2 * x 4)
    (h4 : x 0 + x 10 = 2 * x 5)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (1 : ℤ) * h0 + (-1 : ℤ) * h1 + (-1 : ℤ) * h2 + (1 : ℤ) * h3 + (-2 : ℤ) * h4 + (1 : ℤ) * h5 + (1 : ℤ) * h6 + (2 : ℤ) * h7 + (-2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction106 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 2 + x 5 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 6 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 2 + x 9 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (4 : ℤ) * h1 + (3 : ℤ) * h2 + (1 : ℤ) * h3 + (-4 : ℤ) * h4 + (3 : ℤ) * h5 + (-1 : ℤ) * h6 + (-3 : ℤ) * h7 + (1 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction107 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 7 = 2 * x 4)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 2 + x 8 = 2 * x 5)
    (h8 : x 0 + x 11 = 2 * x 6)
    (h9 : x 1 + x 10 = 2 * x 6)
    (h10 : x 1 + x 11 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (3 : ℤ) * h0 + (1 : ℤ) * h1 + (-4 : ℤ) * h2 + (-2 : ℤ) * h3 + (-1 : ℤ) * h4 + (3 : ℤ) * h5 + (-3 : ℤ) * h6 + (1 : ℤ) * h7 + (-2 : ℤ) * h8 + (2 : ℤ) * h9 + (2 : ℤ) * h10
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction108 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 4 + x 8 = 2 * x 7)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-1 : ℤ) * h0 + (-3 : ℤ) * h1 + (4 : ℤ) * h2 + (3 : ℤ) * h3 + (-5 : ℤ) * h4 + (1 : ℤ) * h5 + (1 : ℤ) * h6 + (-4 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated left-gap collision. -/
theorem reflectObstruction109 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 5 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 1 + x 9 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    : x 3 - x 0 = x 7 - x 1 := by
  have he : (2 : ℤ) * (x 3 - x 0 - (x 7 - x 1)) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (-1 : ℤ) * h1 + (2 : ℤ) * h2 + (1 : ℤ) * h3 + (-1 : ℤ) * h4 + (2 : ℤ) * h5 + (-1 : ℤ) * h6
  have hzero : x 3 - x 0 - (x 7 - x 1) = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction110 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 6 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (1 : ℤ) * h1 + (2 : ℤ) * h2 + (1 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5 + (-1 : ℤ) * h6 + (-1 : ℤ) * h7 + (2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction111 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 6 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 2 + x 8 = 2 * x 5)
    (h7 : x 1 + x 10 = 2 * x 6)
    (h8 : x 4 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (2 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-3 : ℤ) * h0 + (1 : ℤ) * h1 + (2 : ℤ) * h2 + (2 : ℤ) * h3 + (-1 : ℤ) * h4 + (1 : ℤ) * h5 + (-1 : ℤ) * h6 + (-1 : ℤ) * h7 + (2 : ℤ) * h8
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction112 (x : ℕ → ℤ)
    (h0 : x 0 + x 8 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 6 = 2 * x 3)
    (h3 : x 1 + x 8 = 2 * x 4)
    (h4 : x 2 + x 7 = 2 * x 4)
    (h5 : x 0 + x 10 = 2 * x 5)
    (h6 : x 1 + x 10 = 2 * x 6)
    (h7 : x 5 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (3 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-4 : ℤ) * h0 + (2 : ℤ) * h1 + (2 : ℤ) * h2 + (2 : ℤ) * h3 + (-2 : ℤ) * h4 + (1 : ℤ) * h5 + (-1 : ℤ) * h6 + (2 : ℤ) * h7
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction113 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 6 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 7 = 2 * x 4)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 2 + x 8 = 2 * x 5)
    (h8 : x 1 + x 10 = 2 * x 6)
    (h9 : x 3 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-3 : ℤ) * h0 + (1 : ℤ) * h1 + (4 : ℤ) * h2 + (2 : ℤ) * h3 + (-1 : ℤ) * h4 + (-1 : ℤ) * h5 + (3 : ℤ) * h6 + (-3 : ℤ) * h7 + (-2 : ℤ) * h8 + (4 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction114 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 2 + x 6 = 2 * x 3)
    (h2 : x 0 + x 10 = 2 * x 4)
    (h3 : x 1 + x 9 = 2 * x 5)
    (h4 : x 2 + x 8 = 2 * x 5)
    (h5 : x 1 + x 10 = 2 * x 6)
    (h6 : x 4 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (1 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-2 : ℤ) * h0 + (2 : ℤ) * h1 + (1 : ℤ) * h2 + (2 : ℤ) * h3 + (-2 : ℤ) * h4 + (-1 : ℤ) * h5 + (2 : ℤ) * h6
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

/-- Reflection equations force the designated adjacent tie. -/
theorem reflectObstruction115 (x : ℕ → ℤ)
    (h0 : x 0 + x 9 = 2 * x 3)
    (h1 : x 1 + x 7 = 2 * x 3)
    (h2 : x 2 + x 6 = 2 * x 3)
    (h3 : x 0 + x 10 = 2 * x 4)
    (h4 : x 1 + x 8 = 2 * x 4)
    (h5 : x 2 + x 7 = 2 * x 4)
    (h6 : x 1 + x 9 = 2 * x 5)
    (h7 : x 2 + x 8 = 2 * x 5)
    (h8 : x 1 + x 10 = 2 * x 6)
    (h9 : x 5 + x 8 = 2 * x 6)
    : x 1 = x 0 := by
  have he : (3 : ℤ) * (x 1 - x 0) = 0 := by
    linear_combination (-5 : ℤ) * h0 + (1 : ℤ) * h1 + (4 : ℤ) * h2 + (2 : ℤ) * h3 + (-1 : ℤ) * h4 + (-1 : ℤ) * h5 + (5 : ℤ) * h6 + (-3 : ℤ) * h7 + (-2 : ℤ) * h8 + (4 : ℤ) * h9
  have hzero : x 1 - x 0 = 0 := (mul_eq_zero.mp he).resolve_left (by decide)
  omega

#print axioms reflectObstruction000
#print axioms reflectObstruction001
#print axioms reflectObstruction002
#print axioms reflectObstruction003
#print axioms reflectObstruction004
#print axioms reflectObstruction005
#print axioms reflectObstruction006
#print axioms reflectObstruction007
#print axioms reflectObstruction008
#print axioms reflectObstruction009
#print axioms reflectObstruction010
#print axioms reflectObstruction011
#print axioms reflectObstruction012
#print axioms reflectObstruction013
#print axioms reflectObstruction014
#print axioms reflectObstruction015
#print axioms reflectObstruction016
#print axioms reflectObstruction017
#print axioms reflectObstruction018
#print axioms reflectObstruction019
#print axioms reflectObstruction020
#print axioms reflectObstruction021
#print axioms reflectObstruction022
#print axioms reflectObstruction023
#print axioms reflectObstruction024
#print axioms reflectObstruction025
#print axioms reflectObstruction026
#print axioms reflectObstruction027
#print axioms reflectObstruction028
#print axioms reflectObstruction029
#print axioms reflectObstruction030
#print axioms reflectObstruction031
#print axioms reflectObstruction032
#print axioms reflectObstruction033
#print axioms reflectObstruction034
#print axioms reflectObstruction035
#print axioms reflectObstruction036
#print axioms reflectObstruction037
#print axioms reflectObstruction038
#print axioms reflectObstruction039
#print axioms reflectObstruction040
#print axioms reflectObstruction041
#print axioms reflectObstruction042
#print axioms reflectObstruction043
#print axioms reflectObstruction044
#print axioms reflectObstruction045
#print axioms reflectObstruction046
#print axioms reflectObstruction047
#print axioms reflectObstruction048
#print axioms reflectObstruction049
#print axioms reflectObstruction050
#print axioms reflectObstruction051
#print axioms reflectObstruction052
#print axioms reflectObstruction053
#print axioms reflectObstruction054
#print axioms reflectObstruction055
#print axioms reflectObstruction056
#print axioms reflectObstruction057
#print axioms reflectObstruction058
#print axioms reflectObstruction059
#print axioms reflectObstruction060
#print axioms reflectObstruction061
#print axioms reflectObstruction062
#print axioms reflectObstruction063
#print axioms reflectObstruction064
#print axioms reflectObstruction065
#print axioms reflectObstruction066
#print axioms reflectObstruction067
#print axioms reflectObstruction068
#print axioms reflectObstruction069
#print axioms reflectObstruction070
#print axioms reflectObstruction071
#print axioms reflectObstruction072
#print axioms reflectObstruction073
#print axioms reflectObstruction074
#print axioms reflectObstruction075
#print axioms reflectObstruction076
#print axioms reflectObstruction077
#print axioms reflectObstruction078
#print axioms reflectObstruction079
#print axioms reflectObstruction080
#print axioms reflectObstruction081
#print axioms reflectObstruction082
#print axioms reflectObstruction083
#print axioms reflectObstruction084
#print axioms reflectObstruction085
#print axioms reflectObstruction086
#print axioms reflectObstruction087
#print axioms reflectObstruction088
#print axioms reflectObstruction089
#print axioms reflectObstruction090
#print axioms reflectObstruction091
#print axioms reflectObstruction092
#print axioms reflectObstruction093
#print axioms reflectObstruction094
#print axioms reflectObstruction095
#print axioms reflectObstruction096
#print axioms reflectObstruction097
#print axioms reflectObstruction098
#print axioms reflectObstruction099
#print axioms reflectObstruction100
#print axioms reflectObstruction101
#print axioms reflectObstruction102
#print axioms reflectObstruction103
#print axioms reflectObstruction104
#print axioms reflectObstruction105
#print axioms reflectObstruction106
#print axioms reflectObstruction107
#print axioms reflectObstruction108
#print axioms reflectObstruction109
#print axioms reflectObstruction110
#print axioms reflectObstruction111
#print axioms reflectObstruction112
#print axioms reflectObstruction113
#print axioms reflectObstruction114
#print axioms reflectObstruction115
end Erdos650RegularRank

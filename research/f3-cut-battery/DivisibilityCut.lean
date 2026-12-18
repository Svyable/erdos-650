import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Divisibility cut for the open-3N coverage tree

Window `(k, k+3N)` in relative coordinates `y` (the integer `k + y`).  A label `c`
has the points `y` with `c ∣ k + y`.  The coverage tree records, for each label,
its last point `≤ N`, all its points in `(N, 2N]`, and its first point `> 2N`.

If `a = p * b` then every point of `a` is a point of `b`.  The theorems below show
that the record of `a` sits inside the record of `b` at indices `d + m * p` with
`d ≤ 0`: its last point `≤ N` is at or before the last `b`-point `≤ N`, each middle
point of `a` is a middle point of `b`, consecutive ones are `p` apart in `b`'s list,
and its first point `> 2N` is at or after `b`'s.  These are exactly the conditions
that the C++ `--crt` prune tests.

Scope: integer arithmetic only.  It does not connect to `PacketRules.Model`, whose
blocks do not yet carry the divisibility facts `c ∣ k + x r`.
-/

namespace DivisibilityCut

/-- The `a`-progression through `y0` is the `b`-progression through `z0`,
re-indexed by `m ↦ d + m * p`, with `d ≤ 0`. -/
theorem sub_progression {k N a b y0 z0 p : ℤ} (hab : a = p * b) (hb : 0 < b)
    (hy : a ∣ k + y0) (hz : b ∣ k + z0) (hy0 : y0 ≤ N) (hzN : N < z0 + b) :
    ∃ d : ℤ, d ≤ 0 ∧ ∀ m : ℤ, y0 + m * a = z0 + (d + m * p) * b := by
  have hba : b ∣ a := ⟨p, by rw [hab]; ring⟩
  have hby : b ∣ k + y0 := dvd_trans hba hy
  have hdiff : b ∣ (k + y0) - (k + z0) := dvd_sub hby hz
  obtain ⟨d, hd⟩ := hdiff
  refine ⟨d, ?_, ?_⟩
  · by_contra h
    have h1 : 1 ≤ d := by omega
    have h2 : b * 1 ≤ b * d := mul_le_mul_of_nonneg_left h1 hb.le
    linarith
  · intro m
    rw [hab]
    linear_combination hd

/-- An index `e` whose point lies in `(N, 2N]` is a middle index `1 ≤ e ≤ c` of the
`b`-record, where `z0 ≤ N` is its base and `c` its middle count. -/
theorem middle_index {N b z0 c e : ℤ} (hb : 0 < b) (hz0 : z0 ≤ N)
    (hc : 2 * N < z0 + (c + 1) * b) (h1 : N < z0 + e * b) (h2 : z0 + e * b ≤ 2 * N) :
    1 ≤ e ∧ e ≤ c := by
  constructor
  · by_contra h
    have h3 : e ≤ 0 := by omega
    have h4 : e * b ≤ 0 * b := mul_le_mul_of_nonneg_right h3 hb.le
    linarith
  · by_contra h
    have h3 : c + 1 ≤ e := by omega
    have h4 : (c + 1) * b ≤ e * b := mul_le_mul_of_nonneg_right h3 hb.le
    linarith

/-- An index whose point lies beyond `2N` is at least `c + 1`. -/
theorem back_index {N b z0 c e : ℤ} (hb : 0 < b) (hc : z0 + c * b ≤ 2 * N)
    (h : 2 * N < z0 + e * b) : c + 1 ≤ e := by
  by_contra h'
  have h3 : e ≤ c := by omega
  have h4 : e * b ≤ c * b := mul_le_mul_of_nonneg_right h3 hb.le
  linarith

/-- The divisibility cut.  Records: `a` has base `y0` and middle count `cA`
(points `y0 + m*a`, `1 ≤ m ≤ cA`, in `(N,2N]`, and `y0 + (cA+1)*a > 2N`);
`b` has base `z0` and middle count `cB`.  If `a = p * b`, there is `d ≤ 0` with:
each middle index `m` of `a` lands on the middle index `d + m*p` of `b`, and the
far index `cA + 1` lands at `b`-index at least `cB + 1`. -/
theorem crt_cut {k N a b y0 z0 p cA cB : ℤ} (hab : a = p * b) (hb : 0 < b)
    (hy : a ∣ k + y0) (hz : b ∣ k + z0) (hy0 : y0 ≤ N) (hz0 : z0 ≤ N)
    (hzN : N < z0 + b)
    (hAmid : ∀ m : ℤ, 1 ≤ m → m ≤ cA → N < y0 + m * a ∧ y0 + m * a ≤ 2 * N)
    (hAfar : 2 * N < y0 + (cA + 1) * a)
    (hB1 : z0 + cB * b ≤ 2 * N) (hB2 : 2 * N < z0 + (cB + 1) * b) :
    ∃ d : ℤ, d ≤ 0 ∧
      (∀ m : ℤ, 1 ≤ m → m ≤ cA → 1 ≤ d + m * p ∧ d + m * p ≤ cB) ∧
      cB + 1 ≤ d + (cA + 1) * p := by
  obtain ⟨d, hd, he⟩ := sub_progression (k := k) hab hb hy hz hy0 hzN
  refine ⟨d, hd, ?_, ?_⟩
  · intro m hm1 hm2
    obtain ⟨h1, h2⟩ := hAmid m hm1 hm2
    rw [he m] at h1 h2
    exact middle_index hb hz0 hB2 h1 h2
  · have h := hAfar
    rw [he (cA + 1)] at h
    exact back_index hb hB1 h

/-- Consecutive middle points of `a` are exactly `p` apart in the `b`-record. -/
theorem spacing (d p m : ℤ) : (d + (m + 1) * p) - (d + m * p) = p := by ring

end DivisibilityCut

import Lean
set_option autoImplicit false
set_option warningAsError true

/-!
# Erdős 650 open-3N: middle-third / equal-step-run lemma

The new definition (proper tokens): a **middle-third hit** and an
**equal-step run**. Normalized window `(0, 3N)`, middle third `(N, 2N)`.
Arithmetic progressions have distinct steps `0 < d ≤ N` and arbitrary phase;
scaling clears denominators, so the soundness core is stated over `Int`
and is core-only (no Mathlib import).

This is the soundness lemma under the standalone computational verification
`f₃(m) = m (m ≤ 16)`, `f₃(17) = 16`. It does not by itself replay the
910-profile search; open-3N variant only, original 2N untouched.
-/

namespace MiddleThird

/-- Token 1: a middle-third hit certifies three window points.
`y ∈ (N, 2N)` and `0 < d ≤ N` give `y - d, y, y + d ∈ (0, 3N)`. -/
theorem middle_hit_neighbors {N y d : Int}
    (hy1 : N < y) (hy2 : y < 2 * N) (hd0 : 0 < d) (hdN : d ≤ N) :
    0 < y - d ∧ y - d < 3 * N ∧ 0 < y + d ∧ y + d < 3 * N := by
  omega

/-- Token 2: equal-step runs order the steps. Two `k`-step runs (`k > 0`)
with steps `d, e`: if run A starts no later and ends no earlier than run B,
then `e ≤ d`; strict endpoint trapping gives `e < d`. -/
theorem equal_step_run_compare {k d e sA sB : Int}
    (hk : 0 < k) (hs : sA ≤ sB) (he : sB + k * e ≤ sA + k * d) :
    e ≤ d := by
  apply Classical.byContradiction
  intro h
  have h : d < e := by omega
  have hpos : 0 < k * (e - d) := Int.mul_pos hk (by omega)
  have hexp : k * (e - d) = k * e - k * d := by grind
  omega

theorem equal_step_run_compare_strict {k d e sA sB : Int}
    (hk : 0 < k) (hs : sA ≤ sB) (he : sB + k * e < sA + k * d) :
    e < d := by
  apply Classical.byContradiction
  intro h
  have h : d ≤ e := by omega
  have hnn : 0 ≤ k * (e - d) :=
    Int.mul_nonneg (by omega) (by omega)
  have hexp : k * (e - d) = k * e - k * d := by grind
  omega

/-- A `k`-step run with both endpoints in the middle third spans `< N`. -/
theorem run_span_lt {N k d s : Int}
    (hs1 : N < s) (hs2 : s + k * d < 2 * N) :
    k * d < N := by
  omega

/-- Two middle-third `k`-step runs: `|k(d - e)| < N`, the exact
linear-arithmetic elimination inequality for surviving configurations. -/
theorem two_runs_eliminate {N k d e sA sB : Int}
    (hA1 : N < sA) (hA2 : sA + k * d < 2 * N)
    (hB1 : N < sB) (hB2 : sB + k * e < 2 * N)
    (hkd : 0 ≤ k * d) (hke : 0 ≤ k * e) :
    -N < k * (d - e) ∧ k * (d - e) < N := by
  have h1 : k * d < N := run_span_lt hA1 hA2
  have h2 : k * e < N := run_span_lt hB1 hB2
  have hexp : k * (d - e) = k * d - k * e := by grind
  omega

/-! ## Controls: positive / falsifier / boundary -/

/-- Positive: N=10, d=3, hit 15, neighbors 12 and 18 in (0,30). -/
example : (0:Int) < (15:Int) - 3 ∧ (15:Int) - 3 < 30 ∧ (0:Int) < (15:Int) + 3 ∧ (15:Int) + 3 < 30 :=
  middle_hit_neighbors (N := 10) (y := 15) (d := 3) (by omega) (by omega) (by omega) (by omega)

/-- Falsifier: `d = N` phase-aligned hits only endpoints `N, 2N`, never the
open middle third — the strictness of `N < y < 2N` is load-bearing. -/
example : ¬ ((10 : Int) < 10 ∧ 10 < 20 ∧ (10 : Int) < 20 ∧ 20 < 20) := by omega

/-- Boundary: hit approaching `N` from above, neighbor approaching `0`. -/
example : (0:Int) < (11:Int) - 10 ∧ (11:Int) - 10 < 30 ∧ (0:Int) < (11:Int) + 10 ∧ (11:Int) + 10 < 30 :=
  middle_hit_neighbors (N := 10) (y := 11) (d := 10) (by omega) (by omega) (by omega) (by omega)

/-- Positive: trapped equal-step runs order steps, 2-step runs d=5, e=3. -/
example : (3 : Int) ≤ 5 :=
  equal_step_run_compare (k := 2) (d := 5) (e := 3) (sA := 11) (sB := 12) (by omega) (by omega) (by omega)

/-- Falsifier: reversed trapping would force the false `5 ≤ 3`. -/
example : ¬ ((5 : Int) ≤ 3) := by omega

#print axioms middle_hit_neighbors
#print axioms equal_step_run_compare
#print axioms equal_step_run_compare_strict
#print axioms run_span_lt
#print axioms two_runs_eliminate

end MiddleThird

import Lean
set_option autoImplicit false
set_option warningAsError true

/-!
# Erdős 650 open-3N: uniform period bound wall

PR #170 compactifies a *fixed* label list: Hits is periodic in the offset
with any common multiple of the labels, so the infinite offset quantifier
collapses to `lcm` residues.  PR #171 constrains middle-third equal-step
runs: a `k`-step run in `(N, 2N)` forces `k * d < N`, and two such runs
force `|k (d - e)| < N`.

This module asks whether those two mechanisms yield a *uniform* bound on
the offset-search modulus, independent of the labels.  Verdict:

* **FALSIFIER.**  The joint phase of `{N-1, N}` on a width-`3N` window has
  minimal period `N(N-1)`, which is unbounded and already exceeds `3N`
  for every `N ≥ 5`.  Both labels satisfy `2d ≥ N`, so neither can host a
  2-step middle-third run.  The same evasion holds for every label of the
  17-label open-3N witness (`N = 1811`, every label `> N/2`).
* **THEOREM.**  Combining the two PRs: `k`-middle-active steps obey
  `k * d < N` (at most `⌊(N-1)/k⌋` distinct classes), two of them obey
  `|k(d-e)| < N`, and the joint phase of two positive labels has minimal
  period exactly `lcm`.
* **EXACT WALL.**  A uniform modulus for deciding `f₃` would follow from a
  bound on the joint phase of labels with `k * d ≥ N` (outside the
  middle-third run regime).  PR #170 + PR #171 do not supply that bound.
  This is open-3N standalone scope, not a replay of the 910-profile
  search, and not a Palomar claim.
-/

namespace UniformPeriod

/-! ## Phase = offset residue; occupancy of a width-`W` window -/

/-- Offset residue of label `a`.  Multiples of `a` in `(n, n+W)` are
determined by this residue. -/
def phase (a n : Nat) : Nat := n % a

/-- Joint phase of two labels. -/
def jointPhase (a b n : Nat) : Nat × Nat := (phase a n, phase b n)

/-- `a` divides the window point at relative offset `i`. -/
def occBit (a n i : Nat) : Prop := a ∣ n + i

theorem phase_lt {a n : Nat} (ha : 0 < a) : phase a n < a :=
  Nat.mod_lt n ha

theorem phase_eq_zero_iff {a n : Nat} : phase a n = 0 ↔ a ∣ n :=
  Nat.dvd_iff_mod_eq_zero.symm

/-- Adding a multiple of `a` preserves the phase of `a`. -/
theorem phase_add_mul {a n t : Nat} : phase a (n + a * t) = phase a n := by
  unfold phase
  rw [Nat.add_mul_mod_self_left]

theorem phase_add_of_dvd {a n L : Nat} (h : a ∣ L) :
    phase a (n + L) = phase a n := by
  obtain ⟨t, ht⟩ := h
  rw [ht, phase_add_mul]

/-- If every offset shift by `p` preserves the phase of `a > 0`, then
`a ∣ p`.  Load-bearing: the residue at `n = 0` is `0`. -/
theorem phase_period_dvd {a p : Nat} (_ha : 0 < a)
    (h : ∀ n, phase a (n + p) = phase a n) : a ∣ p := by
  have hp : phase a p = phase a 0 := by
    simpa using h 0
  have h0 : phase a 0 = 0 := Nat.zero_mod a
  exact Nat.dvd_of_mod_eq_zero (hp.trans h0)

/-- Equal phases give identical occupancy bits throughout the window. -/
theorem occ_of_phase_eq {a n n' i : Nat}
    (h : phase a n = phase a n') : occBit a n i ↔ occBit a n' i := by
  unfold occBit
  constructor
  · intro hd
    have : a ∣ n + i := hd
    have hn : n % a = n' % a := h
    have : (n + i) % a = 0 := Nat.mod_eq_zero_of_dvd hd
    have : (n' + i) % a = 0 := by
      rw [Nat.add_mod, ← hn, ← Nat.add_mod]
      exact this
    exact Nat.dvd_of_mod_eq_zero this
  · intro hd
    have hn : n % a = n' % a := h
    have : (n' + i) % a = 0 := Nat.mod_eq_zero_of_dvd hd
    have : (n + i) % a = 0 := by
      rw [Nat.add_mod, hn, ← Nat.add_mod]
      exact this
    exact Nat.dvd_of_mod_eq_zero this

/-- If `a` divides both `n+i` and `n'+i`, the two offsets have the same
phase modulo `a`. -/
theorem phase_eq_of_dvd_add {a n n' i : Nat} (ha : 0 < a)
    (h1 : a ∣ n + i) (h2 : a ∣ n' + i) : n % a = n' % a := by
  have z1 : (n + i) % a = 0 := Nat.mod_eq_zero_of_dvd h1
  have z2 : (n' + i) % a = 0 := Nat.mod_eq_zero_of_dvd h2
  have e1 : (n % a + i % a) % a = 0 := by
    rw [← Nat.add_mod]
    exact z1
  have e2 : (n' % a + i % a) % a = 0 := by
    rw [← Nat.add_mod]
    exact z2
  have hnlt : n % a < a := Nat.mod_lt n ha
  have hn'lt : n' % a < a := Nat.mod_lt n' ha
  have hilt : i % a < a := Nat.mod_lt i ha
  have recover (r : Nat) (hr : r < a) (hz : (r + i % a) % a = 0) :
      r = if i % a = 0 then 0 else a - i % a := by
    split
    · rename_i hi0
      rw [hi0, Nat.add_zero] at hz
      rwa [Nat.mod_eq_of_lt hr] at hz
    · rename_i hi0
      if hs : r + i % a < a then
        have := Nat.mod_eq_of_lt hs
        omega
      else
        have hge : a ≤ r + i % a := Nat.le_of_not_gt hs
        have hmod : (r + i % a) % a = r + i % a - a := by
          rw [Nat.mod_eq_sub_mod hge]
          exact Nat.mod_eq_of_lt (by omega)
        omega
  exact (recover (n % a) hnlt e1).trans (recover (n' % a) hn'lt e2).symm

/-- Width `W ≥ a > 0`: unequal phases produce unequal occupancy.
The next multiple of `a` after `n` sits at relative offset
`a - n%a` (or `a` if `a ∣ n`), which lies in `1 .. a ≤ W`. -/
theorem occ_separates_phase {a W n n' : Nat} (ha : 0 < a) (hW : a ≤ W)
    (hne : phase a n ≠ phase a n') :
    ∃ i, 1 ≤ i ∧ i ≤ W ∧ ¬ (occBit a n i ↔ occBit a n' i) := by
  let i := if n % a = 0 then a else a - n % a
  have hi1 : 1 ≤ i := by
    dsimp [i]
    split
    · exact ha
    · have : n % a < a := Nat.mod_lt n ha
      omega
  have hiW : i ≤ W := by
    dsimp [i]
    split
    · exact hW
    · have : n % a < a := Nat.mod_lt n ha
      omega
  have hdiv : a ∣ n + i := by
    dsimp [i]
    split
    · rename_i hr
      exact Nat.dvd_add (Nat.dvd_of_mod_eq_zero hr) (Nat.dvd_refl a)
    · rename_i hr
      have hmod : (n + (a - n % a)) % a = 0 := by
        have hlt : n % a < a := Nat.mod_lt n ha
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show a - n % a < a by omega)]
        have : n % a + (a - n % a) = a := by omega
        rw [this, Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero hmod
  refine ⟨i, hi1, hiW, ?_⟩
  intro hiff
  have hdiv' : a ∣ n' + i := hiff.mp hdiv
  exact hne (phase_eq_of_dvd_add ha hdiv hdiv')

/-! ## Joint phase period is exactly `lcm` -/

theorem joint_add_of_dvd {a b n L : Nat} (ha : a ∣ L) (hb : b ∣ L) :
    jointPhase a b (n + L) = jointPhase a b n := by
  unfold jointPhase
  rw [phase_add_of_dvd ha, phase_add_of_dvd hb]

theorem joint_add_lcm {a b n : Nat} :
    jointPhase a b (n + a.lcm b) = jointPhase a b n :=
  joint_add_of_dvd (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_right a b)

/-- Any joint-phase period is a multiple of `lcm a b`. -/
theorem joint_period_dvd_lcm {a b p : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ n, jointPhase a b (n + p) = jointPhase a b n) :
    a.lcm b ∣ p := by
  have hA : ∀ n, phase a (n + p) = phase a n := by
    intro n
    exact congrArg Prod.fst (h n)
  have hB : ∀ n, phase b (n + p) = phase b n := by
    intro n
    exact congrArg Prod.snd (h n)
  exact Nat.lcm_dvd (phase_period_dvd ha hA) (phase_period_dvd hb hB)

/-- **Minimal period.**  `lcm a b` is a joint-phase period, and every
joint-phase period is a multiple of it. -/
theorem joint_minimal_period {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (∀ n, jointPhase a b (n + a.lcm b) = jointPhase a b n) ∧
    (∀ p, (∀ n, jointPhase a b (n + p) = jointPhase a b n) → a.lcm b ∣ p) :=
  ⟨fun _ => joint_add_lcm, fun _ hp => joint_period_dvd_lcm ha hb hp⟩

/-! ## Consecutive labels `{N-1, N}`: period `N(N-1)` -/

theorem consecutive_gcd {N : Nat} (hN : 1 ≤ N) : Nat.gcd (N - 1) N = 1 := by
  have hL := Nat.gcd_dvd_left (N - 1) N
  have hR := Nat.gcd_dvd_right (N - 1) N
  have hsub : Nat.gcd (N - 1) N ∣ N - (N - 1) := Nat.dvd_sub hR hL
  have h1 : N - (N - 1) = 1 := by omega
  rw [h1] at hsub
  exact Nat.eq_one_of_dvd_one hsub

theorem consecutive_lcm {N : Nat} (hN : 1 ≤ N) :
    (N - 1).lcm N = (N - 1) * N := by
  have hg := consecutive_gcd hN
  have h := Nat.gcd_mul_lcm (N - 1) N
  rw [hg, Nat.one_mul] at h
  exact h

theorem consecutive_pos {N : Nat} (hN : 2 ≤ N) : 0 < N - 1 ∧ 0 < N := by
  omega

/-- Minimal joint-phase period of `{N-1, N}` is exactly `N(N-1)`. -/
theorem consecutive_minimal_period {N : Nat} (hN : 2 ≤ N) :
    (∀ n, jointPhase (N - 1) N (n + (N - 1) * N) =
      jointPhase (N - 1) N n) ∧
    (∀ p, (∀ n, jointPhase (N - 1) N (n + p) =
      jointPhase (N - 1) N n) → (N - 1) * N ∣ p) := by
  have hp := consecutive_pos hN
  have hl := consecutive_lcm (N := N) (by omega)
  constructor
  · intro n
    have := joint_add_lcm (a := N - 1) (b := N) (n := n)
    rwa [hl] at this
  · intro p hpper
    have := joint_period_dvd_lcm hp.1 hp.2 hpper
    rwa [hl] at this

/-- For `N ≥ 5` the consecutive period already exceeds the open-3N width. -/
theorem consecutive_period_gt_three_mul {N : Nat} (hN : 5 ≤ N) :
    3 * N < (N - 1) * N := by
  have : 3 < N - 1 := by omega
  have hNpos : 0 < N := by omega
  exact Nat.mul_lt_mul_of_pos_right this hNpos

/-- **FALSIFIER of a uniform period bound.**  No bound `B` works for every
`N`: the family `{N-1, N}` has minimal period `N(N-1) > B`. -/
theorem no_uniform_period_bound (B : Nat) :
    ∃ N, 5 ≤ N ∧ B < (N - 1) * N ∧ 3 * N < (N - 1) * N := by
  refine ⟨B + 5, by omega, ?_, consecutive_period_gt_three_mul (by omega)⟩
  have hN : 0 < B + 5 := by omega
  have : B < B + 5 := by omega
  have hle : B + 5 ≤ (B + 5 - 1) * (B + 5) := by
    have : 1 ≤ B + 5 - 1 := by omega
    exact Nat.le_mul_of_pos_left (B + 5) this
  omega

/-! ## Middle-third run constraints (PR #171 mechanism, restated) -/

/-- A `k`-step run with both endpoints in the open middle third spans
`< N`.  Same inequality as `MiddleThird.run_span_lt`. -/
theorem run_span_lt {N k d s : Int}
    (hs1 : N < s) (hs2 : s + k * d < 2 * N) :
    k * d < N := by
  omega

/-- Two middle-third `k`-step runs: `|k(d-e)| < N`.
Same inequality as `MiddleThird.two_runs_eliminate`. -/
theorem two_runs_eliminate {N k d e sA sB : Int}
    (hA1 : N < sA) (hA2 : sA + k * d < 2 * N)
    (hB1 : N < sB) (hB2 : sB + k * e < 2 * N)
    (_hkd : 0 ≤ k * d) (_hke : 0 ≤ k * e) :
    -N < k * (d - e) ∧ k * (d - e) < N := by
  have h1 : k * d < N := run_span_lt hA1 hA2
  have h2 : k * e < N := run_span_lt hB1 hB2
  have hexp : k * (d - e) = k * d - k * e := by grind
  omega

/-- Contrapositive: if `k * d ≥ N`, no `k`-step run fits in `(N, 2N)`. -/
theorem large_step_no_middle_run {N k d s : Int}
    (hbig : N ≤ k * d) :
    ¬ (N < s ∧ s + k * d < 2 * N) := by
  intro h
  have := run_span_lt h.1 h.2
  omega

/-- Positive `k`-middle-active steps are at most `⌊(N-1)/k⌋` in value,
hence there are at most that many distinct classes. -/
theorem k_middle_step_le {N k d : Nat} (hk : 0 < k)
    (hspan : k * d < N) : d ≤ (N - 1) / k := by
  have : d * k ≤ N - 1 := by
    have : k * d ≤ N - 1 := Nat.le_pred_of_lt hspan
    rwa [Nat.mul_comm] at this
  exact (Nat.le_div_iff_mul_le hk).2 this

theorem k_middle_class_bound {N k d : Nat} (hk : 0 < k) (hd : 0 < d)
    (hspan : k * d < N) : 1 ≤ d ∧ d ≤ (N - 1) / k :=
  ⟨hd, k_middle_step_le hk hspan⟩

/-- The consecutive family evades 2-step middle-third runs for `N ≥ 2`. -/
theorem consecutive_evades_two_middle {N : Nat} (hN : 2 ≤ N) :
    N ≤ 2 * (N - 1) ∧ N ≤ 2 * N := by
  omega

/-- Integer form used by the run lemmas: `N ≤ 2 * d` for `d ∈ {N-1, N}`. -/
theorem consecutive_evades_two_middle_int {N : Int} (hN : 2 ≤ N) :
    N ≤ 2 * (N - 1) ∧ N ≤ 2 * N := by
  omega

/-! ## Conditional reduction: the exact remaining wall -/

/-- If every label divides `M`, joint phases of any pair are `M`-periodic.
This is the PR #170 compactification on two labels. -/
theorem compact_of_common_multiple {a b M : Nat}
    (ha : a ∣ M) (hb : b ∣ M) (n : Nat) :
    jointPhase a b (n + M) = jointPhase a b n :=
  joint_add_of_dvd ha hb

/-- If a uniform bound `B` controlled every pair of labels in `{1,…,N}`,
it would in particular bound the consecutive family.  Combined with
`no_uniform_period_bound`, no such `B` exists. -/
theorem uniform_bound_implies_consecutive_bound {B N : Nat} (hN : 2 ≤ N)
    (hU : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → a.lcm b ≤ B) :
    (N - 1) * N ≤ B := by
  have hp := consecutive_pos hN
  have hle := hU (N - 1) N (by omega) (by omega) (by omega) (by omega)
  rwa [consecutive_lcm (by omega)] at hle

/-- **EXACT WALL (conditional).**  Suppose every label `d` that can appear
in `{1,…,N}` and evade `k`-step middle-third runs (`k * d ≥ N`) had its
phase controlled by a uniform modulus `M`.  Together with the middle-third
class bound on the complementary steps `k * d < N`, one would still need
`M` to absorb those large-step residues.  The consecutive family shows
`M` cannot be independent of `N`.  The missing implication is a bound on
the joint phase of labels with `k * d ≥ N`. -/
theorem wall_large_steps_unbounded (B : Nat) :
    ∃ N d, 5 ≤ N ∧ 1 ≤ d ∧ d ≤ N ∧ N ≤ 2 * d ∧ B < (N - 1) * N := by
  obtain ⟨N, hN, hB, _⟩ := no_uniform_period_bound B
  refine ⟨N, N, hN, by omega, Nat.le_refl N, ?_, hB⟩
  omega

/-! ## Controls: positive / falsifier / boundary / negative -/

/-- Positive: `lcm 3 5 = 15` is a joint period. -/
example : jointPhase 3 5 (7 + 15) = jointPhase 3 5 7 :=
  joint_add_lcm

/-- Positive: middle-third span `k=2`, `d=3`, `N=10`. -/
example : (2 : Int) * 3 < 10 :=
  run_span_lt (N := 10) (k := 2) (d := 3) (s := 11)
    (by omega) (by omega)

/-- Falsifier / negative control: period `1` does not preserve the phase
of label `2`. -/
example : ¬ (∀ n, phase 2 (n + 1) = phase 2 n) := by
  intro h
  have := h 0
  simp [phase] at this

/-- Falsifier: `{4,5}` has period `20 > 3*5 = 15`. -/
example : 3 * 5 < (5 - 1) * 5 :=
  consecutive_period_gt_three_mul (N := 5) (by omega)

/-- Boundary: `N=4` consecutive period `12` equals `3N`, so the strict
`period > 3N` comparison starts at `N=5`. -/
example : (4 - 1) * 4 = 3 * 4 := by decide

example : ¬ (3 * 4 < (4 - 1) * 4) := by decide

/-- Negative control: `d = N` never hosts a 1-step open-middle run. -/
example : ¬ ((10 : Int) < 10 ∧ (10 : Int) + 1 * 10 < 20) :=
  large_step_no_middle_run (N := 10) (k := 1) (d := 10) (s := 10)
    (by omega)

/-- Negative control: occupancy of label `2` distinguishes offsets `0`
and `1` already at width `2`. -/
example : ∃ i, 1 ≤ i ∧ i ≤ 2 ∧ ¬ (occBit 2 0 i ↔ occBit 2 1 i) :=
  occ_separates_phase (a := 2) (W := 2) (n := 0) (n' := 1)
    (by omega) (by omega) (by decide)

/-- Boundary witness: `{N-1,N}` at `N=5` evades 2-middle runs. -/
example : 5 ≤ 2 * (5 - 1) ∧ 5 ≤ 2 * 5 :=
  consecutive_evades_two_middle (N := 5) (by omega)

/-- 17-label witness scale: every label `≥ 1361` satisfies `2d ≥ 1811`. -/
example : (1811 : Nat) ≤ 2 * 1361 := by decide

#print axioms phase_add_of_dvd
#print axioms phase_period_dvd
#print axioms occ_of_phase_eq
#print axioms phase_eq_of_dvd_add
#print axioms occ_separates_phase
#print axioms joint_add_lcm
#print axioms joint_period_dvd_lcm
#print axioms joint_minimal_period
#print axioms consecutive_gcd
#print axioms consecutive_lcm
#print axioms consecutive_minimal_period
#print axioms consecutive_period_gt_three_mul
#print axioms no_uniform_period_bound
#print axioms run_span_lt
#print axioms two_runs_eliminate
#print axioms large_step_no_middle_run
#print axioms k_middle_step_le
#print axioms k_middle_class_bound
#print axioms consecutive_evades_two_middle
#print axioms consecutive_evades_two_middle_int
#print axioms compact_of_common_multiple
#print axioms uniform_bound_implies_consecutive_bound
#print axioms wall_large_steps_unbounded

end UniformPeriod

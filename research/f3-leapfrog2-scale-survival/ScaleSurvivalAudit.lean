/-
Erdos 650 open-3N leapfrog-squared scale-survival audit: Lean core only.

No imports.  All statements are Nat arithmetic about the counting bounds
named in the audit.  `ferrers m r D = sum_{j=1}^r min m (j + D)`.
The regular reflection exclusion is `ferrers m r D < s`; the aligned
exclusion is `slotsBound m r D < s`, where
`slotsBound m r D = ferrers m r (D + 1) + (2 * r - 1)`.
Here `s` is the number of labels below the window endpoint, `D = l * m - s`
when `s <= l * m`, and the profile size satisfies `s <= l + m + r + c`
(`c = 0` regular fourteen-label case, `c = 2` aligned fourteen-label case).
Escape means only that the named counting bound does not exclude; it is
not an existence claim for a window.
-/

namespace Leapfrog2

/-- Ferrers count `sum_{j=1}^r min m (j + D)`, built from the last term. -/
def ferrers : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | m, r + 1, D => ferrers m r D + min m (r + 1 + D)

/-- Aligned slot bound from PR41's formula. -/
def slotsBound (m r D : Nat) : Nat :=
  ferrers m r (D + 1) + (2 * r - 1)

/-! ## The Ferrers sandwich -/

theorem ferrers_le_cap (m r D : Nat) : ferrers m r D ≤ r * m := by
  induction r with
  | zero => simp [ferrers]
  | succ r ih =>
      have hmin : min m (r + 1 + D) ≤ m := Nat.min_le_left _ _
      have hexp : (r + 1) * m = r * m + m := Nat.succ_mul r m
      simp only [ferrers]
      omega

/-- Uncapped bound, doubled to avoid division:
`ferrers m r D ≤ r * D + r * (r + 1) / 2`. -/
theorem ferrers_two_le_uncapped (m r D : Nat) :
    2 * ferrers m r D ≤ 2 * (r * D) + r * (r + 1) := by
  induction r with
  | zero => simp [ferrers]
  | succ r ih =>
      have hmin : min m (r + 1 + D) ≤ r + 1 + D := Nat.min_le_right _ _
      have e1 : (r + 1) * D = r * D + D := Nat.succ_mul r D
      have e2 : (r + 1) * (r + 1 + 1) = r * (r + 1) + (2 * r + 2) := by
        simp [Nat.add_mul, Nat.mul_add]
        omega
      simp only [ferrers]
      omega

theorem ferrers_ge_r_min (m r D : Nat) :
    r * min m (D + 1) ≤ ferrers m r D := by
  induction r with
  | zero => simp [ferrers]
  | succ r ih =>
      have hterm : min m (D + 1) ≤ min m (r + 1 + D) := by omega
      have hexp : (r + 1) * min m (D + 1) = r * min m (D + 1) + min m (D + 1) :=
        Nat.succ_mul r _
      simp only [ferrers]
      omega

/-- Fully capped regime: every term hits the cap `m`. -/
theorem ferrers_eq_cap_of_le {m r D : Nat} (h : m ≤ D + 1) :
    ferrers m r D = r * m := by
  induction r with
  | zero => simp [ferrers]
  | succ r ih =>
      have hmin : min m (r + 1 + D) = m := by omega
      have hexp : (r + 1) * m = r * m + m := Nat.succ_mul r m
      simp only [ferrers]
      omega

/-- Fully uncapped regime: no term hits the cap `m`. -/
theorem ferrers_eq_uncapped_of_le {m r D : Nat} (h : D + r ≤ m) :
    2 * ferrers m r D = 2 * (r * D) + r * (r + 1) := by
  induction r with
  | zero => simp [ferrers]
  | succ r ih =>
      have ih' := ih (by omega)
      have hmin : min m (r + 1 + D) = r + 1 + D := by omega
      have e1 : (r + 1) * D = r * D + D := Nat.succ_mul r D
      have e2 : (r + 1) * (r + 1 + 1) = r * (r + 1) + (2 * r + 2) := by
        simp [Nat.add_mul, Nat.mul_add]
        omega
      simp only [ferrers]
      omega

theorem ferrers_mono_D {m r D D' : Nat} (h : D ≤ D') :
    ferrers m r D ≤ ferrers m r D' := by
  induction r with
  | zero => simp [ferrers]
  | succ r ih =>
      have hterm : min m (r + 1 + D) ≤ min m (r + 1 + D') := by omega
      simp only [ferrers]
      omega

/-! ## Sufficient exclusion cones (these survive at every scale) -/

/-- Cap cone: `r * m < s` excludes regardless of the deficit `D`.
This is the left-heavy regime `l` large compared with `(r - 1) * m`. -/
theorem cap_exclusion_survives {m r D s : Nat} (h : r * m < s) :
    ferrers m r D < s :=
  Nat.lt_of_le_of_lt (ferrers_le_cap m r D) h

/-- Uncapped sufficient condition, doubled. -/
theorem uncapped_exclusion {m r D s : Nat}
    (h : 2 * (r * D) + r * (r + 1) < 2 * s) :
    ferrers m r D < s := by
  have hle := ferrers_two_le_uncapped m r D
  omega

theorem slotsBound_le_cap (m r D : Nat) :
    slotsBound m r D ≤ r * m + (2 * r - 1) := by
  unfold slotsBound
  have hle := ferrers_le_cap m r (D + 1)
  omega

theorem ferrers_le_slotsBound (m r D : Nat) :
    ferrers m r (D + 1) ≤ slotsBound m r D := by
  unfold slotsBound
  omega

/-- Aligned cap cone: survives at every scale in the left-heavy regime. -/
theorem aligned_cap_exclusion {m r D s : Nat}
    (h : r * m + (2 * r - 1) < s) :
    slotsBound m r D < s :=
  Nat.lt_of_le_of_lt (slotsBound_le_cap m r D) h

/-- `r = 1` regular exclusion survives for all `m` (given `m < s`). -/
theorem r_one_ferrers_exclusion {m D s : Nat} (h : m < s) :
    ferrers m 1 D < s := by
  have hle := ferrers_le_cap m 1 D
  simp at hle
  omega

/-- `r = 1` aligned exclusion survives for all `m` (given `m + 1 < s`). -/
theorem r_one_slots_exclusion {m D s : Nat} (h : m + 1 < s) :
    slotsBound m 1 D < s := by
  have hle := slotsBound_le_cap m 1 D
  omega

/-! ## Necessary condition for exclusion (the exact dichotomy input) -/

/-- Any regular Ferrers exclusion must satisfy
`r * min m (D + 1) < l + m + r + c`.  Hence either the capped quantity
`r * m` is below the profile size (left-heavy cone), or
`r * (D + 1)` is below it (small-deficit regime). -/
theorem exclusion_necessary {l m r D s c : Nat}
    (hexcl : ferrers m r D < s) (hs : s ≤ l + m + r + c) :
    r * min m (D + 1) < l + m + r + c := by
  have hge := ferrers_ge_r_min m r D
  omega

/-- Aligned analogue: any aligned slot exclusion must satisfy
`r * min m (D + 2) + (2 * r - 1) < s`. -/
theorem aligned_exclusion_necessary {m r D s : Nat}
    (hexcl : slotsBound m r D < s) :
    r * min m (D + 2) + (2 * r - 1) < s := by
  have hge : r * min m (D + 2) ≤ ferrers m r (D + 1) :=
    ferrers_ge_r_min m r (D + 1)
  unfold slotsBound at hexcl
  omega

/-! ## Bounded deficit: corrected statement and falsifiers -/

/-- Corrected bounded-deficit product bound.  The upper bound
`s ≤ l + m + r + c` is essential; `l + m ≤ s` alone does not suffice
(see `literal_claim_counterexample_family`). -/
theorem bounded_deficit_product {l m r D s c : Nat}
    (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hs : s ≤ l + m + r + c) (hD : l * m = s + D) :
    (l - 1) * (m - 1) ≤ r + c + D + 1 := by
  cases l with
  | zero => omega
  | succ a =>
    cases m with
    | zero => omega
    | succ b =>
        have hexp : (a + 1) * (b + 1) = a * b + a + b + 1 := by
          simp [Nat.add_mul, Nat.mul_add]
          omega
        simp only [Nat.add_sub_cancel]
        omega

theorem bounded_deficit_min {l m r D s c R B : Nat}
    (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hs : s ≤ l + m + r + c) (hD : l * m = s + D)
    (hr : r ≤ R) (hB : D ≤ B) :
    min l m ≤ R + c + B + 2 := by
  have hprod := bounded_deficit_product hl hm hs hD
  by_cases hcase : l ≤ R + c + B + 2
  · omega
  · by_cases hmcase : m ≤ R + c + B + 2
    · omega
    · have h1 : 1 ≤ m - 1 := by omega
      have hge : l - 1 ≤ (l - 1) * (m - 1) := by
        calc l - 1 = (l - 1) * 1 := by simp
        _ ≤ (l - 1) * (m - 1) := Nat.mul_le_mul_left _ h1
      omega

/-- With `l ≥ 2`, bounded `r` and bounded `D` bound `m` itself:
the bounded-deficit regime is empty at large middle-strip size. -/
theorem bounded_deficit_middle_bounded {l m r D s c R B : Nat}
    (hl : 2 ≤ l) (hm : 1 ≤ m)
    (hs : s ≤ l + m + r + c) (hD : l * m = s + D)
    (hr : r ≤ R) (hB : D ≤ B) :
    m ≤ R + c + B + 2 := by
  have hprod := bounded_deficit_product (by omega) hm hs hD
  have h1 : 1 ≤ l - 1 := by omega
  have hge : m - 1 ≤ (l - 1) * (m - 1) := by
    calc m - 1 = 1 * (m - 1) := by simp
    _ ≤ (l - 1) * (m - 1) := Nat.mul_le_mul_right _ h1
  omega

/-- Falsifier for the literal claim "`D` bounded and `l + m ≤ s` force
`min l m` bounded": take `l = m = t`, `s = t * t`, so `D = 0`,
`l + m ≤ s`, yet `min l m = t` is unbounded. -/
theorem literal_claim_counterexample_family {t : Nat} (ht : 2 ≤ t) :
    t + t ≤ t * t ∧ t * t - t * t = 0 ∧ min t t = t := by
  have hge : 2 * t ≤ t * t := Nat.mul_le_mul_right t ht
  omega

/-- Falsifier for "`Ferrers` exclusion requires bounded `D`":
`l = m = t`, `r = 2`, `s = 2 * t + 2` is cap-excluded at every
`t ≥ 4`, while the deficit `D = t * t - (2 * t + 2)` is at least `t`. -/
theorem cap_counterexample_family {t : Nat} (ht : 4 ≤ t) :
    ferrers t 2 (t * t - (2 * t + 2)) = 2 * t
      ∧ 2 * t < 2 * t + 2
      ∧ t ≤ t * t - (2 * t + 2) := by
  have hge : 4 * t ≤ t * t := Nat.mul_le_mul_right t ht
  have hcap : t ≤ (t * t - (2 * t + 2)) + 1 := by omega
  have hferr := ferrers_eq_cap_of_le (m := t) (r := 2)
    (D := t * t - (2 * t + 2)) hcap
  omega

/-! ## Fixed endpoints: both bounds die as `m → ∞` when `r ≥ 2` -/

/-- Regular Ferrers escape with fixed `l ≥ 2`, `r ≥ 2`:
once `m ≥ 3 * (l + r + c)` the bound no longer excludes.
The constant `3` is a clean sufficient threshold, not sharp;
sharp thresholds for the named families are proved below. -/
theorem fixed_endpoints_escape_regular {l m r D s c : Nat}
    (hl : 2 ≤ l) (hr : 2 ≤ r)
    (hs : s ≤ l + m + r + c) (hD : l * m = s + D)
    (hm : 3 * (l + r + c) ≤ m) :
    s ≤ ferrers m r D := by
  have hlm : 2 * m ≤ l * m := Nat.mul_le_mul_right m hl
  have hge := ferrers_ge_r_min m r D
  have hrmin : 2 * min m (D + 1) ≤ r * min m (D + 1) :=
    Nat.mul_le_mul_right _ hr
  omega

/-- Aligned slot escape with fixed `l ≥ 2`, `r ≥ 2`, same threshold. -/
theorem fixed_endpoints_escape_aligned {l m r D s c : Nat}
    (hl : 2 ≤ l) (hr : 2 ≤ r)
    (hs : s ≤ l + m + r + c) (hD : l * m = s + D)
    (hm : 3 * (l + r + c) ≤ m) :
    s ≤ slotsBound m r D := by
  have hlm : 2 * m ≤ l * m := Nat.mul_le_mul_right m hl
  have hge := ferrers_ge_r_min m r (D + 1)
  have hrmin : 2 * min m (D + 1 + 1) ≤ r * min m (D + 1 + 1) :=
    Nat.mul_le_mul_right _ hr
  have hslots := ferrers_le_slotsBound m r D
  omega

/-! ## Sharp thresholds for the named families -/

/-- Regular `(2, t, 2)`, `s = t + 4`, `D = t - 4`: exact Ferrers value. -/
theorem ferrers_2t2_regular {t : Nat} (ht : 4 ≤ t) :
    ferrers t 2 (t - 4) = 2 * t - 5 := by
  simp only [ferrers]
  omega

theorem regular_2t2_excluded {t : Nat} (ht : 4 ≤ t) (ht' : t ≤ 8) :
    ferrers t 2 (t - 4) < t + 4 := by
  rw [ferrers_2t2_regular ht]
  omega

theorem regular_2t2_escape {t : Nat} (ht : 9 ≤ t) :
    t + 4 ≤ ferrers t 2 (t - 4) := by
  rw [ferrers_2t2_regular (by omega)]
  omega

/-- Regular `(3, t, 3)`, `s = t + 6`, `D = 2 * t - 6`:
excluded at `t = 3`, escapes from `t = 4` on. -/
theorem regular_3t3_excluded_at_three : ferrers 3 3 0 < 9 := by decide

theorem regular_3t3_escape {t : Nat} (ht : 4 ≤ t) :
    t + 6 ≤ ferrers t 3 (2 * t - 6) := by
  by_cases hcase : t = 4
  · subst hcase; decide
  · have hge := ferrers_ge_r_min t 3 (2 * t - 6)
    have hmin : min t (2 * t - 6 + 1) = t := by omega
    omega

/-- Regular balanced `(t, t, t)`, `s = 3 * t`, `D = t * t - 3 * t`:
excluded at `t = 3`, escapes from `t = 4` on, where the count is `t * t`. -/
theorem regular_balanced_excluded_at_three : ferrers 3 3 0 < 9 := by decide

theorem regular_balanced_escape {t : Nat} (ht : 4 ≤ t) :
    3 * t ≤ ferrers t t (t * t - 3 * t) := by
  have hge : 4 * t ≤ t * t := Nat.mul_le_mul_right t ht
  have hcap : t ≤ (t * t - 3 * t) + 1 := by omega
  rw [ferrers_eq_cap_of_le hcap]
  omega

/-- Aligned `(2, t, 2)`, `s = t + 6`, `D = t - 6` (valid for `t ≥ 6`,
i.e. `s ≤ 2 * t`): exact slot bound `2 * t - 4`.
Exclusion holds exactly for `t ≤ 9`; the argument dies at `t = 10`. -/
theorem slots_2t2_aligned {t : Nat} (ht : 6 ≤ t) :
    slotsBound t 2 (t - 6) = 2 * t - 4 := by
  unfold slotsBound
  simp only [ferrers]
  omega

theorem aligned_2t2_excluded {t : Nat} (ht : 6 ≤ t) (ht' : t ≤ 9) :
    slotsBound t 2 (t - 6) < t + 6 := by
  rw [slots_2t2_aligned ht]
  omega

theorem aligned_2t2_escape {t : Nat} (ht : 10 ≤ t) :
    t + 6 ≤ slotsBound t 2 (t - 6) := by
  rw [slots_2t2_aligned (by omega)]
  omega

/-- PR41's fourteen-label instance: 10 slots for 13 labels. -/
theorem aligned_2_7_2_slots : slotsBound 7 2 1 = 10 ∧ 10 < 13 := by decide

/-- Aligned `(3, t, 3)`, `s = t + 8`, `D = 2 * t - 8` (valid for `t ≥ 4`):
the slot bound never excludes.  In particular `(3, 5, 3)` gives
19 slots for 13 labels, matching its survival at fourteen. -/
theorem aligned_3t3_escape {t : Nat} (ht : 4 ≤ t) :
    t + 8 ≤ slotsBound t 3 (2 * t - 8) := by
  by_cases h4 : t = 4
  · subst h4; decide
  by_cases h5 : t = 5
  · subst h5; decide
  · have hge := ferrers_ge_r_min t 3 (2 * t - 8 + 1)
    have hmin : min t (2 * t - 8 + 1 + 1) = t := by omega
    have hslots := ferrers_le_slotsBound t 3 (2 * t - 8)
    omega

theorem aligned_3_5_3_slots : slotsBound 5 3 2 = 19 ∧ 13 ≤ 19 := by decide

/-- Regular `(5, 3, 5)` at fourteen: `s = 13`, `D = 15 - 13 = 2`, and the
Ferrers count is 15, so Ferrers alone does not exclude it; the dense
packet (PR40) is load-bearing there. -/
theorem regular_5_3_5_ferrers : ferrers 3 5 2 = 15 ∧ 13 ≤ 15 := by decide

/-- The regular Ferrers values at the aligned fourteen profiles would be
5 and 12, below 13: the regular bound must not be applied to aligned
windows.  This is the hypothesis boundary between PR39 and PR41. -/
theorem aligned_profiles_regular_values :
    ferrers 7 2 1 = 5 ∧ ferrers 5 3 2 = 12 := by decide

/-! ## Saturation bound `m ≤ r` -/

/-- Saturation survives only as a cone: saturated cuts with `r ≥ 3`
force `m ≤ r`, so fixed `r` bounds `m`; escape requires `r ≥ m`
(or unsaturated cuts, or `r < 3`, where the hypothesis is absent). -/
theorem saturation_middle_bounded {m r R : Nat}
    (hsat : m ≤ r) (hr : r ≤ R) : m ≤ R :=
  Nat.le_trans hsat hr

theorem saturation_fixed_r_dies {R t : Nat} (h : R < t) : ¬ t ≤ R := by omega

theorem saturation_escape_family (t : Nat) : t ≤ t := Nat.le_refl t

/-! ## Gap-injectivity / dense-packet capacity schema

Abstract form: a packet argument that excludes by exceeding a capacity
`κ(m) = m + K` (distinct-gap slots growing at most linearly with the
middle strip, `K` fixed) survives exactly while the middle strip is
bounded and the packet count `l` exceeds `M + K`; with `l` fixed it
dies once `m ≥ l`.  The `(5, 3, 5)` packet is the bounded-middle
instance (`m = 3`); no fixed packet of this shape excludes large `m`. -/

theorem gap_capacity_survives_bounded_middle {l m M K : Nat}
    (hm : m ≤ M) (hl : M + K < l) : m + K < l := by omega

theorem gap_capacity_dies_fixed_l {l m K : Nat}
    (hm : l ≤ m) : ¬ m + K < l := by omega

theorem bounded_middle_hypothesis_dies {M m : Nat} (h : M < m) :
    ¬ m ≤ M := by omega

end Leapfrog2

#print axioms Leapfrog2.ferrers_le_cap
#print axioms Leapfrog2.ferrers_two_le_uncapped
#print axioms Leapfrog2.ferrers_ge_r_min
#print axioms Leapfrog2.ferrers_eq_cap_of_le
#print axioms Leapfrog2.ferrers_eq_uncapped_of_le
#print axioms Leapfrog2.cap_exclusion_survives
#print axioms Leapfrog2.aligned_cap_exclusion
#print axioms Leapfrog2.exclusion_necessary
#print axioms Leapfrog2.aligned_exclusion_necessary
#print axioms Leapfrog2.bounded_deficit_product
#print axioms Leapfrog2.bounded_deficit_min
#print axioms Leapfrog2.bounded_deficit_middle_bounded
#print axioms Leapfrog2.literal_claim_counterexample_family
#print axioms Leapfrog2.cap_counterexample_family
#print axioms Leapfrog2.fixed_endpoints_escape_regular
#print axioms Leapfrog2.fixed_endpoints_escape_aligned
#print axioms Leapfrog2.regular_2t2_excluded
#print axioms Leapfrog2.regular_2t2_escape
#print axioms Leapfrog2.regular_3t3_escape
#print axioms Leapfrog2.regular_balanced_escape
#print axioms Leapfrog2.aligned_2t2_excluded
#print axioms Leapfrog2.aligned_2t2_escape
#print axioms Leapfrog2.aligned_3t3_escape
#print axioms Leapfrog2.saturation_middle_bounded
#print axioms Leapfrog2.gap_capacity_survives_bounded_middle
#print axioms Leapfrog2.gap_capacity_dies_fixed_l

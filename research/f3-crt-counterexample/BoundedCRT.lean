import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

namespace Erdos650General
open Finset
open scoped Function

/-- Arithmetic progressions with factorial stride and start one modulo the stride
give pairwise coprime labels on an arbitrary finite window of codes. -/
theorem coprime_bounded_codes (L C : ℕ) {a b : ℕ}
    (hab : a < b) (hb : b ≤ L) :
    (L.factorial * C + 1 + L.factorial * a).Coprime
      (L.factorial * C + 1 + L.factorial * b) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hd
  have h₁ := hd.trans (Nat.gcd_dvd_left _ _)
  have h₂ := hd.trans (Nat.gcd_dvd_right _ _)
  have hdiff := Nat.dvd_sub h₂ h₁
  rw [Nat.add_sub_add_left, ← Nat.mul_sub] at hdiff
  have hPQ : p ∣ L.factorial := (hp.dvd_mul.mp hdiff).elim id (fun h =>
    h.trans (Nat.dvd_factorial (show 0 < b - a by omega) (show b - a ≤ L by omega)))
  have hmul : p ∣ L.factorial * (C + a) := dvd_mul_of_dvd_left hPQ _
  have hcoef : L.factorial * C + 1 + L.factorial * a = L.factorial * (C + a) + 1 := by ring
  rw [hcoef] at h₁
  have h1 := Nat.dvd_sub h₁ hmul
  apply hp.not_dvd_one
  rwa [Nat.add_sub_cancel_left] at h1

/-- Arbitrary residues on bounded distinct codes, with CRT solution beyond
an arbitrary prescribed positive start. -/
theorem crt_beyond (L C B : ℕ) (D : Finset ℕ) (r : ℕ → ℕ)
    (hD : ∀ d ∈ D, d ≤ L) :
    ∃ X > B, ∀ d ∈ D, X ≡ r d [MOD L.factorial * C + 1 + L.factorial * d] := by
  classical
  let s (d : ℕ) := L.factorial * C + 1 + L.factorial * d
  have hpair : Set.Pairwise (↑D : Set ℕ) (Nat.Coprime on s) := by
    intro a ha b hb hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact coprime_bounded_codes L C h (hD b hb)
    · exact (coprime_bounded_codes L C h (hD a ha)).symm
  let z := Nat.chineseRemainderOfFinset r s D (fun d _ => by dsimp [s]; omega) hpair
  let P := ∏ d ∈ D, s d
  have hp : 0 < P := Finset.prod_pos (fun d _ => by dsimp [s]; omega)
  refine ⟨z.val + P * (B + 1), ?_, ?_⟩
  · have h : 1 * (B + 1) ≤ P * (B + 1) := Nat.mul_le_mul_right _ hp
    omega
  · intro d hd
    have hv : s d ∣ P * (B + 1) := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem s hd) _
    have hz := Nat.modEq_zero_iff_dvd.mpr hv
    simpa using (z.property d hd).add hz

/-- The same CRT theorem with indexed residues instead of codes as indices. -/
theorem crt_indexed {ι : Type*} [DecidableEq ι] (L C B : ℕ) (T : Finset ι)
    (d r : ι → ℕ) (hi : Set.InjOn d (↑T : Set ι)) (hD : ∀ i ∈ T, d i ≤ L) :
    ∃ X > B, ∀ i ∈ T, X ≡ r i [MOD L.factorial * C + 1 + L.factorial * d i] := by
  classical
  let s (i : ι) := L.factorial * C + 1 + L.factorial * d i
  have hpair : Set.Pairwise (↑T : Set ι) (Nat.Coprime on s) := by
    intro i hiT j hjT hn
    rcases lt_or_gt_of_ne (fun eq => hn (hi hiT hjT eq)) with h | h
    · exact coprime_bounded_codes L C h (hD j hjT)
    · exact (coprime_bounded_codes L C h (hD i hiT)).symm
  let z := Nat.chineseRemainderOfFinset r s T (fun i _ => by dsimp [s]; omega) hpair
  let P := ∏ i ∈ T, s i
  have hp : 0 < P := Finset.prod_pos (fun i _ => by dsimp [s]; omega)
  refine ⟨z.val + P * (B + 1), ?_, ?_⟩
  · have h : 1 * (B + 1) ≤ P * (B + 1) := Nat.mul_le_mul_right _ hp
    omega
  · intro i hiT
    have hv : s i ∣ P * (B + 1) := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem s hiT) _
    have hz := Nat.modEq_zero_iff_dvd.mpr hv
    simpa using (z.property i hiT).add hz

#print axioms coprime_bounded_codes
#print axioms crt_beyond
#print axioms crt_indexed
end Erdos650General

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option warningAsError true

namespace Erdos650ThreePools

theorem exact_three_pools {M Q X u v b : ℤ}
    (hQ : 0 < Q) (hM : 189 * Q < M)
    (hu : 0 ≤ u ∧ u ≤ 42) (hv : 0 ≤ v ∧ v ≤ 21)
    (hbase : M + Q * (u + v) ∣ X - Q * u) :
    (X - M < b ∧ b < X - M + 3 * (M + 63 * Q) ∧ M + Q * (u + v) ∣ b) ↔
    (b = X - Q * u ∨ b = X + M + Q * v ∨ b = X + 2 * M + Q * (u + 2 * v)) := by
  let a := M + Q * (u + v)
  have ha : 0 ≤ a := by
    dsimp [a]
    nlinarith [mul_nonneg hQ.le hu.1, mul_nonneg hQ.le hv.1]
  have hu0 := mul_nonneg hQ.le hu.1
  have hv0 := mul_nonneg hQ.le hv.1
  have hu1 := mul_le_mul_of_nonneg_left hu.2 hQ.le
  have hv1 := mul_le_mul_of_nonneg_left hv.2 hQ.le
  change a ∣ X - Q * u at hbase
  constructor
  · rintro ⟨hlo,hhi,hb⟩
    obtain ⟨k,hk⟩ := dvd_sub hb hbase
    have hrepr : b = X - Q * u + a * k := by linarith
    have hk0 : 0 ≤ k := by
      by_contra h
      have h' : k ≤ -1 := by omega
      have hh := mul_le_mul_of_nonneg_left h' ha
      dsimp [a] at hh hrepr
      nlinarith
    have hk2 : k ≤ 2 := by
      by_contra h
      have h' : 3 ≤ k := by omega
      have hh := mul_le_mul_of_nonneg_left h' ha
      dsimp [a] at hh hrepr
      nlinarith
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> dsimp [a] at hrepr
    · exact Or.inl (by nlinarith)
    · exact Or.inr (Or.inl (by nlinarith))
    · exact Or.inr (Or.inr (by nlinarith))
  · rintro (rfl | rfl | rfl)
    · exact ⟨by nlinarith, by nlinarith, hbase⟩
    · refine ⟨by nlinarith, by nlinarith, ?_⟩
      have hh : X + M + Q * v = (X - Q * u) + a := by dsimp [a]; nlinarith
      rw [hh]; exact dvd_add hbase (dvd_refl _)
    · refine ⟨by nlinarith, by nlinarith, ?_⟩
      have hh : X + 2 * M + Q * (u + 2 * v) = (X - Q * u) + 2 * a := by dsimp [a]; nlinarith
      rw [hh]; exact dvd_add hbase (dvd_mul_left _ _)

end Erdos650ThreePools

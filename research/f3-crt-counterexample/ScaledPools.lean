import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Erdos650ScaledPools

theorem exact_three_pools {M Q X u v b L : ℤ}
    (hQ : 0 < Q) (hL : 0 < L) (hM : 3 * L * Q < M)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ L)
    (hbase : M + Q * (u + v) ∣ X - Q * u) :
    (X - M < b ∧ b < X - M + 3 * (M + L * Q) ∧ M + Q * (u + v) ∣ b) ↔
    (b = X - Q * u ∨ b = X + M + Q * v ∨ b = X + 2 * M + Q * (u + 2 * v)) := by
  let a := M + Q * (u + v)
  have ha : 0 ≤ a := by
    dsimp [a]
    nlinarith [mul_nonneg hQ.le hu, mul_nonneg hQ.le hv]
  have hu0 := mul_nonneg hQ.le hu
  have hv0 := mul_nonneg hQ.le hv
  have hLQ := mul_pos hL hQ
  have huvQ := mul_le_mul_of_nonneg_left huv hQ.le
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


theorem closed_iff {M Q X u v b L : ℤ}
    (hQ : 0 < Q) (hL : 0 < L) (hM : 3 * L * Q < M)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ L)
    (hbase : M + Q * (u + v) ∣ X - Q * u) :
    (X - M ≤ b ∧ b ≤ X - M + 3 * (M + L * Q) ∧ M + Q * (u + v) ∣ b) ↔
      ((u = 0 ∧ v = 0 ∧ b = X - M) ∨
        (X - M < b ∧ b < X - M + 3 * (M + L * Q) ∧ M + Q * (u + v) ∣ b)) := by
  have hLQ := mul_pos hL hQ
  have huQ := mul_nonneg hu hQ.le
  have hvQ := mul_nonneg hv hQ.le
  have huvQ := mul_le_mul_of_nonneg_left huv hQ.le
  let a := M + Q * (u + v)
  have ha : 0 ≤ a := by dsimp [a]; nlinarith
  change a ∣ X - Q * u at hbase
  constructor
  · rintro ⟨hlo,hhi,hb⟩
    obtain ⟨k,hk⟩ := dvd_sub hb hbase
    have hrepr : b = X - Q * u + a * k := by linarith
    have hk0 : -1 ≤ k := by
      by_contra h
      have h' : k ≤ -2 := by omega
      have hh := mul_le_mul_of_nonneg_left h' ha
      dsimp [a] at hh hrepr
      nlinarith
    have hk2 : k ≤ 2 := by
      by_contra h
      have h' : 3 ≤ k := by omega
      have hh := mul_le_mul_of_nonneg_left h' ha
      dsimp [a] at hh hrepr
      nlinarith
    have : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> dsimp [a] at hrepr
    · have hu' : Q * u = 0 := by nlinarith
      have hv' : Q * v = 0 := by nlinarith
      exact Or.inl ⟨(mul_eq_zero.mp hu').resolve_left hQ.ne',
        (mul_eq_zero.mp hv').resolve_left hQ.ne', by nlinarith⟩
    · exact Or.inr ⟨by nlinarith,by nlinarith,hb⟩
    · exact Or.inr ⟨by nlinarith,by nlinarith,hb⟩
    · exact Or.inr ⟨by nlinarith,by nlinarith,hb⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨hlo,hhi,hb⟩)
    · simp only [mul_zero, add_zero, sub_zero] at hbase ⊢
      exact ⟨le_rfl,by nlinarith,dvd_sub (by simpa [a] using hbase) (dvd_refl M)⟩
    · exact ⟨hlo.le,hhi.le,hb⟩

/-- An arbitrary nonnegative progression start p and positive difference d≤L.
If the translated start X+Qp is divisible by M+Qd, exactly its first three
multiples are in the window. The margins make the closed and open
windows equivalent on multiples of this label. -/
theorem arbitrary_progression_closed {M Q X p d b L B P : ℤ}
    (hQ : 0 < Q) (hL : 0 < L) (hB : 3 * L * Q < B) (hM : B + Q * P < M)
    (hp : 0 ≤ p) (hpP : p ≤ P) (hd : 0 ≤ d) (hdL : d ≤ L)
    (hbase : M + Q * d ∣ X + Q * p) :
    (X - B ≤ b ∧ b ≤ X - B + 3 * (M + L * Q) ∧ M + Q * d ∣ b) ↔
      (b = X + Q * p ∨ b = X + M + Q * (p+d) ∨ b = X + 2*M + Q * (p+2*d)) := by
  have hLQ := mul_pos hL hQ
  have hpQ := mul_nonneg hp hQ.le
  have hdQ := mul_nonneg hd hQ.le
  have hpPQ := mul_le_mul_of_nonneg_left hpP hQ.le
  have hdLQ := mul_le_mul_of_nonneg_left hdL hQ.le
  let a := M + Q * d
  have ha : 0 ≤ a := by dsimp [a]; nlinarith
  change a ∣ X + Q*p at hbase
  constructor
  · rintro ⟨hlo,hhi,hb⟩
    obtain ⟨k,hk⟩ := dvd_sub hb hbase
    have hrepr : b = X + Q*p + a * k := by linarith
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
    · exact ⟨by nlinarith,by nlinarith,hbase⟩
    · refine ⟨by nlinarith,by nlinarith,?_⟩
      have hh : X + M + Q * (p+d) = X+Q*p+a := by dsimp [a]; nlinarith
      rw [hh]; exact dvd_add hbase (dvd_refl _)
    · refine ⟨by nlinarith,by nlinarith,?_⟩
      have hh : X + 2*M + Q * (p+2*d) = X+Q*p+2*a := by dsimp [a]; nlinarith
      rw [hh]; exact dvd_add hbase (dvd_mul_left _ _)

theorem arbitrary_progression_open {M Q X p d b L B P : ℤ}
    (hQ : 0 < Q) (hL : 0 < L) (hB : 3 * L * Q < B) (hM : B + Q * P < M)
    (hp : 0 ≤ p) (hpP : p ≤ P) (hd : 0 ≤ d) (hdL : d ≤ L)
    (hbase : M + Q * d ∣ X + Q * p) :
    (X - B < b ∧ b < X - B + 3 * (M + L * Q) ∧ M + Q * d ∣ b) ↔
      (b = X + Q * p ∨ b = X + M + Q * (p+d) ∨ b = X + 2*M + Q * (p+2*d)) := by
  have HC := arbitrary_progression_closed (X := X) (b := b) hQ hL hB hM hp hpP hd hdL hbase
  constructor
  · rintro ⟨hlo,hhi,hdvd⟩
    exact HC.mp ⟨hlo.le,hhi.le,hdvd⟩
  · intro h
    have hdvd := (HC.mpr h).2.2
    have hLQ := mul_pos hL hQ
    have hpQ := mul_nonneg hp hQ.le
    have hdQ := mul_nonneg hd hQ.le
    have hpPQ := mul_le_mul_of_nonneg_left hpP hQ.le
    have hdLQ := mul_le_mul_of_nonneg_left hdL hQ.le
    rcases h with rfl | rfl | rfl <;> exact ⟨by nlinarith,by nlinarith,hdvd⟩

#print axioms Erdos650ScaledPools.closed_iff
#print axioms Erdos650ScaledPools.arbitrary_progression_closed
#print axioms Erdos650ScaledPools.arbitrary_progression_open
#print axioms Erdos650ScaledPools.exact_three_pools
end Erdos650ScaledPools

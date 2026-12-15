import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace PacketWindow

theorem sharedMarkDvd (d e r t m : ℤ) (hd : d ∣ m-r) (he : e ∣ m-t) :
    (Int.gcd d e : ℤ) ∣ r-t := by
  have h1 := Int.dvd_trans (Int.gcd_dvd_left d e) hd
  have h2 := Int.dvd_trans (Int.gcd_dvd_right d e) he
  have h : r-t = (m-t)-(m-r) := by omega
  rw [h]
  exact Int.dvd_sub h2 h1

theorem openBand_iff (a b y L : ℝ) :
    (∃ s : ℝ, a ≤ s ∧ s ≤ b ∧ y-L < s ∧ s < 0) ↔
      a ≤ b ∧ a < 0 ∧ y-L < b ∧ y < L := by
  constructor
  · rintro ⟨s,h1,h2,h3,h4⟩
    exact ⟨h1.trans h2, h1.trans_lt h4, h3.trans_le h2, by linarith⟩
  · rintro ⟨h1,h2,h3,h4⟩
    by_cases h : y-L < a
    · exact ⟨a,le_rfl,h1,h,h2⟩
    · let s := ((y-L) + min b 0) / 2
      have h5 : y-L < min b 0 := lt_min h3 (by linarith)
      have h6 : y-L < s := by dsimp [s]; linarith
      have h7 : s < min b 0 := by dsimp [s]; linarith
      exact ⟨s,(le_of_not_gt h).trans h6.le, h7.le.trans (min_le_left _ _),h6,
        h7.trans_le (min_le_right _ _)⟩

/-- The adjacent excluded marks enforce exact completeness of a translated row.
The base point of the row is a multiple after translation by `t`. -/
theorem exactRow (d f t j x : ℤ) (s L : ℝ) (hd : 0 < d)
    (hmod : d ∣ t + f)
    (hleft : ((f - d : ℤ) : ℝ) ≤ s) (hfirst : s < f)
    (hlast : ((f + j * d : ℤ) : ℝ) < s + L)
    (hright : s + L ≤ ((f + (j+1)*d : ℤ) : ℝ)) :
    (s < x ∧ (x : ℝ) < s + L ∧ d ∣ t+x) ↔
      ∃ k : ℤ, 0 ≤ k ∧ k ≤ j ∧ x = f + k*d := by
  constructor
  · rintro ⟨hx, hxr, hxd⟩
    have hh := Int.dvd_sub hxd hmod
    have hs : (t+x)-(t+f) = x-f := by omega
    rw [hs] at hh
    obtain ⟨k,hk⟩ := hh
    have hxe : x = f + k*d := by rw [mul_comm] at hk; omega
    refine ⟨k, ?_, ?_, hxe⟩
    · by_contra h
      have hkd : k*d ≤ -1*d := mul_le_mul_of_nonneg_right (by omega) hd.le
      have hxx : x ≤ f-d := by omega
      have hxx' : (x : ℝ) ≤ ((f-d : ℤ) : ℝ) := by exact_mod_cast hxx
      exact not_lt_of_ge (hxx'.trans hleft) hx
    · by_contra h
      have hkd : (j+1)*d ≤ k*d := mul_le_mul_of_nonneg_right (by omega) hd.le
      have hxx : f+(j+1)*d ≤ x := by omega
      have hxx' : ((f+(j+1)*d : ℤ) : ℝ) ≤ x := by exact_mod_cast hxx
      exact not_lt_of_ge (hright.trans hxx') hxr
  · rintro ⟨k,hk,hkj,rfl⟩
    have h1 : f ≤ f+k*d := by
      have hn : 0 ≤ k*d := mul_nonneg hk hd.le
      omega
    have h2 : f+k*d ≤ f+j*d := by
      have hn := mul_le_mul_of_nonneg_right hkj hd.le
      omega
    have h1' : (f : ℝ) ≤ ((f+k*d : ℤ) : ℝ) := by exact_mod_cast h1
    have h2' : ((f+k*d : ℤ) : ℝ) ≤ ((f+j*d : ℤ) : ℝ) := by exact_mod_cast h2
    have hm : d ∣ k*d := dvd_mul_left d k
    have hm' := Int.dvd_add hmod hm
    have he : t + (f+k*d) = (t+f)+k*d := by omega
    exact ⟨hfirst.trans_le h1', h2'.trans_lt hlast, he ▸ hm'⟩

end PacketWindow

#print axioms PacketWindow.sharedMarkDvd
#print axioms PacketWindow.openBand_iff
#print axioms PacketWindow.exactRow

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HalfPacketCoverage

/-- Last multiple at or before a cut. -/
def seam (c d : ℤ) : ℤ := (c / d) * d

theorem seam_band (c d : ℤ) (hd : 0 < d) :
    c - d < seam c d ∧ seam c d ≤ c ∧ c < seam c d + d := by
  have h := Int.emod_add_mul_ediv c d
  have h₀ := Int.emod_nonneg c (ne_of_gt hd)
  have h₁ := Int.emod_lt_of_pos c hd
  unfold seam
  rw [mul_comm (c / d) d]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Both seam pairs are literal interior marks, except for the max-label
boundary row when the open-window origin is itself a multiple of the label. -/
theorem both_seams_or_boundary (x N d : ℤ) (hd : 0 < d) (hN : d ≤ N) :
    (x < seam (x + N) d ∧ seam (x + N) d ≤ x + N ∧
      x + N < seam (x + N) d + d ∧ seam (x + N) d + d ≤ x + 2*N ∧
      x + N < seam (x + 2*N) d ∧ seam (x + 2*N) d ≤ x + 2*N ∧
      x + 2*N < seam (x + 2*N) d + d ∧ seam (x + 2*N) d + d < x + 3*N)
    ∨ (d = N ∧ d ∣ x ∧ seam (x+N) d = x+N ∧ seam (x+2*N) d = x+2*N) := by
  obtain ⟨h₁,h₂,h₃⟩ := seam_band (x+N) d hd
  obtain ⟨h₄,h₅,h₆⟩ := seam_band (x+2*N) d hd
  by_cases ht : seam (x+2*N) d + d < x+3*N
  · exact Or.inl ⟨by omega,h₂,h₃,by omega,by omega,h₅,h₆,ht⟩
  · have he : d = N := by omega
    have eq₂ : seam (x+2*N) d = x+2*N := by omega
    have hx : d ∣ x := by
      refine ⟨(x+2*N)/d - 2, ?_⟩
      unfold seam at eq₂
      rw [Int.mul_sub, mul_comm d ((x + 2*N)/d), eq₂, he]
      ring
    have eq₁ : seam (x+N) d = x+N := by
      obtain ⟨k,hk⟩ := hx
      have hh : x+N = (k+1)*d := by rw [hk, ← he]; ring
      unfold seam
      rw [hh, Int.mul_ediv_cancel _ (ne_of_gt hd)]
    exact Or.inr ⟨he,hx,eq₁,eq₂⟩

/-- An actual progression from one seam to the other gives the exact
right-seam bridge. Intermediate marks put an integer bound on its step count. -/
theorem coupled_index {m h : ℕ} (z : Fin m → ℤ) (hz : StrictMono z)
    (i j : Fin m) (d : ℤ) (hd : 0 < d)
    (he : z j = z i + (h : ℤ) * d)
    (fill : ∀ t : Fin (h + 1), ∃ k : Fin m, z k = z i + (t.val : ℤ) * d) :
    h ≤ j.val - i.val := by
  classical
  have mono : ∀ t u : Fin (h+1), t < u →
      (Classical.choose (fill t)).val < (Classical.choose (fill u)).val := by
    intro t u htu
    have hv : (t.val : ℤ) < (u.val : ℤ) := by exact_mod_cast htu
    have hs : (t.val : ℤ)*d < (u.val : ℤ)*d := mul_lt_mul_of_pos_right hv hd
    exact (hz.lt_iff_lt).mp (by
      rw [Classical.choose_spec (fill t), Classical.choose_spec (fill u)]
      omega)
  have lower : ∀ n (hn : n ≤ h),
      i.val + n ≤ (Classical.choose (fill ⟨n, by omega⟩)).val := by
    intro n
    induction n with
    | zero =>
      intro hn
      have e := Classical.choose_spec (fill ⟨0, by omega⟩)
      have hi : Classical.choose (fill ⟨0, by omega⟩) = i :=
        hz.injective (by simpa using e)
      rw [hi]; omega
    | succ n ih =>
      intro hn
      have a := ih (by omega)
      have b := mono ⟨n, by omega⟩ ⟨n+1, by omega⟩ (by exact Nat.lt_succ_self n)
      change _ < (Classical.choose (fill ⟨n+1, by omega⟩)).val at b
      omega
  have hj : Classical.choose (fill ⟨h, by omega⟩) = j :=
    hz.injective ((Classical.choose_spec (fill ⟨h, by omega⟩)).trans he.symm)
  have last := lower h (le_refl h)
  rw [hj] at last
  omega

/-- The continuation used by the two-cut certificate is covered by a
finite family of seam-rank pairs and step counts, independent of window size. -/
theorem coupled_family {m : ℕ} (z : Fin m → ℤ) (hz : StrictMono z)
    (i j : Fin m) (a b d : ℤ) (hd : 0 < d)
    (hi : z i = a * d) (hj : z j = b * d) (hij : i ≤ j)
    (complete : ∀ v : ℤ, z i ≤ v → v ≤ z j → d ∣ v → ∃ k, z k = v) :
    ∃ h : Fin m, h.val ≤ j.val - i.val ∧ z j - z i = (h.val : ℤ) * d := by
  have hm := hz.monotone hij
  rw [hi, hj] at hm
  have hab : a ≤ b := le_of_mul_le_mul_right hm hd
  let n := (b - a).toNat
  have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have step : z j = z i + (n : ℤ)*d := by rw [hi, hj, hn]; ring
  have fill : ∀ t : Fin (n + 1), ∃ k, z k = z i + (t.val : ℤ) * d := by
    intro t
    have ht : (t.val : ℤ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ t.isLt
    have ht₀ : 0 ≤ (t.val : ℤ) := by positivity
    apply complete
    · nlinarith
    · rw [step]
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht (le_of_lt hd)) _
    · refine ⟨a + t.val, ?_⟩
      rw [hi]
      ring
  have bound := coupled_index z hz i j d hd step fill
  refine ⟨⟨n, by have := j.isLt; omega⟩, bound, ?_⟩
  change z j - z i = (n : ℤ) * d
  omega

/-- Every actual row lies in the aligned boundary family or has two
ranked cut edges and a bounded continuation witness. -/
theorem row_coverage {m : ℕ} (z : Fin m → ℤ) (hz : StrictMono z)
    (x N d : ℤ) (hd : 0 < d) (hN : d ≤ N)
    (marks : ∀ v, x < v → v < x+3*N → d ∣ v → ∃ k, z k = v) :
    (d = N ∧ d ∣ x) ∨
    ∃ a i j b h : Fin m,
      z a ≤ x+N ∧ x+N < z i ∧ z i ≤ x+2*N ∧
      z j ≤ x+2*N ∧ x+2*N < z b ∧
      z i - z a = d ∧ z b - z j = d ∧
      h.val ≤ j.val - i.val ∧ z j - z i = (h.val : ℤ)*d := by
  rcases both_seams_or_boundary x N d hd hN with H | ⟨he,hx,_,_⟩
  · obtain ⟨ha,h₁,h₂,h₃,h₄,h₅,h₆,hb⟩ := H
    let p := (x+N)/d
    let q := (x+2*N)/d
    change x < p*d at ha
    change p*d ≤ x+N at h₁
    change x+N < p*d+d at h₂
    change p*d+d ≤ x+2*N at h₃
    change x+N < q*d at h₄
    change q*d ≤ x+2*N at h₅
    change x+2*N < q*d+d at h₆
    change q*d+d < x+3*N at hb
    obtain ⟨a,ea⟩ := marks (p*d) ha (by omega) ⟨p, mul_comm _ _⟩
    obtain ⟨i,ei⟩ := marks ((p+1)*d) (by rw [add_mul]; simp; omega)
      (by rw [add_mul]; simp; omega) ⟨p+1, mul_comm _ _⟩
    obtain ⟨j,ej⟩ := marks (q*d) (by omega) (by omega) ⟨q, mul_comm _ _⟩
    obtain ⟨b,eb⟩ := marks ((q+1)*d) (by rw [add_mul]; simp; omega)
      (by rw [add_mul]; simp; omega) ⟨q+1, mul_comm _ _⟩
    have hpq : p+1 ≤ q := by
      by_contra! H
      have ht := mul_le_mul_of_nonneg_right (show q+1 ≤ p+1 by omega) (le_of_lt hd)
      rw [add_mul, add_mul] at ht
      simp only [one_mul] at ht
      omega
    have hij : i ≤ j := by
      apply hz.le_iff_le.mp
      rw [ei, ej]
      exact mul_le_mul_of_nonneg_right hpq (le_of_lt hd)
    obtain ⟨h,hh,hh'⟩ := coupled_family z hz i j (p+1) q d hd ei ej hij
      (fun v hv hv' dvd => marks v (by rw [ei, add_mul, one_mul] at hv; omega)
        (by rw [ej] at hv'; omega) dvd)
    refine Or.inr ⟨a,i,j,b,h,?_,?_,?_,?_,?_,?_,?_,hh,hh'⟩
    all_goals first | rw [ea]; omega | rw [ei, add_mul, one_mul]; omega |
      rw [ej]; omega | rw [eb, add_mul, one_mul]; omega
  · exact Or.inl ⟨he,hx⟩

#print axioms both_seams_or_boundary
#print axioms coupled_index
#print axioms coupled_family
#print axioms row_coverage

end HalfPacketCoverage

import Mathlib

theorem major_overlap_gap {N a b D : ℕ} (hab : a < b) (hb : b ≤ N)
    (ha : 2*N < 3*a) (hD : 0 < D) (hW : D < 3*N)
    (hda : a ∣ D) (hdb : b ∣ D) :
    D = 4*a ∧ D = 3*b ∧ 4*a < 3*N ∧ 8*N < 9*b ∧ 3*N < D+a := by
  obtain ⟨k, hk⟩ := hda
  obtain ⟨l, hl⟩ := hdb
  have ak : k ≤ 4 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left a (show 5 ≤ k by omega)
    omega
  have bl : l ≤ 4 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left b (show 5 ≤ l by omega)
    omega
  have kpos : 0 < k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  have lpos : 0 < l := by by_contra! h; simp [show l=0 by omega] at hl; omega
  interval_cases k <;> interval_cases l <;> simp_all <;> omega

private theorem clipped_row {N s x y z q : ℕ}
    (_hs : 0 < s) (hxy : x < y) (hx : s ∣ x) (hy : s ∣ y) (hz : s ∣ z)
    (L : y - x = q*s) (tight : 3*N < y-x+s)
    (_hleft : x-z < 3*N) (hright : z-x < 3*N)
    (hly : y-z < 3*N) :
    ∃ i ≤ q, z = x + i*s := by
  have hxz : x ≤ z := by
    by_contra! h
    have hd := Nat.le_of_dvd (show 0 < x-z by omega) (Nat.dvd_sub hx hz)
    omega
  have hzy : z ≤ y := by
    by_contra! h
    have hd := Nat.le_of_dvd (show 0 < z-y by omega) (Nat.dvd_sub hz hy)
    omega
  obtain ⟨i, hi⟩ := Nat.dvd_sub hz hx
  refine ⟨i, ?_, by rw [Nat.mul_comm]; omega⟩
  by_contra! h
  have hmul := Nat.mul_le_mul_right s (show q+1 ≤ i by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rw [Nat.mul_comm s i] at hi
  omega

theorem major_overlap_rows {N a b x y : ℕ}
    (hab : a < b) (hb : b ≤ N) (ha : 2*N < 3*a)
    (hxy : x < y) (hW : y-x < 3*N)
    (hax : a ∣ x) (hay : a ∣ y) (hbx : b ∣ x) (hby : b ∣ y) :
    (y-x = 4*a ∧ y-x = 3*b) ∧
    ∀ z, x-z < 3*N → z-x < 3*N → y-z < 3*N →
      (a ∣ z → ∃ i ≤ 4, z = x+i*a) ∧
      (b ∣ z → ∃ i ≤ 3, z = x+i*b) := by
  obtain ⟨h1,h2,_,_,ht⟩ := major_overlap_gap hab hb ha (by omega : 0 < y-x) hW
    (Nat.dvd_sub hay hax) (Nat.dvd_sub hby hbx)
  refine ⟨⟨h1,h2⟩, fun z zl zr zy => ⟨?_,?_⟩⟩
  · intro hz
    exact clipped_row (by omega) hxy hax hay hz h1 ht zl zr zy
  · intro hz
    exact clipped_row (by omega) hxy hbx hby hz h2 (by omega) zl zr zy

#print axioms major_overlap_gap
#print axioms major_overlap_rows

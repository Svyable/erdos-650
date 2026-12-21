import NineHitRealWindow

set_option autoImplicit false

namespace Erdos650NineHit

/-- Each consecutive anchor gap contains a different smaller-row mark. -/
private theorem gap_data {X U d f k : Nat} {labels : List Nat}
    (hf : f ∈ labels) (hfpos : 0 < f) (hlt : f < d)
    (hk : k ≤ (hitRow (windowUnion X U labels) d).length) :
    k + (k - 1) ≤ (windowUnion X U labels).length ∧
    (4 ≤ k → (windowUnion X U labels).length < 2*k →
      ∃ t, X < d*t ∧ d*t + 3*d < U ∧
        ∀ z ∈ windowUnion X U labels, ¬ d ∣ z → f ∣ z) := by
  let marks := windowUnion X U labels
  change k ≤ (hitRow marks d).length at hk
  let start := X / d + 1
  let a (i : Nat) := d * (start + i)
  have hdpos : 0 < d := by omega
  have hleft (i : Nat) : X < a i := by
    have hdiv := Nat.div_add_mod X d
    have hmod := Nat.mod_lt X hdpos
    have hmul := Nat.mul_le_mul_left d (show X / d + 1 ≤ start + i by
      dsimp [start]
      omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    dsimp [a]
    omega
  have hanchor (i : Nat) (hi : i < k) : a i < U := by
    by_contra hn
    have hsubset : hitRow marks d ⊆ (List.range i).map a := by
      intro z hz
      obtain ⟨hm, hzdiv⟩ := List.mem_filter.mp hz
      obtain ⟨hzx, hzu, _⟩ := mem_windowUnion.mp hm
      obtain ⟨q, hq⟩ := divisibleBy_eq_true.mp hzdiv
      have hqstart : start ≤ q := by
        by_contra h
        have hle := Nat.mul_le_mul_left d (show q ≤ X / d by
          dsimp [start] at h
          omega)
        have hdiv := Nat.div_add_mod X d
        omega
      have hqi : q - start < i := by
        by_contra h
        have hle := Nat.mul_le_mul_left d (show start + i ≤ q by omega)
        dsimp [a] at hn
        omega
      exact List.mem_map.mpr ⟨q - start, List.mem_range.mpr hqi,
        by have he : start + (q - start) = q := by omega
           simp only [a, he, hq]⟩
    have hnod : (hitRow marks d).Nodup :=
      List.Sublist.nodup List.filter_sublist
        (List.Sublist.nodup List.filter_sublist List.nodup_range)
    have hlen := hnod.length_le_of_subset hsubset
    simp only [List.length_map, List.length_range] at hlen
    omega
  let b (i : Nat) := f * (a i / f + 1)
  have hgap (i : Nat) : a i < b i ∧ b i < a (i+1) := by
    have hdiv := Nat.div_add_mod (a i) f
    have hmod := Nat.mod_lt (a i) hfpos
    have hb : b i = f * (a i / f) + f := by simp [b, Nat.mul_add]
    have ha : a (i+1) = a i + d := by simp [a, ← Nat.add_assoc, Nat.mul_add]
    omega
  have hmono (i j : Nat) (h : i < j) : b i < b j := by
    have hle : a (i+1) ≤ a j := by
      exact Nat.mul_le_mul_left d (by omega)
    exact lt_trans (lt_of_lt_of_le (hgap i).2 hle) (hgap j).1
  have hnot (i : Nat) : ¬ d ∣ b i := by
    rintro ⟨q, hq⟩
    have hlt' : start + i < q := by
      by_contra hn
      have hle := Nat.mul_le_mul_left d (show q ≤ start + i by omega)
      have hh := (hgap i).1
      dsimp [a] at hh
      omega
    have hle := Nat.mul_le_mul_left d (show start + (i+1) ≤ q by omega)
    have hh := (hgap i).2
    dsimp [a] at hh
    omega
  have hbNodup : ((List.range (k-1)).map b).Nodup :=
    List.nodup_range.map b (fun i j h he =>
      (Nat.lt_or_gt_of_ne h).elim
        (fun hij => (ne_of_lt (hmono i j hij)) he)
        (fun hji => (ne_of_lt (hmono j i hji)) he.symm))
  have hbsubset : (List.range (k-1)).map b ⊆
      marks.filter (fun v => !divisibleBy d v) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    have hi' := List.mem_range.mp hi
    have hbX := lt_trans (hleft i) (hgap i).1
    have hbU := lt_trans (hgap i).2 (hanchor (i+1) (by omega))
    have hbf : f ∣ b i := ⟨a i / f + 1, rfl⟩
    apply List.mem_filter.mpr
    refine ⟨mem_windowUnion.mpr ⟨hbX, hbU, f, hf, hbf⟩, ?_⟩
    simp [divisibleBy, hnot i]
  have hbcount := hbNodup.length_le_of_subset hbsubset
  simp only [List.length_map, List.length_range] at hbcount
  have partition (xs : List Nat) : (hitRow xs d).length +
      (xs.filter (fun v => !divisibleBy d v)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      change ((xs.filter (divisibleBy d)).length +
        (xs.filter (fun v => !divisibleBy d v)).length = xs.length) at ih
      cases hv : divisibleBy d v <;> simp [hitRow, hv] <;> omega
  have hp := partition marks
  constructor
  · change k + (k - 1) ≤ marks.length
    omega
  intro hk4 cap
  change marks.length < 2*k at cap
  refine ⟨start, by simpa [a] using hleft 0, ?_, ?_⟩
  · simpa [a, Nat.mul_add, Nat.mul_comm 3] using hanchor 3 (by omega)
  intro z hz hn
  by_contra hnf
  let L := (List.range (k-1)).map b
  have fresh : z ∉ L := by
    intro h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact hnf ⟨a i / f + 1, rfl⟩
  have nod : (z :: L).Nodup := List.nodup_cons.mpr ⟨fresh,hbNodup⟩
  have sub : z :: L ⊆ marks.filter (fun v => !divisibleBy d v) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact List.mem_filter.mpr ⟨hz, by simp [divisibleBy, hn]⟩
    · exact hbsubset h
  have count := nod.length_le_of_subset sub
  simp only [List.length_cons, L, List.length_map, List.length_range] at count
  omega

/-- Each consecutive anchor gap contains a different smaller-row mark. -/
theorem gap_packing {X U d f k : Nat} {labels : List Nat}
    (hf : f ∈ labels) (hfpos : 0 < f) (hlt : f < d)
    (hk : k ≤ (hitRow (windowUnion X U labels) d).length) :
    k + (k - 1) ≤ (windowUnion X U labels).length := by
  exact (gap_data hf hfpos hlt hk).1

/-- Saturation allows at most one smaller positive step. Three consecutive
multiples of f after an anchor force g to divide f or twice f. In the
latter case the middle multiple is an anchor, forcing d ≤ 2*f. -/
theorem two_smaller_force_extra {X U d f g k : Nat} {labels : List Nat}
    (hf : f ∈ labels) (hg : g ∈ labels) (hfpos : 0 < f)
    (hfg : f < g) (hgd : g < d) (hk4 : 4 ≤ k)
    (hk : k ≤ (hitRow (windowUnion X U labels) d).length) :
    2*k ≤ (windowUnion X U labels).length := by
  by_contra h
  obtain ⟨t,lo,hi,cover⟩ :=
    (gap_data hg (by omega) hgd hk).2 hk4 (by omega)
  let b := f * (d*t / f + 1)
  have base : f ∣ b := ⟨_, rfl⟩
  have bounds : d*t < b ∧ b ≤ d*t + f := by
    have hd := Nat.div_add_mod (d*t) f
    have hm := Nat.mod_lt (d*t) hfpos
    dsimp [b]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have off {u v : Nat} (hu : d ∣ u) (hl : u < v) (hr : v < u+d) : ¬ d ∣ v := by
    intro hv
    have hle := Nat.le_of_dvd (show 0 < v-u by omega) (Nat.dvd_sub hv hu)
    omega
  have force (z : Nat) (hz : f ∣ z) (l : X < z) (r : z < U) (no : ¬ d ∣ z) :
      g ∣ z := cover z (mem_windowUnion.mpr ⟨l,r,f,hf,hz⟩) no
  have gb := force b base (by omega) (by omega)
    (off (Nat.dvd_mul_right d t) bounds.1 (by omega))
  have mid : d ∣ b+f := by
    by_contra hn
    have gm := force (b+f) (Nat.dvd_add base (Nat.dvd_refl f)) (by omega) (by omega) hn
    have gf : g ∣ f := by simpa using Nat.dvd_sub gm gb
    exact (Nat.not_le_of_lt hfg) (Nat.le_of_dvd hfpos gf)
  have le := Nat.le_of_dvd (show 0 < b+f-d*t by omega)
    (Nat.dvd_sub mid (Nat.dvd_mul_right d t))
  have gl := force (b+f+f) (Nat.dvd_add (Nat.dvd_add base (Nat.dvd_refl f)) (Nat.dvd_refl f))
    (by omega) (by omega) (off mid (by omega) (by omega))
  have gg := Nat.dvd_sub gl gb
  obtain ⟨q,hq⟩ := gg
  have q2 : 2 ≤ q := by
    by_contra hn
    have hle := Nat.mul_le_mul_left g (show q ≤ 1 by omega)
    rw [Nat.mul_one] at hle
    omega
  have hle := Nat.mul_le_mul_left g q2
  omega

/-- Cap-free minimum-step conclusion for the actual strict real window. -/
theorem real_nine_hit_le_every_positive_step {x : ℝ} {N d : Nat}
    {labels : List Nat}
    (hcard : (realWindowUnion x N labels).length ≤ 15)
    (h9 : 9 ≤ (hitRow (realWindowUnion x N labels) d).length) :
    ∀ f ∈ labels, 0 < f → d ≤ f := by
  intro f hf hfpos
  by_contra h
  have hgap := gap_packing (X := Nat.floor x) (U := Nat.ceil (x+3*(N : ℝ))) hf hfpos (show f < d by omega) h9
  change 17 ≤ (realWindowUnion x N labels).length at hgap
  omega

example : (windowUnion 6 64 [7, 6]).length = 17 := by decide
example : (windowUnion 10 100 [11, 10]).length = 17 := by decide
example : (windowUnion 1 19 [2, 1]).length = 17 := by decide

/-- Two distinct selected positive steps cannot both hit nine marks in a
packet of at most fifteen marks. Apply the minimum-step conclusion in both
directions; no maximal-row or width hypothesis is required. -/
theorem real_nine_hit_anchor_unique {x : ℝ} {N d f : Nat} {labels : List Nat}
    (hcard : (realWindowUnion x N labels).length ≤ 15)
    (hd : d ∈ labels) (hf : f ∈ labels) (hdpos : 0 < d) (hfpos : 0 < f)
    (hd9 : 9 ≤ (hitRow (realWindowUnion x N labels) d).length)
    (hf9 : 9 ≤ (hitRow (realWindowUnion x N labels) f).length) :
    d = f := by
  exact Nat.le_antisymm
    (real_nine_hit_le_every_positive_step hcard hd9 f hf hfpos)
    (real_nine_hit_le_every_positive_step hcard hf9 d hd hdpos)

-- Nine cannot be weakened to eight: both selected rows reach eight at 15 marks.
example : (windowUnion 1 17 [1, 2]).length = 15 ∧
    8 ≤ (hitRow (windowUnion 1 17 [1, 2]) 1).length ∧
    8 ≤ (hitRow (windowUnion 1 17 [1, 2]) 2).length := by decide

/-- Among three distinct positive selected steps, the largest cannot
hit eight marks in a strict real window with at most fifteen marks. -/
theorem real_eight_hit_exclusion {x : ℝ} {N d f g : Nat} {labels : List Nat}
    (cap : (realWindowUnion x N labels).length ≤ 15)
    (hf : f ∈ labels) (hg : g ∈ labels) (hp : 0 < f)
    (hfg : f < g) (hgd : g < d) :
    (hitRow (realWindowUnion x N labels) d).length ≤ 7 := by
  by_contra hn
  have hk : 8 ≤ (hitRow (realWindowUnion x N labels) d).length := by omega
  have h := two_smaller_force_extra (X := Nat.floor x)
    (U := Nat.ceil (x+3*(N : ℝ))) (k := 8) hf hg hp hfg hgd (by decide) hk
  change 2*8 ≤ (realWindowUnion x N labels).length at h
  omega

#print axioms two_smaller_force_extra
#print axioms real_eight_hit_exclusion
#print axioms gap_packing
#print axioms real_nine_hit_le_every_positive_step
#print axioms real_nine_hit_anchor_unique

end Erdos650NineHit

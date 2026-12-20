namespace Erdos650AnchorTightening

/-!
# Tightened exterior-mark hit caps and single-anchor pair closure

Pure core Lean 4 (no Mathlib) formalization of the arithmetic bridges stated in
`research/f3-book-anchor/README.md` §§2–4 (PR #145):

1. `ext_hit_cap_general`: If a row has `h` hits, at most `k` distinct exterior
   marks (each appearing at most once), and every three consecutive hits meet
   an exterior mark, then `h ≤ 3 * k + 2`.
2. Corollaries `no_exterior_hit_cap` (`h ≤ 2`), `one_exterior_hit_cap` (`h ≤ 5`),
   and `two_exterior_hit_cap` (`h ≤ 8`), matching §§3–4 exactly.
3. `pair_forces_off_six`: Combining the single-anchor residual
   (`(on = 8 ∧ 3 * d = N) ∨ on = 9`) with a 13-mark pair (`m = 15 ∧ q = 16`)
   forces `off = 6` when `on = 9` (and `off = 7` when `on = 8`).
4. `two_anchor_tightened_ledger`: Tightening the commensurate count from 10 to 9
   in the `m = 14` ledger closes every family with `q ≥ 15`.
-/

/-- Collect the distinct exterior marks hit in `[0, n)`. -/
def hitMarks {k : Nat} (ext : Nat → Option (Fin k)) : Nat → List (Fin k)
  | 0 => []
  | n + 1 =>
    match ext n with
    | none => hitMarks ext n
    | some e => e :: hitMarks ext n

theorem mem_hitMarks_iff {k : Nat} (ext : Nat → Option (Fin k)) (n : Nat) (e : Fin k) :
    e ∈ hitMarks ext n ↔ ∃ i, i < n ∧ ext i = some e := by
  induction n with
  | zero =>
    simp [hitMarks]
  | succ n ih =>
    simp only [hitMarks]
    cases he : ext n with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨i, hi, h⟩
        exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        by_cases hlt : i < n
        · exact ⟨i, hlt, h⟩
        · have : i = n := by omega
          rw [this, he] at h
          cases h
    | some e' =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, h⟩)
        · exact ⟨n, by omega, he⟩
        · exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        by_cases hlt : i < n
        · exact Or.inr ⟨i, hlt, h⟩
        · have : i = n := by omega
          rw [this, he] at h
          injection h with h'
          exact Or.inl h'.symm

/-- If `ext` is injective on `some` below `n`, then `hitMarks ext n` is duplicate-free. -/
theorem hitMarks_nodup {k : Nat} (ext : Nat → Option (Fin k)) (n : Nat)
    (hinj : ∀ i j, i < n → j < n → ∀ e, ext i = some e → ext j = some e → i = j) :
    (hitMarks ext n).Nodup := by
  induction n with
  | zero => simp [hitMarks]
  | succ n ih =>
    have hinj' : ∀ i j, i < n → j < n → ∀ e, ext i = some e → ext j = some e → i = j :=
      fun i j hi hj => hinj i j (by omega) (by omega)
    simp only [hitMarks]
    cases he : ext n with
    | none => exact ih hinj'
    | some e =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hinj'⟩
      intro hmem
      obtain ⟨i, hi, hei⟩ := (mem_hitMarks_iff ext n e).mp hmem
      have : i = n := hinj i n (by omega) (by omega) e hei he
      omega

/-- Pigeonhole on a duplicate-free list in `Fin k`: its length is at most `k`. -/
theorem nodup_fin_length_le : ∀ {k : Nat} (xs : List (Fin k)), xs.Nodup → xs.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro xs _
    cases xs with
    | nil => simp
    | cons x _ => exact Fin.elim0 x
  | succ k ih =>
    intro xs hnodup
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.nodup_cons] at hnodup
      let drop (y : Fin (k + 1)) (h : y ≠ x) : Fin k :=
        if hy : y.val < x.val then ⟨y.val, by omega⟩
        else ⟨y.val - 1, by omega⟩
      have drop_inj : ∀ y1 y2 (h1 : y1 ≠ x) (h2 : y2 ≠ x), drop y1 h1 = drop y2 h2 → y1 = y2 := by
        intro y1 y2 h1 h2 heq
        have hv : (drop y1 h1).val = (drop y2 h2).val := congrArg Fin.val heq
        by_cases c1 : y1.val < x.val <;> by_cases c2 : y2.val < x.val <;>
          simp only [drop, c1, c2, ↓reduceDIte] at hv
        · exact Fin.ext hv
        · have : y2.val ≠ x.val := fun h => h2 (Fin.ext h)
          omega
        · have : y1.val ≠ x.val := fun h => h1 (Fin.ext h)
          omega
        · have h1v : y1.val ≠ x.val := fun h => h1 (Fin.ext h)
          have h2v : y2.val ≠ x.val := fun h => h2 (Fin.ext h)
          exact Fin.ext (by omega)
      let ys : List (Fin k) := xs.pmap drop (fun y hy => fun heq => hnodup.1 (heq ▸ hy))
      have hys_len : ys.length = xs.length := List.length_pmap ..
      have hys_nodup : ys.Nodup := by
        clear hys_len
        have hsub : ∀ {zs : List (Fin (k + 1))} (hz : ∀ y ∈ zs, y ≠ x),
            zs.Nodup → (zs.pmap drop hz).Nodup := by
          intro zs
          induction zs with
          | nil => intro _ _; simp
          | cons z zs ihz =>
            intro hz hnd
            rw [List.nodup_cons] at hnd
            simp only [List.pmap_cons, List.nodup_cons]
            refine ⟨?_, ihz (fun y hy => hz y (by simp [hy])) hnd.2⟩
            intro hmem
            rw [List.mem_pmap] at hmem
            obtain ⟨y, hy, hyeq⟩ := hmem
            have heq := drop_inj y z (hz y (by simp [hy])) (hz z (by simp)) hyeq
            exact hnd.1 (heq ▸ hy)
        exact hsub _ hnodup.2
      have := ih ys hys_nodup
      simp only [List.length_cons]
      omega

/-- Every three consecutive indices in `[0, 3 * q)` contribute at least `q`
hits to `hitMarks ext (3 * q)`. -/
theorem hitMarks_length_ge_of_triple_cover {k : Nat} (ext : Nat → Option (Fin k)) :
    ∀ q : Nat,
      (∀ i, i + 2 < 3 * q → ext i ≠ none ∨ ext (i + 1) ≠ none ∨ ext (i + 2) ≠ none) →
      q ≤ (hitMarks ext (3 * q)).length := by
  intro q
  induction q with
  | zero => intro _; omega
  | succ q ih =>
    intro hcov
    have hprev := ih (fun i hi => hcov i (by omega))
    have hlast := hcov (3 * q) (by omega)
    simp only [Nat.mul_succ, hitMarks]
    cases h2 : ext (3 * q + 2) <;> cases h1 : ext (3 * q + 1) <;> cases h0 : ext (3 * q)
    · rcases hlast with hh | hh | hh
      · exact absurd h0 hh
      · exact absurd h1 hh
      · exact absurd h2 hh
    all_goals simp only [List.length_cons]; omega

/-- General exterior-mark hit cap: if a row of `h` hits meets at most `k` distinct
exterior marks (each appearing at most once) and every three consecutive hits
contain an exterior mark, then `h ≤ 3 * k + 2`. -/
theorem ext_hit_cap_general {k h : Nat} (ext : Nat → Option (Fin k))
    (hinj : ∀ i j, i < h → j < h → ∀ e, ext i = some e → ext j = some e → i = j)
    (hcov : ∀ i, i + 2 < h → ext i ≠ none ∨ ext (i + 1) ≠ none ∨ ext (i + 2) ≠ none) :
    h ≤ 3 * k + 2 := by
  let q : Nat := h / 3
  have h3q_le : 3 * q ≤ h := by omega
  have hnodup := hitMarks_nodup ext (3 * q)
    (fun i j hi hj => hinj i j (by omega) (by omega))
  have hlen_le := nodup_fin_length_le (hitMarks ext (3 * q)) hnodup
  have hlen_ge := hitMarks_length_ge_of_triple_cover ext q
    (fun i hi => hcov i (by omega))
  omega

/-- With zero exterior marks, a row meeting an exterior mark in every triple has `h ≤ 2`. -/
theorem no_exterior_hit_cap {h : Nat} (ext : Nat → Option (Fin 0))
    (hcov : ∀ i, i + 2 < h → ext i ≠ none ∨ ext (i + 1) ≠ none ∨ ext (i + 2) ≠ none) :
    h ≤ 2 :=
  ext_hit_cap_general ext (fun _ _ _ _ e => Fin.elim0 e) hcov

/-- With one exterior mark, a row meeting an exterior mark in every triple has `h ≤ 5`. -/
theorem one_exterior_hit_cap {h : Nat} (ext : Nat → Option (Fin 1))
    (hinj : ∀ i j, i < h → j < h → ∀ e, ext i = some e → ext j = some e → i = j)
    (hcov : ∀ i, i + 2 < h → ext i ≠ none ∨ ext (i + 1) ≠ none ∨ ext (i + 2) ≠ none) :
    h ≤ 5 :=
  ext_hit_cap_general ext hinj hcov

/-- With two exterior marks, a row meeting an exterior mark in every triple has `h ≤ 8` (§4). -/
theorem two_exterior_hit_cap {h : Nat} (ext : Nat → Option (Fin 2))
    (hinj : ∀ i j, i < h → j < h → ∀ e, ext i = some e → ext j = some e → i = j)
    (hcov : ∀ i, i + 2 < h → ext i ≠ none ∨ ext (i + 1) ≠ none ∨ ext (i + 2) ≠ none) :
    h ≤ 8 :=
  ext_hit_cap_general ext hinj hcov

/-- Combining the single-anchor residual with a 13-mark pair (`m = 15, q = 16`):
a 9-hit anchor forces `off = 6`; an 8-hit anchor (with `3d = N`) forces `off = 7`. -/
theorem pair_forces_off_six (N d on off q : Nat)
    (hres : 5 ≤ off ∧ ((on = 8 ∧ 3 * d = N) ∨ on = 9))
    (hpair : on + off = 15 ∧ q = 16) :
    q = 16 ∧ ((on = 9 ∧ off = 6) ∨ (on = 8 ∧ 3 * d = N ∧ off = 7)) := by
  rcases hres.2 with ⟨h8, h3d⟩ | h9
  · exact ⟨hpair.2, Or.inr ⟨h8, h3d, by omega⟩⟩
  · exact ⟨hpair.2, Or.inl ⟨h9, by omega⟩⟩

/-- Tightening the commensurate count from 10 to 9 in the `m = 14` ledger leaves
`q ≤ 14`, ruling out every family with `q ≥ 15`. -/
theorem two_anchor_tightened_ledger (q c b e : Nat)
    (hq : 15 ≤ q) (hc : c ≤ 9) (hb : b ≤ 4) (he : e ≤ 1)
    (hcount : q ≤ c + b + e) : False := by
  omega

#print axioms ext_hit_cap_general
#print axioms no_exterior_hit_cap
#print axioms one_exterior_hit_cap
#print axioms two_exterior_hit_cap
#print axioms pair_forces_off_six
#print axioms two_anchor_tightened_ledger

end Erdos650AnchorTightening

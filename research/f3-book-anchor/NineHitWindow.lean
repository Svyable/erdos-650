import Std
set_option warningAsError true
set_option autoImplicit false
namespace Erdos650NineHit

/-- Positive common gaps use at least nine copies of the larger nearby step.
The proof compares the two gap quotients directly, with no appeal to gcd. -/
theorem common_gap_at_least_nine {d f gap : Nat}
    (hf : 0 < f) (hfd : f < d) (hclose : 9 * d ≤ 10 * f)
    (hgap : 0 < gap) (hdvd : d ∣ gap) (hfvd : f ∣ gap) :
    9 * d ≤ gap := by
  obtain ⟨p, hp⟩ := hdvd
  obtain ⟨q, hq⟩ := hfvd
  have hp_pos : 0 < p := by
    by_cases hzero : p = 0
    · simp [hzero] at hp
      omega
    · omega
  have hmul : d * p = f * q := hp.symm.trans hq
  have hpq : p < q := by
    by_cases hP : p < q
    · exact hP
    have h₁ := Nat.mul_le_mul_left f (show q ≤ p by omega)
    have h₂ := Nat.mul_lt_mul_of_pos_right hfd hp_pos
    omega
  have hmargin : 9 * q ≤ 10 * p := by
    by_cases hM : 9 * q ≤ 10 * p
    · exact hM
    exfalso
    have h₁ := Nat.mul_lt_mul_of_pos_left (show 10*p < 9*q by omega) hf
    have h₂ : f * (9 * q) ≤ f * (10 * p) := by
      calc
        f * (9 * q) = 9 * (f * q) := Nat.mul_left_comm _ _ _
        _ = (9 * d) * p := by rw [← hmul, Nat.mul_assoc]
        _ ≤ (10 * f) * p := Nat.mul_le_mul_right p hclose
        _ = f * (10 * p) := by rw [Nat.mul_assoc, Nat.mul_left_comm 10]
    omega
  have h₉ : 9 ≤ p := by omega
  simpa [hp, Nat.mul_comm] using Nat.mul_le_mul_left d h₉

def divisibleBy (d v : Nat) : Bool := decide (d ∣ v)

@[simp] theorem divisibleBy_eq_true {d v : Nat} : divisibleBy d v = true ↔ d ∣ v := by
  simp [divisibleBy]

def hitRow (marks : List Nat) (d : Nat) : List Nat := marks.filter (divisibleBy d)

def commonRow (marks : List Nat) (d f : Nat) : List Nat :=
  marks.filter (fun v => divisibleBy d v && divisibleBy f v)

private theorem commonRow_mem {marks : List Nat} {d f v : Nat}
    (h : v ∈ commonRow marks d f) : v ∈ marks ∧ d ∣ v ∧ f ∣ v := by
  simpa [commonRow] using h

private theorem full_row_counts {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter q).length ≤
      xs.length + (xs.filter (fun v => p v && q v)).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at * <;> omega

/-- Common hits inject into the two halves of any interval of width at most
ten anchor steps; the upper endpoint can itself be included. -/
theorem common_row_card_at_most_two {X U d f : Nat} {marks : List Nat}
    (hf : 0 < f) (hfd : f < d) (hclose : 9 * d ≤ 10 * f)
    (hwidth : U ≤ X + 10 * d + 1) (hmarks : marks.Nodup)
    (hinside : ∀ v ∈ marks, X < v ∧ v < U) :
    (commonRow marks d f).length ≤ 2 := by
  let C := commonRow marks d f
  let side (v : Nat) : Bool := decide (v ≤ X + 5*d)
  have sep : ∀ a ∈ C, ∀ b ∈ C, a < b → side a ≠ side b := by
    intro a ha b hb hab he
    obtain ⟨ha, hda, hfa⟩ := commonRow_mem ha
    obtain ⟨hb, hdb, hfb⟩ := commonRow_mem hb
    obtain ⟨ha, _⟩ := hinside a ha
    obtain ⟨_, hb⟩ := hinside b hb
    have hg := common_gap_at_least_nine hf hfd hclose (show 0 < b - a by omega)
      (Nat.dvd_sub hdb hda) (Nat.dvd_sub hfb hfa)
    by_cases hs : a ≤ X + 5*d
    · have he' : side b = true := he ▸ decide_eq_true hs
      have hb' : b ≤ X + 5*d := of_decide_eq_true he'
      omega
    · have he' : side a = false := decide_eq_false hs
      have hf' : side b = false := he ▸ he'
      have hb' : ¬ b ≤ X + 5*d := of_decide_eq_false hf'
      omega
  have hnod : C.Nodup := List.Sublist.nodup List.filter_sublist hmarks
  have hnodMap : (C.map side).Nodup :=
    List.pairwise_map.mpr (hnod.imp_of_mem (fun ha hb hne he =>
      (Nat.lt_or_gt_of_ne hne).elim
        (fun h => sep _ ha _ hb h he)
        (fun h => sep _ hb _ ha h he.symm)))
  have hsub : C.map side ⊆ [false, true] := by
    intro v _
    cases v <;> simp
  simpa [C] using hnodMap.length_le_of_subset hsub

/-- The first nine multiples following the open lower endpoint are present
whenever the window has length strictly greater than nine steps. -/
theorem at_least_n_hits {X U f n : Nat} {marks : List Nat}
    (hf : 0 < f) (hwidth : X + n * f < U)
    (hfull : ∀ v : Nat, f ∣ v → X < v → v < U → v ∈ marks) :
    n ≤ (hitRow marks f).length := by
  let k := X / f
  have hdiv := Nat.div_add_mod X f
  have hmod := Nat.mod_lt X hf
  let v (i : Nat) := f * (k + 1 + i)
  have hNod : ((List.range n).map v).Nodup :=
    List.nodup_range.map v (fun i j h hEq =>
      h (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hf hEq)))
  have hSub : (List.range n).map v ⊆ hitRow marks f := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    have hi' := List.mem_range.mp hi
    have hdvd : f ∣ v i := ⟨k + 1 + i, rfl⟩
    have hv : v i = f*k + f*(1+i) := by simp [v, Nat.mul_add, Nat.add_assoc]
    have hlow := Nat.mul_le_mul_left f (show 1 ≤ 1+i by omega)
    have hupper := Nat.mul_le_mul_left f (show 1+i ≤ n by omega)
    have hk : f*k + X % f = X := hdiv
    have hn : f*n = n*f := Nat.mul_comm _ _
    exact List.mem_filter.mpr ⟨hfull _ hdvd (by omega) (by omega),
      divisibleBy_eq_true.mpr hdvd⟩
  simpa using hNod.length_le_of_subset hSub

theorem at_least_nine_hits {X U f : Nat} {marks : List Nat}
    (hf : 0 < f) (hwidth : X + 9 * f < U)
    (hfull : ∀ v : Nat, f ∣ v → X < v → v < U → v ∈ marks) :
    9 ≤ (hitRow marks f).length := by
  exact at_least_n_hits hf hwidth hfull

/-- The nine-hit anchor is minimal among the selected steps. Both integer
endpoint phases of a strict real width-3N window are covered: the permitted
effective strict upper endpoint is X+3N or X+3N+1. -/
theorem nine_hit_anchor_le_step {X U N d f : Nat} {marks : List Nat}
    (hf : 0 < f) (hsmall : 3 * N ≤ 10 * f)
    (hdscale : 3 * d ≤ N) (hmarks : marks.Nodup)
    (hcard : marks.length ≤ 15) (hanchor : 9 ≤ (hitRow marks d).length)
    (hwidth₁ : X + 3 * N ≤ U) (hwidth₂ : U ≤ X + 3 * N + 1)
    (hinside : ∀ v ∈ marks, X < v ∧ v < U)
    (hfull : ∀ v : Nat, f ∣ v → X < v → v < U → v ∈ marks) :
    d ≤ f := by
  apply Nat.le_of_not_gt
  intro hfd
  have hfcard := at_least_nine_hits hf (show X + 9*f < U by omega) hfull
  have hinters := common_row_card_at_most_two (d := d) hf hfd
    (show 9*d ≤ 10*f by omega) (show U ≤ X + 10*d + 1 by omega) hmarks hinside
  have hcount : (hitRow marks d).length + (hitRow marks f).length ≤
      marks.length + (commonRow marks d f).length :=
    full_row_counts (divisibleBy d) (divisibleBy f) marks
  omega

#print axioms common_gap_at_least_nine
#print axioms common_row_card_at_most_two
#print axioms at_least_nine_hits
#print axioms nine_hit_anchor_le_step


/-- Canonical finite union of all selected divisibility rows for either integer
phase of a strict real window. Enumerating a range makes distinctness automatic. -/
def windowUnion (X U : Nat) (labels : List Nat) : List Nat :=
  (List.range U).filter (fun v => decide (X < v) && labels.any (fun f => divisibleBy f v))

theorem mem_windowUnion {X U v : Nat} {labels : List Nat} :
    v ∈ windowUnion X U labels ↔ X < v ∧ v < U ∧ ∃ f ∈ labels, f ∣ v := by
  simp [windowUnion, List.any_eq_true, and_left_comm]

/-- The nine-hit minimum-step statement directly on the actual canonical
row union, with no separate completeness or duplicate-freeness hypotheses. -/
theorem nine_hit_anchor_le_selected_step (X U N d f : Nat) (labels : List Nat)
    (hf : f ∈ labels) (hsteps : ∀ a ∈ labels, 0 < a ∧ 3*N ≤ 10*a)
    (hdscale : 3*d ≤ N) (hcard : (windowUnion X U labels).length ≤ 15)
    (hanchor : 9 ≤ (hitRow (windowUnion X U labels) d).length)
    (hwidth₁ : X + 3*N ≤ U) (hwidth₂ : U ≤ X + 3*N + 1) :
    d ≤ f := by
  have hnod : (windowUnion X U labels).Nodup :=
    List.Sublist.nodup List.filter_sublist List.nodup_range
  apply nine_hit_anchor_le_step (hsteps _ hf).1 (hsteps _ hf).2 hdscale hnod
    hcard hanchor hwidth₁ hwidth₂
  · intro v hv
    exact ⟨(mem_windowUnion.mp hv).1, (mem_windowUnion.mp hv).2.1⟩
  · intro v hv hl hu
    exact mem_windowUnion.mpr ⟨hl, hu, f, hf, hv⟩

-- The two exact endpoint phases, and the exceptional aligned seam fixture.
example : windowUnion 10 40 [10] = [20, 30] := by decide
example : windowUnion 10 41 [10] = [20, 30, 40] := by decide
example : (hitRow (windowUnion 3 21 [2, 3]) 2).length = 9 := by decide
example : (windowUnion 3 21 [2, 3]).filter (fun v => !divisibleBy 2 v) = [9, 15] := by decide

#print axioms mem_windowUnion
#print axioms nine_hit_anchor_le_selected_step


/-- A canonical full row of exactly nine hits bounds the real width
parameter by ten anchor steps, whichever integer endpoint phase occurs. -/
theorem nine_hit_width_bound (X U N d : Nat) (labels : List Nat)
    (hd : 0 < d) (hdmem : d ∈ labels) (hu : X+3*N ≤ U)
    (h9 : (hitRow (windowUnion X U labels) d).length = 9) :
    3*N ≤ 10*d := by
  by_cases h : 3*N ≤ 10*d
  · exact h
  have h10 : 10 ≤ (hitRow (windowUnion X U labels) d).length := by
    apply at_least_n_hits hd (show X+10*d < U by omega)
    intro v dv hv₁ hv₂
    exact mem_windowUnion.mpr ⟨hv₁, hv₂, d, hdmem, dv⟩
  omega

#print axioms at_least_n_hits
#print axioms nine_hit_width_bound

end Erdos650NineHit

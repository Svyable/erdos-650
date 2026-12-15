import PackedAdapter

namespace BridgeLab
open Erdos650Fourteen.MiddleThree

def evalForm (v : Nat → Int) (kind a b c d : Nat) : Int :=
  let x := fun i => if i < 14 then v i else 0
  match kind with
  | 0 => x a + x c - 2*x b
  | 1 => x b - x a - x d + x c
  | 2 => x (a+1) - x a
  | 3 => x 0
  | 4 => 3*x 13 - x 12
  | 5 => x a - x 13
  | 6 => x a - 2*x 13
  | 7 => x 13 - x a
  | 8 => 2*x 13 - x a
  | 9 => x 13
  | 10 | 11 | 14 | 15 => x 13 - x b + x a
  | 12 => 2*x a - x b - x 0
  | 13 => x 12 - 2*x b + x a
  | 16 => x a - x 13
  | 17 => x a - 2*x 13
  | _ => 0

def val14 (v : Nat → Int) : List Int := (List.range 14).map v

theorem dot_unit14 (v : Nat → Int) (i : Nat) (hi : i ≤ 16) :
    dot (unit14 i) (val14 v) = if i < 14 then v i else 0 := by
  interval_cases i <;> simp [unit14, val14, List.range_succ, dot]

theorem eval_row (v : Nat → Int) (kind a b c d : Nat) (hk : kind < 32)
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    dot (formRow kind a b c d) (val14 v) = evalForm v kind a b c d := by
  have pa := dot_unit14 v a (by omega)
  have pb := dot_unit14 v b (by omega)
  have pc := dot_unit14 v c (by omega)
  have pd := dot_unit14 v d (by omega)
  have pa1 := dot_unit14 v (a+1) (by omega)
  have p0 := dot_unit14 v 0 (by decide)
  have p12 := dot_unit14 v 12 (by decide)
  have p13 := dot_unit14 v 13 (by decide)
  interval_cases kind <;> simp [formRow, dot_combine, evaluated, sparse,
    evalForm, pa, pb, pc, pd, pa1, p0, p12, p13] <;> (try split_ifs) <;> ring

def decEval (v : Nat → Int) (n : Nat) :=
  evalForm v (decKind n) (n / 4096 % 16) (n / 256 % 16) (n / 16 % 16) (n % 16)

theorem decoded_eval (v : Nat → Int) (n : Nat) :
    dot (decRow n) (val14 v) = decEval v n := by
  unfold decRow decEval decKind
  exact eval_row _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem exists_positive (xs : List Int) (h : 0 < xs.sum) : ∃ x ∈ xs, 0 < x := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : 0 < a
    · exact ⟨a,by simp,ha⟩
    · have hs : 0 < xs.sum := by simp only [List.sum_cons] at h; omega
      obtain ⟨x,hx,hp⟩ := ih hs
      exact ⟨x,List.mem_cons_of_mem _ hx,hp⟩

/-- The existing certificate validates strict/non-strict row semantics
for any integer coordinate model satisfying the decoded geometric rows. -/
theorem checked_no_model (p : List Nat) (v : Nat → Int)
    (h : checkPackedPattern p = true)
    (heq : ∀ n ∈ p, isEqKind (decKind n) = true → decEval v n = 0)
    (hweak : ∀ n ∈ p, isEqKind (decKind n) = false → 0 ≤ decEval v n)
    (hstrict : ∀ n ∈ p, isStrictKind (decKind n) = true → 0 < decEval v n) : False := by
  have hc := h
  simp only [checkPackedPattern, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨hlen,hz⟩,hall⟩,hpos⟩ := hc
  have hs (n : Nat) (hn : n ∈ p) (he : isEqKind (decKind n) = false) :
      0 ≤ decCoeff n := by
    have q := (List.all_eq_true.mp hall n hn)
    change (decide ((decCoeff n).natAbs ≤ 200) &&
      (isEqKind (decKind n) || decide (0 ≤ decCoeff n))) = true at q
    simp [he] at q
    exact q.2
  have evals : evaluated (val14 v) (rows p) =
      p.map (fun n => decCoeff n * decEval v n) := by
    simp [evaluated,rows,decoded_eval,Function.comp_def]
  have strictsum : 0 < (p.map (fun n => if isStrictKind (decKind n) then decCoeff n else 0)).sum := by
    have hh := fold_sum p (fun n => if isStrictKind (decKind n) then decCoeff n else 0) 0
    change 0 < p.foldl (fun acc n => if isStrictKind (decKind n) then acc + decCoeff n else acc) 0 at hpos
    have eq : ∀ (xs : List Nat) (z : Int),
      xs.foldl (fun acc n => if isStrictKind (decKind n) then acc+decCoeff n else acc) z =
        xs.foldl (fun acc n => acc + (if isStrictKind (decKind n) then decCoeff n else 0)) z := by
      intro xs
      induction xs with
      | nil => simp
      | cons a xs ih =>
        intro z
        cases ht : isStrictKind (decKind a) <;> simp [ht,ih]
    rw [eq,hh,zero_add] at hpos
    exact hpos
  apply checked_farkas p (val14 v) h
  · rw [evals]
    intro x hx
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    by_cases he : isEqKind (decKind n) = true
    · rw [heq n hn he,mul_zero]
    · have he' : isEqKind (decKind n) = false := by cases h : isEqKind (decKind n) <;> simp_all
      exact mul_nonneg (hs n hn he') (hweak n hn he')
  · rw [evals]
    obtain ⟨x,hx,hxp⟩ := exists_positive _ strictsum
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    by_cases ht : isStrictKind (decKind n) = true
    · simp only [ht,ite_true] at hxp
      exact ⟨_,List.mem_map.mpr ⟨n,hn,rfl⟩,mul_pos hxp (hstrict n hn ht)⟩
    · simp [ht] at hxp

end BridgeLab
#print axioms BridgeLab.checked_no_model


namespace BridgeLab
open Erdos650Fourteen.MiddleThree

/-- The identical equal-gap pattern attached to the two residual leaves
of (4,5,4). This checks the literal decoded equations, not an LP result. -/
theorem gap_fixture (v : Nat → Int)
    (h0 : decEval v 534774944 = 0)
    (h1 : decEval v 534775216 = 0)
    (h2 : decEval v 538973600 = 0)
    (h3 : decEval v 538973872 = 0) :
    v 4 - v 0 = v 6 - v 1 := by
  norm_num [decEval, decKind, evalForm] at h0 h1 h2 h3
  omega

/-- Both stored forced-gap certificates have the same decoded row set. -/
theorem gap_fixture_excludes (v : Nat → Int)
    (he : ∀ n ∈ ([534774944,534775216,538973600,538973872] : List Nat),
      decEval v n = 0)
    (hd : v 4 - v 0 ≠ v 6 - v 1) : False := by
  exact hd (gap_fixture v (he _ (by decide)) (he _ (by decide))
    (he _ (by decide)) (he _ (by decide)))

end BridgeLab
#print axioms BridgeLab.gap_fixture_excludes

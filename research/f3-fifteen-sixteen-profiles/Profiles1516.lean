set_option autoImplicit false
set_option warningAsError true

/-!
# Erdős 650 open-3N: fifteen/sixteen-label profile enumeration

Core-only finite enumeration extending the PR39 (Ferrers/reflection),
PR41 (aligned slots) and PR40/42 (dense rank packet) mechanisms from
fourteen labels to fifteen and sixteen.  This file proves the *numeric*
enumeration layer exactly: the hypotheses are precisely the necessary
conditions those mechanisms supply for a deficient window, and the
conclusions are the exact surviving profile lists (both directions).

Regular deficient window, `K` labels, `K-1` marks, strip profile
`(l,m,r)`, `l+m+r = K-1`:
  rectangle `K ≤ l*m`, `K ≤ m*r`;
  extreme   `2K ≤ (l-1)*m + m*(r-1) + m + 1`;
  Ferrers   `K ≤ ferrers m r (l*m-K)`, `K ≤ ferrers m l (r*m-K)`.
Aligned deficient window, `K` labels including the scale, at most `K-1`
marks, strict-strip profile `(l,m,r)`, `l+m+r ≤ K-3`, `s = K-1`:
  rectangle `s ≤ l*m`, `s ≤ m*r`;
  slots     `s ≤ ferrers m r (l*m-s+1) + r + (r-1)` (PR41 direction).
The mirror slot bound is *not* assumed; computationally it kills no
extra profile at `K = 15, 16` (see `check_profiles.py`).

Packet layer: the two dense fifteen-label regular survivors `(5,3,6)`
and `(6,3,5)` are killed by the rank-packet mechanism exactly as
`(5,3,5)` was at fourteen labels: every accepted packet contains a
four-triple core forcing two distinct first-cut edges to share a gap.
The sixteen-label dense survivor `(6,3,6)` is killed computationally
(232 accepted packets, all with a forced left gap; `check_profiles.py`),
not in Lean here.

Nothing here proves `f₃(15) = 15` or `f₃(16) = 16`, and nothing
addresses the original open-2N Erdős problem.  Survival means only
that these mechanisms do not exclude the profile.
-/

namespace Erdos650Profiles1516

/-- Ferrers count `∑ j ∈ [1,r], min m (j+d)`, as in PR39. -/
def ferrers : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | m, r + 1, d => ferrers m r d + min m (r + 1 + d)

theorem ferrers_spot :
    ferrers 3 5 1 = 14 ∧ ferrers 7 2 2 = 7 ∧ ferrers 5 3 3 = 14 := by
  decide

/-- Seventeen regular fifteen-label profiles survive rectangle +
extreme + Ferrers (20 rectangle profiles, extreme kills none,
Ferrers kills `(2,8,4)`, `(2,10,2)`, `(4,8,2)`). -/
def Regular15 : List (Nat × Nat × Nat) :=
  [(2,9,3),(3,5,6),(3,6,5),(3,7,4),(3,8,3),(3,9,2),(4,4,6),(4,5,5),
   (4,6,4),(4,7,3),(5,3,6),(5,4,5),(5,5,4),(5,6,3),(6,3,5),(6,4,4),(6,5,3)]

/-- Twenty-two regular sixteen-label profiles survive (25 rectangle,
extreme kills none, Ferrers kills `(2,8,5)`, `(2,11,2)`, `(5,8,2)`). -/
def Regular16 : List (Nat × Nat × Nat) :=
  [(2,9,4),(2,10,3),(3,6,6),(3,7,5),(3,8,4),(3,9,3),(3,10,2),(4,4,7),
   (4,5,6),(4,6,5),(4,7,4),(4,8,3),(4,9,2),(5,4,6),(5,5,5),(5,6,4),
   (5,7,3),(6,3,6),(6,4,5),(6,5,4),(6,6,3),(7,4,4)]

/-- Seven aligned fifteen-label strict profiles survive rectangle +
slots (9 rectangle, slots kill `(2,7,2)`, `(2,8,2)`). -/
def Aligned15 : List (Nat × Nat × Nat) :=
  [(2,7,3),(3,5,3),(3,5,4),(3,6,3),(3,7,2),(4,4,4),(4,5,3)]

/-- Fifteen aligned sixteen-label strict profiles survive (18
rectangle, slots kill `(2,8,2)`, `(2,9,2)`, `(3,5,3)`). -/
def Aligned16 : List (Nat × Nat × Nat) :=
  [(2,8,3),(3,5,4),(3,5,5),(3,6,3),(3,6,4),(3,7,3),(3,8,2),(4,4,4),
   (4,4,5),(4,5,3),(4,5,4),(4,6,3),(5,3,5),(5,4,4),(5,5,3)]

/-- Counts, so the lists cannot silently shrink or grow. -/
theorem profile_counts :
    Regular15.length = 17 ∧ Regular16.length = 22 ∧
    Aligned15.length = 7 ∧ Aligned16.length = 15 := by
  decide

/-- Regular necessary conditions at `K` labels, as a Bool. -/
def condRegular (K l m r : Nat) : Bool :=
  decide (l + m + r + 1 = K) && decide (K ≤ l * m) && decide (K ≤ m * r) &&
  decide (2 * K ≤ (l - 1) * m + m * (r - 1) + m + 1) &&
  decide (K ≤ ferrers m r (l * m - K)) && decide (K ≤ ferrers m l (r * m - K))

/-- Aligned necessary conditions at `K` labels (PR41 slot direction). -/
def condAligned (K l m r : Nat) : Bool :=
  decide (l + m + r + 3 ≤ K) && decide (K - 1 ≤ l * m) && decide (K - 1 ≤ m * r) &&
  decide (K - 1 ≤ ferrers m r (l * m - (K - 1) + 1) + r + (r - 1))

/-- Exhaustive check: every triple below `K` satisfying `cond` is listed. -/
def checkProfiles (K : Nat) (cond : Nat → Nat → Nat → Bool)
    (survivors : List (Nat × Nat × Nat)) : Bool :=
  (List.range K).all fun l => (List.range K).all fun m =>
    (List.range K).all fun r =>
      !cond l m r || decide ((l, m, r) ∈ survivors)

theorem mem_of_check {K : Nat} {cond : Nat → Nat → Nat → Bool}
    {survivors : List (Nat × Nat × Nat)}
    (hcheck : checkProfiles K cond survivors = true)
    {l m r : Nat} (hl : l < K) (hm : m < K) (hr : r < K)
    (hc : cond l m r = true) : (l, m, r) ∈ survivors := by
  have h1 := List.all_eq_true.mp hcheck l (List.mem_range.mpr hl)
  have h2 := List.all_eq_true.mp h1 m (List.mem_range.mpr hm)
  have h3 := List.all_eq_true.mp h2 r (List.mem_range.mpr hr)
  rw [hc] at h3
  simp only [Bool.not_true, Bool.false_or] at h3
  exact of_decide_eq_true h3

theorem cond_of_mem {cond : Nat → Nat → Nat → Bool}
    {survivors : List (Nat × Nat × Nat)}
    (hcheck : survivors.all (fun p => cond p.1 p.2.1 p.2.2) = true)
    {l m r : Nat} (h : (l, m, r) ∈ survivors) : cond l m r = true :=
  List.all_eq_true.mp hcheck (l, m, r) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem regular15_check : checkProfiles 15 (condRegular 15) Regular15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem regular16_check : checkProfiles 16 (condRegular 16) Regular16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aligned15_check : checkProfiles 15 (condAligned 15) Aligned15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aligned16_check : checkProfiles 16 (condAligned 16) Aligned16 = true := by
  decide +kernel

theorem regular15_survivors_cond :
    Regular15.all (fun p => condRegular 15 p.1 p.2.1 p.2.2) = true := by decide

theorem regular16_survivors_cond :
    Regular16.all (fun p => condRegular 16 p.1 p.2.1 p.2.2) = true := by decide

theorem aligned15_survivors_cond :
    Aligned15.all (fun p => condAligned 15 p.1 p.2.1 p.2.2) = true := by decide

theorem aligned16_survivors_cond :
    Aligned16.all (fun p => condAligned 16 p.1 p.2.1 p.2.2) = true := by decide

/-- Exact regular fifteen-label enumeration. -/
theorem regular15_exact (l m r : Nat) :
    (l + m + r = 14 ∧ 15 ≤ l * m ∧ 15 ≤ m * r ∧
      30 ≤ (l - 1) * m + m * (r - 1) + m + 1 ∧
      15 ≤ ferrers m r (l * m - 15) ∧ 15 ≤ ferrers m l (r * m - 15))
    ↔ (l, m, r) ∈ Regular15 := by
  constructor
  · rintro ⟨hsum, h1, h2, h3, h4, h5⟩
    apply mem_of_check regular15_check (by omega) (by omega) (by omega)
    simp only [condRegular, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨by omega, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  · intro h
    have hc := cond_of_mem regular15_survivors_cond h
    simp only [condRegular, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hsum, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    exact ⟨by omega, h1, h2, h3, h4, h5⟩

/-- Exact regular sixteen-label enumeration. -/
theorem regular16_exact (l m r : Nat) :
    (l + m + r = 15 ∧ 16 ≤ l * m ∧ 16 ≤ m * r ∧
      32 ≤ (l - 1) * m + m * (r - 1) + m + 1 ∧
      16 ≤ ferrers m r (l * m - 16) ∧ 16 ≤ ferrers m l (r * m - 16))
    ↔ (l, m, r) ∈ Regular16 := by
  constructor
  · rintro ⟨hsum, h1, h2, h3, h4, h5⟩
    apply mem_of_check regular16_check (by omega) (by omega) (by omega)
    simp only [condRegular, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨by omega, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  · intro h
    have hc := cond_of_mem regular16_survivors_cond h
    simp only [condRegular, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hsum, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    exact ⟨by omega, h1, h2, h3, h4, h5⟩

/-- Exact aligned fifteen-label enumeration (PR41 slot direction). -/
theorem aligned15_exact (l m r : Nat) :
    (l + m + r ≤ 12 ∧ 14 ≤ l * m ∧ 14 ≤ m * r ∧
      14 ≤ ferrers m r (l * m - 14 + 1) + r + (r - 1))
    ↔ (l, m, r) ∈ Aligned15 := by
  constructor
  · rintro ⟨hsum, h1, h2, h4⟩
    apply mem_of_check aligned15_check (by omega) (by omega) (by omega)
    simp only [condAligned, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by omega, h1⟩, h2⟩, h4⟩
  · intro h
    have hc := cond_of_mem aligned15_survivors_cond h
    simp only [condAligned, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hsum, h1⟩, h2⟩, h4⟩ := hc
    exact ⟨by omega, h1, h2, h4⟩

/-- Exact aligned sixteen-label enumeration (PR41 slot direction). -/
theorem aligned16_exact (l m r : Nat) :
    (l + m + r ≤ 13 ∧ 15 ≤ l * m ∧ 15 ≤ m * r ∧
      15 ≤ ferrers m r (l * m - 15 + 1) + r + (r - 1))
    ↔ (l, m, r) ∈ Aligned16 := by
  constructor
  · rintro ⟨hsum, h1, h2, h4⟩
    apply mem_of_check aligned16_check (by omega) (by omega) (by omega)
    simp only [condAligned, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by omega, h1⟩, h2⟩, h4⟩
  · intro h
    have hc := cond_of_mem aligned16_survivors_cond h
    simp only [condAligned, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hsum, h1⟩, h2⟩, h4⟩ := hc
    exact ⟨by omega, h1, h2, h4⟩

#print axioms ferrers_spot
#print axioms profile_counts
#print axioms regular15_exact
#print axioms regular16_exact
#print axioms aligned15_exact
#print axioms aligned16_exact

/-! ## Dense packet cores at fifteen labels

Rank packet in the PR40/42 sense, specialized to `(5,3,6)` and
`(6,3,5)`: rows are antichains of triples `(i,t,z)`, `i < t < z`,
crossing at least one cut; left counts and right counts each total
15; rows are pairwise compatible.  Every accepted combination (four
in each case) contains the stated core. -/

abbrev Triple := Nat × Nat × Nat

/-- Antichain rows for middle rank `t`: `i` increasing, `z` strictly
decreasing, `i < l` or `z ≥ l+m`, ranks below `T`. -/
def genRow (l m T t : Nat) : List Nat → Nat → List (List Triple)
  | [], _ => [[]]
  | i :: L, cap =>
      genRow l m T t L cap ++
        ((List.range cap).filter
          fun z => decide (t < z ∧ z < T ∧ (i < l ∨ l + m ≤ z))).flatMap
          (fun z => (genRow l m T t L z).map (fun P => (i, t, z) :: P))

def leftCount (l : Nat) (A : List Triple) : Nat :=
  (A.filter fun p => decide (p.1 < l)).length

def rightCount (l m : Nat) (A : List Triple) : Nat :=
  (A.filter fun p => decide (l + m ≤ p.2.2)).length

def choices (K l m r t : Nat) : List (List Triple) :=
  (genRow l m (l + m + r) t (List.range t) (l + m + r)).filter fun P =>
    decide (K - (m - 1) * l ≤ leftCount l P ∧ leftCount l P ≤ l ∧
            K - (m - 1) * r ≤ rightCount l m P ∧ rightCount l m P ≤ r)

def compatible (A B : List Triple) : Bool :=
  A.all fun a => B.all fun b => decide (a.1 < b.1 ∨ a.2.2 < b.2.2)

def accepted (K l m : Nat) (A B C : List Triple) : Bool :=
  decide (leftCount l A + leftCount l B + leftCount l C = K ∧
          rightCount l m A + rightCount l m B + rightCount l m C = K)
  && compatible A B && compatible A C && compatible B C

/-- No accepted `(5,3,6)` packet misses the fourteen-label core. -/
def core536 : List Triple := [(0,5,11),(1,6,11),(0,6,12),(1,7,12)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem badSearch536_false :
    ((choices 15 5 3 6 5).any fun A => (choices 15 5 3 6 6).any fun B =>
      if compatible A B then (choices 15 5 3 6 7).any fun C =>
        accepted 15 5 3 A B C &&
        !(core536.all fun p => decide (p ∈ A ++ B ++ C))
      else false) = false := by
  decide +kernel

theorem core536_subset (A B C : List Triple)
    (hA : A ∈ choices 15 5 3 6 5) (hB : B ∈ choices 15 5 3 6 6)
    (hC : C ∈ choices 15 5 3 6 7)
    (h : accepted 15 5 3 A B C = true) :
    ∀ p ∈ core536, p ∈ A ++ B ++ C := by
  intro p hp
  apply Classical.byContradiction
  intro hn
  have hab : compatible A B = true := by
    simp only [accepted, Bool.and_eq_true] at h
    exact h.1.1.2
  have hmiss : (core536.all fun q => decide (q ∈ A ++ B ++ C)) = false := by
    cases he : core536.all (fun q => decide (q ∈ A ++ B ++ C)) with
    | false => rfl
    | true =>
        exact False.elim (hn (of_decide_eq_true (List.all_eq_true.mp he p hp)))
  have hit : ((choices 15 5 3 6 5).any fun A => (choices 15 5 3 6 6).any fun B =>
      if compatible A B then (choices 15 5 3 6 7).any fun C =>
        accepted 15 5 3 A B C &&
        !(core536.all fun p => decide (p ∈ A ++ B ++ C))
      else false) = true := by
    exact List.any_eq_true.mpr ⟨A, hA, List.any_eq_true.mpr ⟨B, hB, by
      simp only [hab, if_true]
      exact List.any_eq_true.mpr ⟨C, hC, by rw [h, hmiss]; decide⟩⟩⟩
  exact Bool.noConfusion (badSearch536_false.symm.trans hit)

/-- The core forces first-cut edges `(0,5)` and `(1,7)` to share a gap. -/
theorem core536_forces_equal_left_gaps (x : Nat → Int) (P : List Triple)
    (hs : ∀ p ∈ core536, p ∈ P)
    (hap : ∀ p ∈ P, x p.1 + x p.2.2 = 2 * x p.2.1) :
    x 5 - x 0 = x 7 - x 1 := by
  have h1 := hap (0,5,11) (hs _ (by decide))
  have h2 := hap (1,6,11) (hs _ (by decide))
  have h3 := hap (0,6,12) (hs _ (by decide))
  have h4 := hap (1,7,12) (hs _ (by decide))
  dsimp at h1 h2 h3 h4
  omega

/-- An accepted `(5,3,6)` packet cannot realize distinct first-cut gaps. -/
theorem packet536_false (x : Nat → Int) (A B C : List Triple)
    (hA : A ∈ choices 15 5 3 6 5) (hB : B ∈ choices 15 5 3 6 6)
    (hC : C ∈ choices 15 5 3 6 7)
    (h : accepted 15 5 3 A B C = true)
    (hap : ∀ p ∈ A ++ B ++ C, x p.1 + x p.2.2 = 2 * x p.2.1)
    (hinj : ∀ p ∈ A ++ B ++ C, ∀ q ∈ A ++ B ++ C, p.1 < 5 → q.1 < 5 →
      x p.2.1 - x p.1 = x q.2.1 - x q.1 → (p.1, p.2.1) = (q.1, q.2.1)) :
    False := by
  have hp := core536_subset A B C hA hB hC h
  have hgap := core536_forces_equal_left_gaps x _ hp hap
  have hh := hinj (0,5,11) (hp _ (by decide)) (1,7,12) (hp _ (by decide))
    (by decide) (by decide) hgap
  exact Nat.noConfusion (congrArg Prod.fst hh)

/-- Mirror core for `(6,3,5)`. -/
def core635 : List Triple := [(1,6,12),(2,7,12),(1,7,13),(2,8,13)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem badSearch635_false :
    ((choices 15 6 3 5 6).any fun A => (choices 15 6 3 5 7).any fun B =>
      if compatible A B then (choices 15 6 3 5 8).any fun C =>
        accepted 15 6 3 A B C &&
        !(core635.all fun p => decide (p ∈ A ++ B ++ C))
      else false) = false := by
  decide +kernel

theorem core635_subset (A B C : List Triple)
    (hA : A ∈ choices 15 6 3 5 6) (hB : B ∈ choices 15 6 3 5 7)
    (hC : C ∈ choices 15 6 3 5 8)
    (h : accepted 15 6 3 A B C = true) :
    ∀ p ∈ core635, p ∈ A ++ B ++ C := by
  intro p hp
  apply Classical.byContradiction
  intro hn
  have hab : compatible A B = true := by
    simp only [accepted, Bool.and_eq_true] at h
    exact h.1.1.2
  have hmiss : (core635.all fun q => decide (q ∈ A ++ B ++ C)) = false := by
    cases he : core635.all (fun q => decide (q ∈ A ++ B ++ C)) with
    | false => rfl
    | true =>
        exact False.elim (hn (of_decide_eq_true (List.all_eq_true.mp he p hp)))
  have hit : ((choices 15 6 3 5 6).any fun A => (choices 15 6 3 5 7).any fun B =>
      if compatible A B then (choices 15 6 3 5 8).any fun C =>
        accepted 15 6 3 A B C &&
        !(core635.all fun p => decide (p ∈ A ++ B ++ C))
      else false) = true := by
    exact List.any_eq_true.mpr ⟨A, hA, List.any_eq_true.mpr ⟨B, hB, by
      simp only [hab, if_true]
      exact List.any_eq_true.mpr ⟨C, hC, by rw [h, hmiss]; decide⟩⟩⟩
  exact Bool.noConfusion (badSearch635_false.symm.trans hit)

/-- The core forces first-cut edges `(1,6)` and `(2,8)` to share a gap. -/
theorem core635_forces_equal_left_gaps (x : Nat → Int) (P : List Triple)
    (hs : ∀ p ∈ core635, p ∈ P)
    (hap : ∀ p ∈ P, x p.1 + x p.2.2 = 2 * x p.2.1) :
    x 6 - x 1 = x 8 - x 2 := by
  have h1 := hap (1,6,12) (hs _ (by decide))
  have h2 := hap (2,7,12) (hs _ (by decide))
  have h3 := hap (1,7,13) (hs _ (by decide))
  have h4 := hap (2,8,13) (hs _ (by decide))
  dsimp at h1 h2 h3 h4
  omega

/-- An accepted `(6,3,5)` packet cannot realize distinct first-cut gaps. -/
theorem packet635_false (x : Nat → Int) (A B C : List Triple)
    (hA : A ∈ choices 15 6 3 5 6) (hB : B ∈ choices 15 6 3 5 7)
    (hC : C ∈ choices 15 6 3 5 8)
    (h : accepted 15 6 3 A B C = true)
    (hap : ∀ p ∈ A ++ B ++ C, x p.1 + x p.2.2 = 2 * x p.2.1)
    (hinj : ∀ p ∈ A ++ B ++ C, ∀ q ∈ A ++ B ++ C, p.1 < 6 → q.1 < 6 →
      x p.2.1 - x p.1 = x q.2.1 - x q.1 → (p.1, p.2.1) = (q.1, q.2.1)) :
    False := by
  have hp := core635_subset A B C hA hB hC h
  have hgap := core635_forces_equal_left_gaps x _ hp hap
  have hh := hinj (1,6,12) (hp _ (by decide)) (2,8,13) (hp _ (by decide))
    (by decide) (by decide) hgap
  have h12 : (1 : Nat) = 2 := congrArg Prod.fst hh
  omega

#print axioms badSearch536_false
#print axioms core536_subset
#print axioms packet536_false
#print axioms badSearch635_false
#print axioms core635_subset
#print axioms packet635_false

end Erdos650Profiles1516

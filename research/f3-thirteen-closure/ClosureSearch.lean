/-! Kernel-certified frontier DP for the unbalanced thirteen-label profiles
of the open-3N Erdős 650 variant. Core Lean only: the finite search below
is checked by ordinary kernel reduction in generated chunks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Erdos650ThirteenClosure

abbrev Triple := Nat × Nat × Nat

def leftCount (lo : Nat) (A : List Triple) : Nat :=
  (A.filter fun p => decide (p.1 < lo)).length

def rightCount (hi : Nat) (A : List Triple) : Nat :=
  (A.filter fun p => decide (hi ≤ p.2.2)).length

/-- Rank rows for a strip profile with left ranks `< lo` and right ranks
`≥ hi`, identical in shape to the packet models. -/
def genRow (lo hi t : Nat) : List Nat → Nat → List (List Triple)
  | [], _ => [[]]
  | i :: L, cap =>
      genRow lo hi t L cap ++
        ((List.range cap).filter fun z => decide (t < z ∧ (i < lo ∨ hi ≤ z))).flatMap
          (fun z => (genRow lo hi t L z).map (fun P => (i, t, z) :: P))

theorem genRow_bounds {lo hi t cap : Nat} {L : List Nat} {Q : List Triple}
    (hQ : Q ∈ genRow lo hi t L cap) :
    ∀ p ∈ Q, p.2.1 = t ∧ p.1 ∈ L ∧ t < p.2.2 ∧ p.2.2 < cap ∧
      (p.1 < lo ∨ hi ≤ p.2.2) := by
  induction L generalizing cap Q with
  | nil =>
    simp only [genRow, List.mem_singleton] at hQ
    subst hQ
    intro p hp
    cases hp
  | cons i L ih =>
    simp only [genRow, List.mem_append, List.mem_flatMap, List.mem_filter,
      List.mem_range, List.mem_map] at hQ
    rcases hQ with hQ | ⟨z, ⟨hzcap, hz⟩, P, hP, rfl⟩
    · intro p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hQ p hp
      exact ⟨h1, List.mem_cons_of_mem i h2, h3, h4, h5⟩
    · obtain ⟨hzt, hzstrip⟩ := of_decide_eq_true hz
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨rfl, List.mem_cons_self, hzt, hzcap, hzstrip⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ih hP p hp
        exact ⟨h1, List.mem_cons_of_mem i h2, h3, by omega, h5⟩

theorem leftCount_genRow_le {lo hi t cap : Nat} {L : List Nat} {Q : List Triple}
    (hQ : Q ∈ genRow lo hi t L cap) :
    leftCount lo Q ≤ (L.filter fun i => decide (i < lo)).length := by
  induction L generalizing cap Q with
  | nil =>
    simp only [genRow, List.mem_singleton] at hQ
    subst hQ
    simp [leftCount]
  | cons i L ih =>
    simp only [genRow, List.mem_append, List.mem_flatMap, List.mem_filter,
      List.mem_range, List.mem_map] at hQ
    have hfilter : (List.filter (fun j => decide (j < lo)) (i :: L)).length =
        (if i < lo then 1 else 0) +
          (L.filter fun j => decide (j < lo)).length := by
      by_cases hi' : i < lo <;> simp [hi', Nat.add_comm]
    rw [hfilter]
    rcases hQ with hQ | ⟨z, ⟨hzcap, hz⟩, P, hP, rfl⟩
    · have := ih hQ
      omega
    · have hP' : (P.filter fun p => decide (p.1 < lo)).length ≤
          (L.filter fun j => decide (j < lo)).length := ih hP
      show ((List.filter (fun p => decide (p.1 < lo)) ((i, t, z) :: P)).length ≤ _)
      by_cases hi' : i < lo <;> simp [hi'] <;> omega

theorem rightCount_genRow_le {lo hi t cap : Nat} {L : List Nat} {Q : List Triple}
    (hQ : Q ∈ genRow lo hi t L cap) :
    rightCount hi Q ≤ cap - hi := by
  induction L generalizing cap Q with
  | nil =>
    simp only [genRow, List.mem_singleton] at hQ
    subst hQ
    simp [rightCount]
  | cons i L ih =>
    simp only [genRow, List.mem_append, List.mem_flatMap, List.mem_filter,
      List.mem_range, List.mem_map] at hQ
    rcases hQ with hQ | ⟨z, ⟨hzcap, hz⟩, P, hP, rfl⟩
    · exact ih hQ
    · have hP' : (P.filter fun p => decide (hi ≤ p.2.2)).length ≤ z - hi := ih hP
      show ((List.filter (fun p => decide (hi ≤ p.2.2)) ((i, t, z) :: P)).length ≤ _)
      by_cases hz' : hi ≤ z <;> simp [hz'] <;> omega

theorem filter_range_lt_length_le (t lo : Nat) :
    ((List.range t).filter fun i => decide (i < lo)).length ≤ lo := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ]
    by_cases ht : t < lo
    · have : ((List.range t ++ [t]).filter fun i => decide (i < lo)).length =
          ((List.range t).filter fun i => decide (i < lo)).length + 1 := by
        simp [List.filter_append, ht]
      have ht2 : ((List.range t).filter fun i => decide (i < lo)).length ≤ t :=
        Nat.le_trans (List.length_filter_le _ _) (by simp)
      rw [this]; omega
    · have : ((List.range t ++ [t]).filter fun i => decide (i < lo)).length =
          ((List.range t).filter fun i => decide (i < lo)).length := by
        simp [List.filter_append, ht]
      rw [this]; exact ih

theorem leftCount_row_le {lo hi t : Nat} {Q : List Triple}
    (hQ : Q ∈ genRow lo hi t (List.range t) 12) : leftCount lo Q ≤ lo :=
  Nat.le_trans (leftCount_genRow_le hQ) (filter_range_lt_length_le t lo)

theorem rightCount_row_le {lo hi t : Nat} {Q : List Triple}
    (hQ : Q ∈ genRow lo hi t (List.range t) 12) : rightCount hi Q ≤ 12 - hi :=
  rightCount_genRow_le hQ

theorem leftCount_append (lo : Nat) (A B : List Triple) :
    leftCount lo (A ++ B) = leftCount lo A + leftCount lo B := by
  simp [leftCount, List.filter_append]

theorem rightCount_append (hi : Nat) (A B : List Triple) :
    rightCount hi (A ++ B) = rightCount hi A + rightCount hi B := by
  simp [rightCount, List.filter_append]

/-! ### Bit masks -/

def idxT (p : Triple) : Nat := (p.1 * 12 + p.2.1) * 12 + p.2.2
def idxL (p : Triple) : Nat := 1728 + (p.1 * 12 + p.2.1)
def idxR (p : Triple) : Nat := 1872 + (p.2.1 * 12 + p.2.2)
def idxC (p : Triple) : Nat := p.1 * 12 + p.2.2

def maskOf (f : Triple → Nat) : List Triple → Nat
  | [] => 0
  | p :: P => (1 <<< f p) ||| maskOf f P

theorem maskOf_append (f : Triple → Nat) (A B : List Triple) :
    maskOf f (A ++ B) = maskOf f A ||| maskOf f B := by
  induction A with
  | nil => simp [maskOf]
  | cons p A ih => simp [maskOf, ih, Nat.or_assoc]

theorem testBit_one_ne {m : Nat} (h : m ≠ 0) : Nat.testBit 1 m = false := by
  cases m with
  | zero => exact absurd rfl h
  | succ m =>
    have h1 : 1 / 2 ^ (m + 1) = 0 := by
      apply Nat.div_eq_of_lt
      rw [Nat.pow_succ]
      have : 0 < 2 ^ m := Nat.pow_pos (by decide)
      omega
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]

theorem testBit_bit (k n : Nat) : (1 <<< n).testBit k = decide (k = n) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k = n
  · subst h; simp
  · rw [decide_eq_false h]
    by_cases hkn : n ≤ k
    · rw [testBit_one_ne (by omega : k - n ≠ 0)]; simp
    · simp [hkn]

theorem testBit_maskOf {f : Triple → Nat} {P : List Triple} {k : Nat} :
    (maskOf f P).testBit k = true ↔ ∃ p ∈ P, f p = k := by
  induction P with
  | nil => simp [maskOf]
  | cons p P ih =>
    simp only [maskOf, Nat.testBit_or, testBit_bit, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨p, Or.inl rfl, h.symm⟩
      · obtain ⟨q, hq, hk⟩ := ih.mp h
        exact ⟨q, Or.inr hq, hk⟩
    · rintro ⟨q, rfl | hq, hk⟩
      · exact Or.inl hk.symm
      · exact Or.inr (ih.mpr ⟨q, hq, hk⟩)

theorem maskOf_lt {f : Triple → Nat} {P : List Triple} {k : Nat}
    (h : ∀ p ∈ P, f p < k) : maskOf f P < 2 ^ k := by
  induction P with
  | nil => simp [maskOf, Nat.pow_pos]
  | cons p P ih =>
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) (h p List.mem_cons_self)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

theorem mask_subset_trans {a b c : Nat} (hab : a &&& b = a) (hbc : b &&& c = b) :
    a &&& c = a := by
  have h1 : a &&& c = (a &&& b) &&& c := by rw [hab]
  rw [h1, Nat.and_assoc, hbc, hab]

theorem and_or_distrib (a b u : Nat) :
    (a &&& u) ||| (b &&& u) = (a ||| b) &&& u := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_and]
  cases a.testBit k <;> cases b.testBit k <;> cases u.testBit k <;> rfl

theorem subset_of_subset_and {req C U : Nat}
    (h : req &&& (C &&& U) = req) : req &&& C = req := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases hr : req.testBit k with
  | false => simp
  | true =>
    have hk : (C &&& U).testBit k = true := by
      have h2 := congrArg (fun n => n.testBit k) h
      rw [Nat.testBit_and, hr] at h2
      cases hb : (C &&& U).testBit k with
      | false => simp [hb] at h2
      | true => rfl
    rw [Nat.testBit_and] at hk
    cases hC : C.testBit k with
    | false => simp [hC] at hk
    | true => rfl

theorem testBit_of_subset {a b k : Nat} (h : a &&& b = a)
    (hk : a.testBit k = true) : b.testBit k = true := by
  have := congrArg (fun n => n.testBit k) h
  rw [Nat.testBit_and, hk] at this
  cases hb : b.testBit k with
  | false => simp [hb] at this
  | true => rfl

/-- Dominated rank pairs of a prefix: bit `i*12+z` is set iff some prefix
triple `(a,t,b)` has `i ≤ a` and `z ≤ b`. A new row is compatible with the
prefix iff none of its `(i,z)` check bits is dominated. -/
def badMaskOf (P : List Triple) : Nat :=
  maskOf (fun q => q.1 * 12 + q.2.1)
    (P.flatMap fun q => (List.range (q.1 + 1)).flatMap fun i =>
      (List.range (q.2.2 + 1)).map fun z => (i, z, 0))

theorem badMaskOf_append (A B : List Triple) :
    badMaskOf (A ++ B) = badMaskOf A ||| badMaskOf B := by
  unfold badMaskOf
  rw [List.flatMap_append, maskOf_append]

theorem testBit_badMaskOf {P : List Triple} {k : Nat} :
    (badMaskOf P).testBit k = true ↔
      ∃ p ∈ P, ∃ i z, i ≤ p.1 ∧ z ≤ p.2.2 ∧ i * 12 + z = k := by
  unfold badMaskOf
  rw [testBit_maskOf]
  constructor
  · rintro ⟨q, hq, hk⟩
    obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨i, hi, hq''⟩ := List.mem_flatMap.mp hq'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq''
    exact ⟨p, hp, i, z, by
      have := List.mem_range.mp hi; omega, by
      have := List.mem_range.mp hz; omega, hk⟩
  · rintro ⟨p, hp, i, z, hi, hz, hk⟩
    refine ⟨(i, z, 0), ?_, hk⟩
    apply List.mem_flatMap.mpr
    refine ⟨p, hp, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩⟩
    exact List.mem_map.mpr ⟨z, List.mem_range.mpr (by omega), rfl⟩

theorem badMaskOf_lt {P : List Triple}
    (h : ∀ p ∈ P, p.1 < 12 ∧ p.2.2 < 12) : badMaskOf P < 2 ^ 144 := by
  unfold badMaskOf
  apply maskOf_lt
  intro q hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, hq''⟩ := List.mem_flatMap.mp hq'
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq''
  have hi' := List.mem_range.mp hi
  have hz' := List.mem_range.mp hz
  have hp' := h p hp
  simp only []
  omega

/-- Combined certificate mask: triple bits, left-edge bits, right-edge bits
in disjoint ranges. -/
def combinedMaskOf (P : List Triple) : Nat :=
  maskOf idxT P ||| maskOf idxL P ||| maskOf idxR P

theorem combinedMaskOf_append (A B : List Triple) :
    combinedMaskOf (A ++ B) = combinedMaskOf A ||| combinedMaskOf B := by
  unfold combinedMaskOf
  rw [maskOf_append, maskOf_append, maskOf_append]
  ac_rfl

theorem combinedMaskOf_lt {P : List Triple}
    (h : ∀ p ∈ P, p.1 < 12 ∧ p.2.1 < 12 ∧ p.2.2 < 12) :
    combinedMaskOf P < 2 ^ 2016 := by
  unfold combinedMaskOf
  apply Nat.or_lt_two_pow
  · apply Nat.or_lt_two_pow
    · apply maskOf_lt
      intro p hp; have := h p hp; unfold idxT; omega
    · apply maskOf_lt
      intro p hp; have := h p hp; unfold idxL; omega
  · apply maskOf_lt
    intro p hp; have := h p hp; unfold idxR; omega

theorem testBit_combinedMaskOf {P : List Triple} {k : Nat} :
    (combinedMaskOf P).testBit k = true ↔
      (∃ p ∈ P, idxT p = k) ∨ (∃ p ∈ P, idxL p = k) ∨ (∃ p ∈ P, idxR p = k) := by
  unfold combinedMaskOf
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_maskOf]
  exact or_assoc

theorem mem_of_combinedMaskOf {P : List Triple} {p : Triple}
    (hP : ∀ q ∈ P, q.1 < 12 ∧ q.2.1 < 12 ∧ q.2.2 < 12)
    (hp : p.1 < 12 ∧ p.2.1 < 12 ∧ p.2.2 < 12)
    (h : (1 <<< idxT p) &&& combinedMaskOf P = 1 <<< idxT p) : p ∈ P := by
  have hk : (combinedMaskOf P).testBit (idxT p) = true :=
    testBit_of_subset h (by rw [testBit_bit]; simp)
  rcases testBit_combinedMaskOf.mp hk with ⟨q, hq, hkq⟩ | ⟨q, hq, hkq⟩ | ⟨q, hq, hkq⟩
  · have hq' := hP q hq
    have hcomp : q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2 := by
      unfold idxT at hkq; omega
    have : q = p := Prod.ext hcomp.1 (Prod.ext hcomp.2.1 hcomp.2.2)
    rwa [this] at hq
  · have hq' := hP q hq
    unfold idxL idxT at hkq
    omega
  · have hq' := hP q hq
    unfold idxR idxT at hkq
    omega

theorem exists_leftEdge_of_combinedMaskOf {P : List Triple} {i j : Nat}
    (hP : ∀ q ∈ P, q.1 < 12 ∧ q.2.1 < 12 ∧ q.2.2 < 12)
    (hi : i < 12) (hj : j < 12)
    (h : (1 <<< (1728 + (i * 12 + j))) &&& combinedMaskOf P =
      1 <<< (1728 + (i * 12 + j))) :
    ∃ q ∈ P, q.1 = i ∧ q.2.1 = j := by
  have hk : (combinedMaskOf P).testBit (1728 + (i * 12 + j)) = true :=
    testBit_of_subset h (by rw [testBit_bit]; simp)
  rcases testBit_combinedMaskOf.mp hk with ⟨q, hq, hkq⟩ | ⟨q, hq, hkq⟩ | ⟨q, hq, hkq⟩
  · have hq' := hP q hq; unfold idxT at hkq; omega
  · have hq' := hP q hq
    unfold idxL at hkq
    exact ⟨q, hq, by omega, by omega⟩
  · have hq' := hP q hq; unfold idxR at hkq; omega

theorem exists_rightEdge_of_combinedMaskOf {P : List Triple} {j z : Nat}
    (hP : ∀ q ∈ P, q.1 < 12 ∧ q.2.1 < 12 ∧ q.2.2 < 12)
    (hj : j < 12) (hz : z < 12)
    (h : (1 <<< (1872 + (j * 12 + z))) &&& combinedMaskOf P =
      1 <<< (1872 + (j * 12 + z))) :
    ∃ q ∈ P, q.2.1 = j ∧ q.2.2 = z := by
  have hk : (combinedMaskOf P).testBit (1872 + (j * 12 + z)) = true :=
    testBit_of_subset h (by rw [testBit_bit]; simp)
  rcases testBit_combinedMaskOf.mp hk with ⟨q, hq, hkq⟩ | ⟨q, hq, hkq⟩ | ⟨q, hq, hkq⟩
  · have hq' := hP q hq; unfold idxT at hkq; omega
  · have hq' := hP q hq; unfold idxL at hkq; omega
  · have hq' := hP q hq
    unfold idxR at hkq
    exact ⟨q, hq, by omega, by omega⟩

/-- Compatibility of a new row with a prefix, as a single mask test. -/
theorem accepts_iff {Ps Q : List Triple}
    (hPs : ∀ p ∈ Ps, p.1 < 12 ∧ p.2.2 < 12)
    (hQ : ∀ q ∈ Q, q.1 < 12 ∧ q.2.2 < 12) :
    (badMaskOf Ps &&& maskOf idxC Q = 0) ↔
      ∀ p ∈ Ps, ∀ q ∈ Q, p.1 < q.1 ∨ p.2.2 < q.2.2 := by
  constructor
  · intro h p hp q hq
    apply Classical.byContradiction
    intro hcon
    simp only [not_or] at hcon
    have hc1 : q.1 ≤ p.1 := by omega
    have hc2 : q.2.2 ≤ p.2.2 := by omega
    have h1 : (badMaskOf Ps).testBit (q.1 * 12 + q.2.2) = true :=
      testBit_badMaskOf.mpr ⟨p, hp, q.1, q.2.2, hc1, hc2, rfl⟩
    have h2 : (maskOf idxC Q).testBit (q.1 * 12 + q.2.2) = true :=
      testBit_maskOf.mpr ⟨q, hq, rfl⟩
    have h3 := congrArg (fun n => n.testBit (q.1 * 12 + q.2.2)) h
    rw [Nat.testBit_and, h1, h2] at h3
    simp at h3
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases hb : (badMaskOf Ps).testBit k with
    | false => simp
    | true =>
      cases hc : (maskOf idxC Q).testBit k with
      | false => simp
      | true =>
        exfalso
        obtain ⟨p, hp, i, z, hi, hz, hk⟩ := testBit_badMaskOf.mp hb
        obtain ⟨q, hq, hkq⟩ := testBit_maskOf.mp hc
        have hp' := hPs p hp
        have hq' := hQ q hq
        unfold idxC at hkq
        have hiz : i = q.1 ∧ z = q.2.2 := by omega
        obtain ⟨rfl, rfl⟩ := hiz
        rcases h p hp q hq with hlt | hlt <;> omega

/-! ### Realization -/

def Realizes (lo hi : Nat) (x : Nat → Int) (P : List Triple) : Prop :=
  (∀ p ∈ P, x p.1 + x p.2.2 = 2 * x p.2.1) ∧
  (∀ p ∈ P, ∀ q ∈ P, p.1 < lo → q.1 < lo →
    x p.2.1 - x p.1 = x q.2.1 - x q.1 → (p.1, p.2.1) = (q.1, q.2.1)) ∧
  (∀ p ∈ P, ∀ q ∈ P, hi ≤ p.2.2 → hi ≤ q.2.2 →
    x p.2.2 - x p.2.1 = x q.2.2 - x q.2.1 → (p.2.1, p.2.2) = (q.2.1, q.2.2))

theorem realizes_subset {lo hi : Nat} {x : Nat → Int} {P Q : List Triple}
    (h : Realizes lo hi x P) (hs : ∀ a ∈ Q, a ∈ P) : Realizes lo hi x Q :=
  ⟨fun a ha => h.1 a (hs a ha),
    fun a ha b hb => h.2.1 a (hs a ha) b (hs b hb),
    fun a ha b hb => h.2.2 a (hs a ha) b (hs b hb)⟩

/-! ### DP search -/

/-! ### Dominated-frontier covering search

A covering state has exact edge counts, a frontier coordinatewise below
the actual prefix frontier, and a compressed certificate mask contained in
the actual prefix mask.  Finitely many covering states per layer are
checked against every rank row by kernel reduction; completeness is the
`advance_soundD` / `false_of_checkSteps` pair below. -/

structure Cfg where
  lo : Nat
  hi : Nat
  certs : List Nat
  bits : List Nat

def certHit (certs : List Nat) (M : Nat) : Bool :=
  certs.any fun req => decide ((req &&& M) = req)

theorem certHit_mono {certs : List Nat} {M N : Nat}
    (h : certHit certs M = true) (hsub : M &&& N = M) :
    certHit certs N = true := by
  unfold certHit at h ⊢
  obtain ⟨req, hreq, hhit⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  exact ⟨req, hreq, by
    rw [decide_eq_true_eq] at hhit ⊢
    exact mask_subset_trans hhit hsub⟩

theorem subset_or {a b c : Nat} (ha : a &&& c = a) (hb : b &&& c = b) :
    (a ||| b) &&& c = a ||| b := by
  rw [← and_or_distrib, ha, hb]

/-- Compress a mask to the listed bit positions, in order. -/
def compressMask : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, M => (if M.testBit b then 1 else 0) ||| (compressMask bs M <<< 1)

theorem testBit_compressMask {bits : List Nat} {M n : Nat} :
    (compressMask bits M).testBit n = true ↔
      ∃ b, bits[n]? = some b ∧ M.testBit b = true := by
  induction bits generalizing n with
  | nil => simp [compressMask]
  | cons b bs ih =>
    cases n with
    | zero =>
      have hshift : (compressMask bs M <<< 1).testBit 0 = false := by
        rw [Nat.testBit_shiftLeft]; simp
      cases hb : M.testBit b <;> simp [compressMask, hb, hshift]
    | succ n =>
      have hfirst : (if M.testBit b then 1 else 0 : Nat).testBit (n + 1) =
          false := by
        cases hb : M.testBit b with
        | false => simp
        | true => simp [testBit_one_ne (by omega : n + 1 ≠ 0)]
      have hshift : (compressMask bs M <<< 1).testBit (n + 1) =
          (compressMask bs M).testBit n := by
        rw [Nat.testBit_shiftLeft]; simp
      simp [compressMask, hfirst, hshift, ih]

theorem compressMask_or (bits : List Nat) (A B : Nat) :
    compressMask bits (A ||| B) =
      compressMask bits A ||| compressMask bits B := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases h : (compressMask bits (A ||| B)).testBit n = true
  · obtain ⟨b, hb, hbit⟩ := testBit_compressMask.mp h
    rw [Nat.testBit_or] at hbit
    rw [h, Nat.testBit_or]
    rcases Bool.or_eq_true_iff.mp hbit with hA | hB
    · have hA' := testBit_compressMask.mpr ⟨b, hb, hA⟩
      rw [hA']; rfl
    · have hB' := testBit_compressMask.mpr ⟨b, hb, hB⟩
      rw [hB']; simp
  · have h' : (compressMask bits (A ||| B)).testBit n = false := by
      cases hb : (compressMask bits (A ||| B)).testBit n with
      | false => rfl
      | true => exact absurd hb h
    rw [h', Nat.testBit_or]
    cases hA : (compressMask bits A).testBit n with
    | false =>
      cases hB : (compressMask bits B).testBit n with
      | false => rfl
      | true =>
        obtain ⟨b, hb, hbB⟩ := testBit_compressMask.mp hB
        have : (compressMask bits (A ||| B)).testBit n = true :=
          testBit_compressMask.mpr ⟨b, hb, by
            rw [Nat.testBit_or, hbB, Bool.or_true]⟩
        rw [h'] at this; cases this
    | true =>
      obtain ⟨b, hb, hbA⟩ := testBit_compressMask.mp hA
      have : (compressMask bits (A ||| B)).testBit n = true :=
        testBit_compressMask.mpr ⟨b, hb, by
          rw [Nat.testBit_or, hbA, Bool.true_or]⟩
      rw [h'] at this; cases this

theorem combined_testBit_of_compressHit {bits : List Nat} {reqC M : Nat}
    {n k : Nat} (hsub : reqC &&& compressMask bits M = reqC)
    (hn : bits.getD n 0 = k) (_hnlen : n < bits.length)
    (hbit : reqC.testBit n = true) : M.testBit k = true := by
  have hcomp : (compressMask bits M).testBit n = true :=
    testBit_of_subset hsub hbit
  obtain ⟨b, hb, hbM⟩ := testBit_compressMask.mp hcomp
  have hget : bits.getD n 0 = b := by
    rw [List.getD_eq_getElem?_getD, hb]; rfl
  rw [hn] at hget
  rwa [← hget] at hbM

theorem singleton_subset_of_testBit {M k : Nat} (h : M.testBit k = true) :
    (1 <<< k) &&& M = 1 <<< k := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and, testBit_bit]
  by_cases hm : m = k
  · subst hm
    show (decide (m = m) && M.testBit m) = decide (m = m)
    rw [h]; simp
  · simp [hm]

theorem mem_of_compressHit {bits : List Nat} {reqC : Nat} {P : List Triple}
    {p : Triple} (n : Nat)
    (hP : ∀ q ∈ P, q.1 < 12 ∧ q.2.1 < 12 ∧ q.2.2 < 12)
    (hp : p.1 < 12 ∧ p.2.1 < 12 ∧ p.2.2 < 12)
    (hsub : reqC &&& compressMask bits (combinedMaskOf P) = reqC)
    (hn : bits.getD n 0 = idxT p) (hnlen : n < bits.length)
    (hbit : reqC.testBit n = true) : p ∈ P :=
  mem_of_combinedMaskOf hP hp
    (singleton_subset_of_testBit
      (combined_testBit_of_compressHit hsub hn hnlen hbit))

theorem exists_leftEdge_of_compressHit {bits : List Nat} {reqC : Nat}
    {P : List Triple} {i j : Nat} (n : Nat)
    (hP : ∀ q ∈ P, q.1 < 12 ∧ q.2.1 < 12 ∧ q.2.2 < 12)
    (hi : i < 12) (hj : j < 12)
    (hsub : reqC &&& compressMask bits (combinedMaskOf P) = reqC)
    (hn : bits.getD n 0 = 1728 + (i * 12 + j)) (hnlen : n < bits.length)
    (hbit : reqC.testBit n = true) :
    ∃ q ∈ P, q.1 = i ∧ q.2.1 = j :=
  exists_leftEdge_of_combinedMaskOf hP hi hj
    (singleton_subset_of_testBit
      (combined_testBit_of_compressHit hsub hn hnlen hbit))

theorem exists_rightEdge_of_compressHit {bits : List Nat} {reqC : Nat}
    {P : List Triple} {j z : Nat} (n : Nat)
    (hP : ∀ q ∈ P, q.1 < 12 ∧ q.2.1 < 12 ∧ q.2.2 < 12)
    (hj : j < 12) (hz : z < 12)
    (hsub : reqC &&& compressMask bits (combinedMaskOf P) = reqC)
    (hn : bits.getD n 0 = 1872 + (j * 12 + z)) (hnlen : n < bits.length)
    (hbit : reqC.testBit n = true) :
    ∃ q ∈ P, q.2.1 = j ∧ q.2.2 = z :=
  exists_rightEdge_of_combinedMaskOf hP hj hz
    (singleton_subset_of_testBit
      (combined_testBit_of_compressHit hsub hn hnlen hbit))

theorem compress_subset_or (bits : List Nat) (A B : Nat) :
    compressMask bits A &&& compressMask bits (A ||| B) =
      compressMask bits A := by
  rw [compressMask_or]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_or]
  cases h : (compressMask bits A).testBit k <;>
    cases h' : (compressMask bits B).testBit k <;> rfl

/-- Frontier of a prefix at left rank `i`. -/
def frontOf (P : List Triple) (i : Nat) : Nat :=
  P.foldr (fun p z => max (if i ≤ p.1 then p.2.2 else 0) z) 0

theorem frontOf_append (A B : List Triple) (i : Nat) :
    frontOf (A ++ B) i = max (frontOf A i) (frontOf B i) := by
  induction A with
  | nil => simp [frontOf]
  | cons p A ih =>
    simp only [List.cons_append, frontOf, List.foldr_cons] at ih ⊢
    rw [ih]
    omega

theorem frontOf_lt {P : List Triple} {i z : Nat} (hz : 0 < z) :
    frontOf P i < z ↔ ∀ p ∈ P, p.1 < i ∨ p.2.2 < z := by
  induction P with
  | nil => simp [frontOf, hz]
  | cons p P ih =>
    show max (if i ≤ p.1 then p.2.2 else 0) (frontOf P i) < z ↔
      ∀ a ∈ p :: P, a.1 < i ∨ a.2.2 < z
    simp only [List.mem_cons, forall_eq_or_imp]
    have hmax : max (if i ≤ p.1 then p.2.2 else 0) (frontOf P i) < z ↔
        (if i ≤ p.1 then p.2.2 else 0) < z ∧ frontOf P i < z := by omega
    rw [hmax]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ih.mp h2⟩
      by_cases hi : i ≤ p.1
      · simp [hi] at h1; exact Or.inr h1
      · exact Or.inl (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ih.mpr h2⟩
      rcases h1 with h1 | h1
      · simp [show ¬ i ≤ p.1 by omega, hz]
      · by_cases hi : i ≤ p.1 <;> simp [hi, h1, hz]

abbrev DState := Nat × Nat × List Nat × Nat × Nat
abbrev RowD := List Triple × Nat × Nat × Nat × List Nat × Nat × Nat

/-- Dominated-pair mask of a frontier list: bit `i*12+z` iff `z` is at most
the frontier value at `i`.  One mask test replaces twelve comparisons. -/
def badOfFront (front : List Nat) : Nat :=
  maskOf (fun q => q.1 * 12 + q.2.1)
    ((List.range 12).flatMap fun i =>
      (List.range (min (front.getD i 0) 11 + 1)).map fun z => (i, z, 0))

theorem testBit_badOfFront {front : List Nat} {k : Nat} :
    (badOfFront front).testBit k = true ↔
      ∃ i z, i < 12 ∧ z ≤ min (front.getD i 0) 11 ∧ i * 12 + z = k := by
  unfold badOfFront
  rw [testBit_maskOf]
  constructor
  · rintro ⟨q, hq, hk⟩
    obtain ⟨i, hi, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq'
    exact ⟨i, z, List.mem_range.mp hi,
      by have := List.mem_range.mp hz; omega, hk⟩
  · rintro ⟨i, z, hi, hz, hk⟩
    refine ⟨(i, z, 0), ?_, hk⟩
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨z, List.mem_range.mpr (by omega), rfl⟩⟩

theorem le_frontOf_of_mem {Q : List Triple} {p : Triple} {i : Nat}
    (hp : p ∈ Q) (hi : i ≤ p.1) : p.2.2 ≤ frontOf Q i := by
  induction Q with
  | nil => cases hp
  | cons q Q ih =>
    show p.2.2 ≤ max (if i ≤ q.1 then q.2.2 else 0) (frontOf Q i)
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [hi, if_true]
      omega
    · exact Nat.le_trans (ih hp) (by omega)

def rowDOf (cfg : Cfg) (Q : List Triple) : RowD :=
  (Q, leftCount cfg.lo Q, rightCount cfg.hi Q,
    compressMask cfg.bits (combinedMaskOf Q),
    cfg.certs.filter fun req =>
      decide ((req &&& compressMask cfg.bits (combinedMaskOf Q)) ≠ 0),
    maskOf idxC Q, badMaskOf Q)

def Covers (cfg : Cfg) (s : DState) (P : List Triple) : Prop :=
  s.1 = leftCount cfg.lo P ∧ s.2.1 = rightCount cfg.hi P ∧
    (∀ i < 12, s.2.2.1.getD i 0 ≤ frontOf P i) ∧
    s.2.2.2.1 &&& compressMask cfg.bits (combinedMaskOf P) = s.2.2.2.1 ∧
    s.2.2.2.2 = badOfFront s.2.2.1

def advanceD (s : DState) (row : RowD) : DState :=
  (s.1 + row.2.1, s.2.1 + row.2.2.1,
    (List.range 12).map fun i => max (s.2.2.1.getD i 0) (frontOf row.1 i),
    s.2.2.2.1 ||| row.2.2.2.1, s.2.2.2.2 ||| row.2.2.2.2.2.2)

def dominates (u s : DState) : Bool :=
  decide (u.1 = s.1 ∧ u.2.1 = s.2.1) &&
    decide (u.2.2.2.2 &&& s.2.2.2.2 = u.2.2.2.2) &&
    decide (u.2.2.2.1 &&& s.2.2.2.1 = u.2.2.2.1)

def eligibleD (cfg : Cfg) (rem : Nat) (s : DState) (row : RowD) : Bool :=
  decide (s.1 + row.2.1 ≤ 13 ∧ 13 ≤ s.1 + row.2.1 + cfg.lo * rem ∧
      s.2.1 + row.2.2.1 ≤ 13 ∧
      13 ≤ s.2.1 + row.2.2.1 + (12 - cfg.hi) * rem) &&
    decide (s.2.2.2.2 &&& row.2.2.2.2.2.1 = 0) &&
    !certHit row.2.2.2.2.1 (s.2.2.2.1 ||| row.2.2.2.1)

/-- Covering states grouped by exact counts, for kernel lookup. -/
def lookupB : List (Nat × Nat × List DState) → Nat → Nat → List DState
  | [], _, _ => []
  | (l, r, states) :: gs, a, b =>
      if l = a ∧ r = b then states else lookupB gs a b

theorem mem_lookupB {groups : List (Nat × Nat × List DState)}
    {l r : Nat} {u : DState} (h : u ∈ lookupB groups l r) :
    ∃ g ∈ groups, u ∈ g.2.2 := by
  induction groups with
  | nil => cases h
  | cons g gs ih =>
    obtain ⟨gl, gr, states⟩ := g
    simp only [lookupB] at h
    by_cases hcond : gl = l ∧ gr = r
    · rw [if_pos hcond] at h
      exact ⟨(gl, gr, states), List.mem_cons_self, h⟩
    · rw [if_neg hcond] at h
      obtain ⟨g', hg', hu'⟩ := ih h
      exact ⟨g', List.mem_cons_of_mem _ hg', hu'⟩

def checkLayerD (cfg : Cfg) (rem : Nat) (rows : List RowD)
    (A : List DState) (groups : List (Nat × Nat × List DState)) : Bool :=
  A.all fun s => rows.all fun row =>
    if eligibleD cfg rem s row then
      (lookupB groups (s.1 + row.2.1) (s.2.1 + row.2.2.1)).any
        (fun u => dominates u (advanceD s row))
    else true

theorem checkLayerD_append (cfg : Cfg) (rem : Nat) (rows : List RowD)
    (A B : List DState) (groups : List (Nat × Nat × List DState)) :
    checkLayerD cfg rem rows (A ++ B) groups =
      (checkLayerD cfg rem rows A groups &&
        checkLayerD cfg rem rows B groups) := by
  simp [checkLayerD, List.all_append]

theorem getD_map_range (f : Nat → Nat) {i : Nat} (hi : i < 12) :
    ((List.range 12).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi]
  rfl

theorem advance_soundD {cfg : Cfg} {rem : Nat} {rows : List RowD}
    {A B : List DState} {groups : List (Nat × Nat × List DState)}
    {s : DState} {Ps Q : List Triple}
    (hcheck : checkLayerD cfg rem rows A groups = true) (hs : s ∈ A)
    (hgroups : ∀ g ∈ groups, ∀ u ∈ g.2.2, u ∈ B)
    (hBbad : ∀ u ∈ B, u.2.2.2.2 = badOfFront u.2.2.1 ∧
      ∀ i < 12, u.2.2.1.getD i 0 ≤ 11)
    (hrow : rowDOf cfg Q ∈ rows)
    (hcovers : Covers cfg s Ps)
    (hPs : ∀ p ∈ Ps, p.2.2 < 12)
    (hQ : ∀ q ∈ Q, q.1 < 12 ∧ 0 < q.2.2 ∧ q.2.2 < 12)
    (hfit : leftCount cfg.lo (Ps ++ Q) ≤ 13 ∧
      13 ≤ leftCount cfg.lo (Ps ++ Q) + cfg.lo * rem ∧
      rightCount cfg.hi (Ps ++ Q) ≤ 13 ∧
      13 ≤ rightCount cfg.hi (Ps ++ Q) + (12 - cfg.hi) * rem)
    (hcompat : ∀ p ∈ Ps, ∀ q ∈ Q, p.1 < q.1 ∨ p.2.2 < q.2.2)
    (hcert : certHit cfg.certs
      (compressMask cfg.bits (combinedMaskOf (Ps ++ Q))) = false) :
    ∃ u ∈ B, Covers cfg u (Ps ++ Q) := by
  obtain ⟨hs1, hs2, hsfront, hsmask, hsBad⟩ := hcovers
  have hmask_sub : (s.2.2.2.1 ||| (rowDOf cfg Q).2.2.2.1) &&&
      compressMask cfg.bits (combinedMaskOf (Ps ++ Q)) =
      s.2.2.2.1 ||| (rowDOf cfg Q).2.2.2.1 := by
    apply subset_or
    · apply mask_subset_trans hsmask
      rw [combinedMaskOf_append]
      exact compress_subset_or cfg.bits _ _
    · show compressMask cfg.bits (combinedMaskOf Q) &&&
          compressMask cfg.bits (combinedMaskOf (Ps ++ Q)) =
        compressMask cfg.bits (combinedMaskOf Q)
      rw [combinedMaskOf_append, Nat.or_comm (combinedMaskOf Ps)]
      exact compress_subset_or cfg.bits _ _
  have helig : eligibleD cfg rem s (rowDOf cfg Q) = true := by
    unfold eligibleD
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [decide_eq_true_eq]
      show s.1 + leftCount cfg.lo Q ≤ 13 ∧
        13 ≤ s.1 + leftCount cfg.lo Q + cfg.lo * rem ∧
        s.2.1 + rightCount cfg.hi Q ≤ 13 ∧
        13 ≤ s.2.1 + rightCount cfg.hi Q + (12 - cfg.hi) * rem
      rw [hs1, hs2, ← leftCount_append, ← rightCount_append]
      exact hfit
    · rw [decide_eq_true_eq]
      show s.2.2.2.2 &&& maskOf idxC Q = 0
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      cases hb : s.2.2.2.2.testBit k with
      | false => simp
      | true =>
        cases hc : (maskOf idxC Q).testBit k with
        | false => simp
        | true =>
          exfalso
          obtain ⟨q, hq, hkq⟩ := testBit_maskOf.mp hc
          have hq' := hQ q hq
          rw [hsBad] at hb
          obtain ⟨i, z, hi, hz, hik⟩ := testBit_badOfFront.mp hb
          unfold idxC at hkq
          have hiz : i = q.1 ∧ z = q.2.2 := by omega
          obtain ⟨rfl, rfl⟩ := hiz
          have hfront : frontOf Ps q.1 < q.2.2 :=
            (frontOf_lt hq'.2.1).mpr (fun p hp => hcompat p hp q hq)
          have hle := hsfront q.1 hq'.1
          omega
    · cases hhit : certHit (rowDOf cfg Q).2.2.2.2.1
          (s.2.2.2.1 ||| (rowDOf cfg Q).2.2.2.1) with
      | false => rfl
      | true =>
        obtain ⟨req, hreq, hreqhit⟩ := List.any_eq_true.mp hhit
        have hreqcfg : req ∈ cfg.certs := by
          have hreq' : req ∈ cfg.certs.filter (fun req =>
              decide ((req &&&
                compressMask cfg.bits (combinedMaskOf Q)) ≠ 0)) := hreq
          exact (List.mem_filter.mp hreq').1
        have hfull : certHit cfg.certs
            (s.2.2.2.1 ||| (rowDOf cfg Q).2.2.2.1) = true :=
          List.any_eq_true.mpr ⟨req, hreqcfg, hreqhit⟩
        have := certHit_mono hfull hmask_sub
        rw [hcert] at this
        cases this
  unfold checkLayerD at hcheck
  rw [List.all_eq_true] at hcheck
  have hstep := hcheck s hs
  rw [List.all_eq_true] at hstep
  have hstep := hstep (rowDOf cfg Q) hrow
  rw [helig] at hstep
  simp only [if_true] at hstep
  obtain ⟨u, huB', hdom⟩ := List.any_eq_true.mp hstep
  obtain ⟨g, hg, hug⟩ := mem_lookupB huB'
  have huB : u ∈ B := hgroups g hg u hug
  unfold dominates at hdom
  rw [Bool.and_eq_true, Bool.and_eq_true] at hdom
  obtain ⟨⟨hcounts, hbadu⟩, hmasku⟩ := hdom
  rw [decide_eq_true_eq] at hcounts
  rw [decide_eq_true_eq] at hbadu
  rw [decide_eq_true_eq] at hmasku
  refine ⟨u, huB, ?_, ?_, ?_, ?_, (hBbad u huB).1⟩
  · rw [hcounts.1]
    show s.1 + leftCount cfg.lo Q = leftCount cfg.lo (Ps ++ Q)
    rw [hs1, leftCount_append]
  · rw [hcounts.2]
    show s.2.1 + rightCount cfg.hi Q = rightCount cfg.hi (Ps ++ Q)
    rw [hs2, rightCount_append]
  · intro i hi
    apply Classical.byContradiction
    intro hgt
    have hgt : frontOf (Ps ++ Q) i < u.2.2.1.getD i 0 :=
      Nat.lt_of_not_le hgt
    have hfront11 : frontOf (Ps ++ Q) i ≤ 11 := by
      have hlt : frontOf (Ps ++ Q) i < 12 := by
        apply (frontOf_lt (show 0 < 12 by decide)).mpr
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact Or.inr (hPs p hp)
        · exact Or.inr (hQ p hp).2.2
      omega
    have hbit_u : u.2.2.2.2.testBit (i * 12 + (frontOf (Ps ++ Q) i + 1)) =
        true := by
      rw [(hBbad u huB).1]
      apply testBit_badOfFront.mpr
      exact ⟨i, frontOf (Ps ++ Q) i + 1, hi, by
        have := (hBbad u huB).2 i hi
        omega, rfl⟩
    have hbit_adv : (advanceD s (rowDOf cfg Q)).2.2.2.2.testBit
        (i * 12 + (frontOf (Ps ++ Q) i + 1)) = true :=
      testBit_of_subset hbadu hbit_u
    have hbit_adv : (s.2.2.2.2 ||| badMaskOf Q).testBit
        (i * 12 + (frontOf (Ps ++ Q) i + 1)) = true := hbit_adv
    rw [Nat.testBit_or, frontOf_append] at hbit_adv
    rw [frontOf_append] at hgt
    have hmax10 : max (frontOf Ps i) (frontOf Q i) ≤ 10 := by
      have := (hBbad u huB).2 i hi
      omega
    rcases Bool.or_eq_true_iff.mp hbit_adv with hb | hb
    · rw [hsBad] at hb
      obtain ⟨i', z, hi', hz, hik⟩ := testBit_badOfFront.mp hb
      have hiz : i' = i ∧ z = max (frontOf Ps i) (frontOf Q i) + 1 := by
        omega
      have hz1 : z ≤ s.2.2.1.getD i' 0 :=
        Nat.le_trans hz (Nat.min_le_left _ _)
      have hle := hsfront i' hi'
      rw [hiz.1] at hle hz1
      omega
    · obtain ⟨p, hp, a, b, ha, hb2, hik⟩ := testBit_badMaskOf.mp hb
      have hab : a = i ∧ b = max (frontOf Ps i) (frontOf Q i) + 1 := by
        have hb11 : b ≤ 11 := by
          have := (hQ p hp).2.2
          omega
        omega
      have hle := le_frontOf_of_mem hp ha
      rw [hab.1] at hle
      omega
  · exact mask_subset_trans hmasku hmask_sub

def checkSteps (cfg : Cfg) :
    List (Nat × List RowD × List DState ×
      List (Nat × Nat × List DState)) → List DState → Bool
  | [], A => A.isEmpty
  | (rem, rows, B, groups) :: ts, A =>
      checkLayerD cfg rem rows A groups && checkSteps cfg ts B

def StepsFor (cfg : Cfg) :
    List Nat → List (Nat × List RowD × List DState ×
      List (Nat × Nat × List DState)) → Prop
  | [], [] => True
  | t :: ts, (rem, rows, B, groups) :: steps =>
      rem = ts.length ∧
      (∀ Q ∈ genRow cfg.lo cfg.hi t (List.range t) 12, rowDOf cfg Q ∈ rows) ∧
      (∀ g ∈ groups, ∀ u ∈ g.2.2, u ∈ B) ∧
      (∀ u ∈ B, u.2.2.2.2 = badOfFront u.2.2.1 ∧
        ∀ i < 12, u.2.2.1.getD i 0 ≤ 11) ∧
      StepsFor cfg ts steps
  | _, _ => False

theorem leftCount_flatMap_le (cfg : Cfg) (rows : Nat → List Triple) :
    ∀ centers : List Nat,
      (∀ t ∈ centers, rows t ∈ genRow cfg.lo cfg.hi t (List.range t) 12) →
      leftCount cfg.lo (centers.flatMap rows) ≤ cfg.lo * centers.length := by
  intro centers
  induction centers with
  | nil => intro _; simp [leftCount]
  | cons t ts ih =>
    intro hgen
    simp only [List.flatMap_cons, List.length_cons]
    rw [leftCount_append]
    have h1 := leftCount_row_le (hgen t List.mem_cons_self)
    have h2 := ih (fun u hu => hgen u (List.mem_cons_of_mem t hu))
    calc leftCount cfg.lo (rows t) + leftCount cfg.lo (ts.flatMap rows)
        ≤ cfg.lo + cfg.lo * ts.length := Nat.add_le_add h1 h2
      _ = cfg.lo * (ts.length + 1) := by rw [Nat.mul_succ]; omega

theorem rightCount_flatMap_le (cfg : Cfg) (rows : Nat → List Triple) :
    ∀ centers : List Nat,
      (∀ t ∈ centers, rows t ∈ genRow cfg.lo cfg.hi t (List.range t) 12) →
      rightCount cfg.hi (centers.flatMap rows) ≤
        (12 - cfg.hi) * centers.length := by
  intro centers
  induction centers with
  | nil => intro _; simp [rightCount]
  | cons t ts ih =>
    intro hgen
    simp only [List.flatMap_cons, List.length_cons]
    rw [rightCount_append]
    have h1 := rightCount_row_le (hgen t List.mem_cons_self)
    have h2 := ih (fun u hu => hgen u (List.mem_cons_of_mem t hu))
    calc rightCount cfg.hi (rows t) + rightCount cfg.hi (ts.flatMap rows)
        ≤ (12 - cfg.hi) + (12 - cfg.hi) * ts.length := Nat.add_le_add h1 h2
      _ = (12 - cfg.hi) * (ts.length + 1) := by rw [Nat.mul_succ]; omega

theorem false_of_checkSteps (cfg : Cfg) (rows : Nat → List Triple) :
    ∀ (centers : List Nat)
      (steps : List (Nat × List RowD × List DState ×
        List (Nat × Nat × List DState)))
      (A : List DState) (Ps : List Triple),
      checkSteps cfg steps A = true →
      (∃ s ∈ A, Covers cfg s Ps) →
      centers.Pairwise (· < ·) →
      (∀ p ∈ Ps, ∀ t ∈ centers, p.2.1 < t) →
      (∀ t ∈ centers, t < 12) →
      StepsFor cfg centers steps →
      (∀ t ∈ centers, rows t ∈ genRow cfg.lo cfg.hi t (List.range t) 12) →
      (∀ t ∈ centers, ∀ p ∈ rows t, p.2.1 = t) →
      (∀ p ∈ Ps ++ centers.flatMap rows, p.2.2 < 12) →
      leftCount cfg.lo Ps + leftCount cfg.lo (centers.flatMap rows) = 13 →
      rightCount cfg.hi Ps + rightCount cfg.hi (centers.flatMap rows) = 13 →
      (∀ p ∈ Ps ++ centers.flatMap rows, ∀ q ∈ Ps ++ centers.flatMap rows,
        p.2.1 < q.2.1 → p.1 < q.1 ∨ p.2.2 < q.2.2) →
      (∀ P : List Triple, (∀ a ∈ P, a ∈ Ps ++ centers.flatMap rows) →
        certHit cfg.certs (compressMask cfg.bits (combinedMaskOf P)) =
          false) →
      False := by
  intro centers
  induction centers with
  | nil =>
    intro steps A Ps hcheck ⟨s, hsA, _⟩ _ _ _ hsteps _ _ _ _ _ _ _
    cases steps with
    | nil =>
      simp only [checkSteps, List.isEmpty_iff] at hcheck
      rw [hcheck] at hsA
      cases hsA
    | cons step steps => cases hsteps
  | cons t ts ih =>
    intro steps A Ps hcheck hcover hpair hearly hbdd hsteps hgen hcenter
      hbounds hleft hright hcompat hcert
    cases steps with
    | nil => cases hsteps
    | cons step steps =>
      obtain ⟨rem, rowData, B, groups⟩ := step
      obtain ⟨hrem, hrows, hgroups, hBbad, hsteps'⟩ := hsteps
      simp only [checkSteps, Bool.and_eq_true] at hcheck
      obtain ⟨s, hsA, hscov⟩ := hcover
      have ht12 : t < 12 := hbdd t List.mem_cons_self
      have hgen_t := hgen t List.mem_cons_self
      have hQbounds : ∀ q ∈ rows t, q.1 < 12 ∧ 0 < q.2.2 ∧ q.2.2 < 12 := by
        intro q hq
        obtain ⟨h1, h2, h3, h4, h5⟩ := genRow_bounds hgen_t q hq
        exact ⟨by
          have := List.mem_range.mp h2; omega, by omega, h4⟩
      have hleft' : leftCount cfg.lo (Ps ++ rows t) +
          leftCount cfg.lo (ts.flatMap rows) = 13 := by
        rw [leftCount_append]
        simp only [List.flatMap_cons] at hleft
        rw [leftCount_append] at hleft
        omega
      have hright' : rightCount cfg.hi (Ps ++ rows t) +
          rightCount cfg.hi (ts.flatMap rows) = 13 := by
        rw [rightCount_append]
        simp only [List.flatMap_cons] at hright
        rw [rightCount_append] at hright
        omega
      have hfit : leftCount cfg.lo (Ps ++ rows t) ≤ 13 ∧
          13 ≤ leftCount cfg.lo (Ps ++ rows t) + cfg.lo * rem ∧
          rightCount cfg.hi (Ps ++ rows t) ≤ 13 ∧
          13 ≤ rightCount cfg.hi (Ps ++ rows t) + (12 - cfg.hi) * rem := by
        have hl := leftCount_flatMap_le cfg rows ts
          (fun u hu => hgen u (List.mem_cons_of_mem t hu))
        have hr := rightCount_flatMap_le cfg rows ts
          (fun u hu => hgen u (List.mem_cons_of_mem t hu))
        rw [hrem]
        omega
      have hcompat' : ∀ p ∈ Ps, ∀ q ∈ rows t,
          p.1 < q.1 ∨ p.2.2 < q.2.2 := by
        intro p hp q hq
        apply hcompat p (List.mem_append_left _ hp)
          q (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨t, List.mem_cons_self, hq⟩))
        rw [hcenter t List.mem_cons_self q hq]
        exact hearly p hp t List.mem_cons_self
      have hcert' : certHit cfg.certs
          (compressMask cfg.bits (combinedMaskOf (Ps ++ rows t))) =
          false := by
        apply hcert
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact List.mem_append_left _ ha
        · exact List.mem_append_right _
            (List.mem_flatMap.mpr ⟨t, List.mem_cons_self, ha⟩)
      obtain ⟨u, huB, hucov⟩ := advance_soundD hcheck.1 hsA hgroups hBbad
        (hrows (rows t) hgen_t) hscov
        (fun p hp => hbounds p (List.mem_append_left _ hp))
        hQbounds hfit hcompat' hcert'
      apply ih steps B (Ps ++ rows t) hcheck.2 ⟨u, huB, hucov⟩
      · exact (List.pairwise_cons.mp hpair).2
      · intro p hp u hu
        rcases List.mem_append.mp hp with hp | hp
        · exact hearly p hp u (List.mem_cons_of_mem t hu)
        · rw [hcenter t List.mem_cons_self p hp]
          exact (List.pairwise_cons.mp hpair).1 u hu
      · intro u hu; exact hbdd u (List.mem_cons_of_mem t hu)
      · exact hsteps'
      · intro u hu; exact hgen u (List.mem_cons_of_mem t hu)
      · intro u hu; exact hcenter u (List.mem_cons_of_mem t hu)
      · intro p hp
        apply hbounds
        rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_append.mp hp with hp | hp
          · exact List.mem_append_left _ hp
          · exact List.mem_append_right _
              (List.mem_flatMap.mpr ⟨t, List.mem_cons_self, hp⟩)
        · exact List.mem_append_right _ (List.mem_flatMap.mpr
            (by
              obtain ⟨u, hu, hpu⟩ := List.mem_flatMap.mp hp
              exact ⟨u, List.mem_cons_of_mem t hu, hpu⟩))
      · exact hleft'
      · exact hright'
      · intro p hp q hq hpq
        apply hcompat
        · rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · exact List.mem_append_left _ hp
            · exact List.mem_append_right _
                (List.mem_flatMap.mpr ⟨t, List.mem_cons_self, hp⟩)
          · exact List.mem_append_right _ (List.mem_flatMap.mpr
              (by
                obtain ⟨u, hu, hpu⟩ := List.mem_flatMap.mp hp
                exact ⟨u, List.mem_cons_of_mem t hu, hpu⟩))
        · rcases List.mem_append.mp hq with hq | hq
          · rcases List.mem_append.mp hq with hq | hq
            · exact List.mem_append_left _ hq
            · exact List.mem_append_right _
                (List.mem_flatMap.mpr ⟨t, List.mem_cons_self, hq⟩)
          · exact List.mem_append_right _ (List.mem_flatMap.mpr
              (by
                obtain ⟨u, hu, hqu⟩ := List.mem_flatMap.mp hq
                exact ⟨u, List.mem_cons_of_mem t hu, hqu⟩))
        · exact hpq
      · intro P hP
        apply hcert
        intro a ha
        have ha' := hP a ha
        rcases List.mem_append.mp ha' with ha' | ha'
        · rcases List.mem_append.mp ha' with ha' | ha'
          · exact List.mem_append_left _ ha'
          · exact List.mem_append_right _
              (List.mem_flatMap.mpr ⟨t, List.mem_cons_self, ha'⟩)
        · exact List.mem_append_right _ (List.mem_flatMap.mpr
            (by
              obtain ⟨u, hu, hau⟩ := List.mem_flatMap.mp ha'
              exact ⟨u, List.mem_cons_of_mem t hu, hau⟩))

#print axioms genRow_bounds
#print axioms advance_soundD
#print axioms false_of_checkSteps
#print axioms mem_of_compressHit
#print axioms exists_leftEdge_of_compressHit
#print axioms exists_rightEdge_of_compressHit

end Erdos650ThirteenClosure

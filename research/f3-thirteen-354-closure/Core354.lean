import Data354
import RegularReflectionCertificates

/-! # (3,5,4) thirteen-label profile: dominance + certificate closure

Stacked on the unbalanced-certificates lane: `actual_unbalanced_packet`
transports a genuine (3,5,4) geometry to ranked reflection rows with both
cut counts exactly 13, cross-row compatibility, strict coordinates and
`Realizes`.  This module closes the profile:

* a state tracks both counts, the frontier at left indices 0,1,2 only
  (weakening the frontier is sound: it only enlarges future choices),
  the mask of certificate triples already present, and the mask of
  certificate left edges already present;
* a transition is eligible when the counts can still reach 13, the row
  is accepted by the frontier, and no one of the 116 local obstruction
  certificates is completed (a completed certificate contradicts
  `Realizes` + strictness, via `RegularReflectionCertificates`);
* explicit dominance layers cover every eligible transition, and the
  final layer is empty.  The layer checks are kernel `decide`, split by
  layer; the generator is not trusted.

This excludes the (3,5,4) profile only.  It does not prove f3(13), and
the (4,5,3), (4,4,4), (3,6,3) profiles are separate lanes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Twelve.Unbalanced354

open Erdos650Twelve.UnbalancedRank

/-! ## Mask subset algebra -/

/-- `Sub a b`: every bit of `a` is present in `b`. -/
def Sub (a b : Nat) : Prop := (a &&& b) = a

instance (a b : Nat) : Decidable (Sub a b) :=
  inferInstanceAs (Decidable ((a &&& b) = a))

theorem sub_refl (a : Nat) : Sub a a := by
  unfold Sub
  apply Nat.eq_of_testBit_eq
  intro i
  simp

theorem sub_trans {a b c : Nat} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := by
  unfold Sub at *
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 := congrArg (fun n => n.testBit i) h1
  have e2 := congrArg (fun n => n.testBit i) h2
  simp only [Nat.testBit_and] at e1 e2 ⊢
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;>
    simp_all

theorem sub_lor_left (a b : Nat) : Sub a (a ||| b) := by
  unfold Sub
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem sub_lor_right (a b : Nat) : Sub a (b ||| a) := by
  unfold Sub
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem sub_lor_mono {a b c d : Nat} (h1 : Sub a c) (h2 : Sub b d) :
    Sub (a ||| b) (c ||| d) := by
  unfold Sub at *
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : a.testBit i = true → c.testBit i = true := by
    intro ha
    have e := congrArg (fun n => n.testBit i) h1
    simp only [Nat.testBit_and, ha, Bool.true_and] at e
    exact e
  have e2 : b.testBit i = true → d.testBit i = true := by
    intro hb
    have e := congrArg (fun n => n.testBit i) h2
    simp only [Nat.testBit_and, hb, Bool.true_and] at e
    exact e
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    cases hc : c.testBit i <;> cases hd : d.testBit i <;> simp_all

theorem sub_lor_of_sub {a b c : Nat} (h1 : Sub a c) (h2 : Sub b c) :
    Sub (a ||| b) c := by
  unfold Sub at *
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : a.testBit i = true → c.testBit i = true := by
    intro ha
    have e := congrArg (fun n => n.testBit i) h1
    simp only [Nat.testBit_and, ha, Bool.true_and] at e
    exact e
  have e2 : b.testBit i = true → c.testBit i = true := by
    intro hb
    have e := congrArg (fun n => n.testBit i) h2
    simp only [Nat.testBit_and, hb, Bool.true_and] at e
    exact e
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    cases hc : c.testBit i <;> simp_all

theorem testBit_of_sub {a b : Nat} (h : Sub a b) {i : Nat}
    (ha : a.testBit i = true) : b.testBit i = true := by
  have e := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and] at e
  rw [ha] at e
  simpa using e.symm

/-! ## Certificate masks of a pattern -/

def tripleBit (p : Triple) : Nat :=
  if p ∈ certTriples then 2 ^ (certTriples.idxOf p) else 0

def edgeBit (p : Triple) : Nat :=
  if (p.1, p.2.1) ∈ certEdges then 2 ^ (certEdges.idxOf (p.1, p.2.1)) else 0

def certMaskOf (P : List Triple) : Nat :=
  P.foldr (fun p m => tripleBit p ||| m) 0

def edgeMaskOf (P : List Triple) : Nat :=
  P.foldr (fun p m => edgeBit p ||| m) 0

theorem certMaskOf_append (P Q : List Triple) :
    certMaskOf (P ++ Q) = certMaskOf P ||| certMaskOf Q := by
  induction P with
  | nil => simp [certMaskOf]
  | cons p P ih =>
    simp only [List.cons_append, certMaskOf, List.foldr_cons] at ih ⊢
    rw [ih]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or]
    cases (tripleBit p).testBit i <;> cases (certMaskOf P).testBit i <;>
      cases (certMaskOf Q).testBit i <;> simp

theorem edgeMaskOf_append (P Q : List Triple) :
    edgeMaskOf (P ++ Q) = edgeMaskOf P ||| edgeMaskOf Q := by
  induction P with
  | nil => simp [edgeMaskOf]
  | cons p P ih =>
    simp only [List.cons_append, edgeMaskOf, List.foldr_cons] at ih ⊢
    rw [ih]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or]
    cases (edgeBit p).testBit i <;> cases (edgeMaskOf P).testBit i <;>
      cases (edgeMaskOf Q).testBit i <;> simp

theorem testBit_certMaskOf {P : List Triple} {i : Nat}
    (h : (certMaskOf P).testBit i = true) :
    ∃ q ∈ P, (tripleBit q).testBit i = true := by
  induction P with
  | nil => simp [certMaskOf] at h
  | cons p P ih =>
    simp only [certMaskOf, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, by simp, h⟩
    · obtain ⟨q, hq, hbit⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem p hq, hbit⟩

theorem testBit_edgeMaskOf {P : List Triple} {i : Nat}
    (h : (edgeMaskOf P).testBit i = true) :
    ∃ q ∈ P, (edgeBit q).testBit i = true := by
  induction P with
  | nil => simp [edgeMaskOf] at h
  | cons p P ih =>
    simp only [edgeMaskOf, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, by simp, h⟩
    · obtain ⟨q, hq, hbit⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem p hq, hbit⟩

theorem certTriples_nodup : certTriples.Nodup := by decide
theorem certEdges_nodup : certEdges.Nodup := by decide

/-- A certificate triple whose bit is present in the pattern mask
actually occurs in the pattern. -/
theorem mem_of_sub_certMask {P : List Triple} {m : Nat}
    (h : Sub m (certMaskOf P)) {p : Triple} (hp : p ∈ certTriples)
    (hbit : Sub (tripleBit p) m) : p ∈ P := by
  have hsub : Sub (tripleBit p) (certMaskOf P) := sub_trans hbit h
  have hbitp : tripleBit p = 2 ^ (certTriples.idxOf p) := by
    simp [tripleBit, hp]
  have htest : (certMaskOf P).testBit (certTriples.idxOf p) = true := by
    apply testBit_of_sub hsub
    rw [hbitp]
    simp
  obtain ⟨q, hqP, hqbit⟩ := testBit_certMaskOf htest
  by_cases hq : q ∈ certTriples
  · have hqbit' : tripleBit q = 2 ^ (certTriples.idxOf q) := by
      simp [tripleBit, hq]
    rw [hqbit'] at hqbit
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hqbit
    have e1 := List.getElem_idxOf (xs := certTriples) (x := q)
      (List.idxOf_lt_length_of_mem hq)
    have e2 := List.getElem_idxOf (xs := certTriples) (x := p)
      (List.idxOf_lt_length_of_mem hp)
    have hqp : q = p := by
      have hcc : certTriples[certTriples.idxOf q]'
            (List.idxOf_lt_length_of_mem hq) =
          certTriples[certTriples.idxOf p]'
            (List.idxOf_lt_length_of_mem hp) := by
        congr 1
      rw [e1, e2] at hcc
      exact hcc
    rwa [hqp] at hqP
  · simp [tripleBit, hq] at hqbit

/-- A certificate left edge whose bit is present in the pattern edge
mask is realized by a triple of the pattern. -/
theorem exists_of_sub_edgeMask {P : List Triple} {m : Nat}
    (h : Sub m (edgeMaskOf P)) {e : Nat × Nat} (he : e ∈ certEdges)
    (hbit : Sub (2 ^ (certEdges.idxOf e)) m) :
    ∃ q ∈ P, (q.1, q.2.1) = e := by
  have hsub : Sub (2 ^ (certEdges.idxOf e)) (edgeMaskOf P) := sub_trans hbit h
  have htest : (edgeMaskOf P).testBit (certEdges.idxOf e) = true := by
    apply testBit_of_sub hsub
    simp
  obtain ⟨q, hqP, hqbit⟩ := testBit_edgeMaskOf htest
  by_cases hq : (q.1, q.2.1) ∈ certEdges
  · have hqbit' : edgeBit q = 2 ^ (certEdges.idxOf (q.1, q.2.1)) := by
      simp [edgeBit, hq]
    rw [hqbit'] at hqbit
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hqbit
    have e1 := List.getElem_idxOf (xs := certEdges) (x := (q.1, q.2.1))
      (List.idxOf_lt_length_of_mem hq)
    have e2 := List.getElem_idxOf (xs := certEdges) (x := e)
      (List.idxOf_lt_length_of_mem he)
    have hqe : (q.1, q.2.1) = e := by
      have hcc : certEdges[certEdges.idxOf (q.1, q.2.1)]'
            (List.idxOf_lt_length_of_mem hq) =
          certEdges[certEdges.idxOf e]'
            (List.idxOf_lt_length_of_mem he) := by
        congr 1
      rw [e1, e2] at hcc
      exact hcc
    exact ⟨q, hqP, hqe⟩
  · simp [edgeBit, hq] at hqbit

/-! ## Frontier (left indices 0,1,2 only) and row information -/

def front (P : List Triple) (i : Nat) : Nat :=
  P.foldr (fun p z => max (if i ≤ p.1 then p.2.2 else 0) z) 0

theorem front_append (P Q : List Triple) (i : Nat) :
    front (P ++ Q) i = max (front P i) (front Q i) := by
  induction P with
  | nil => simp [front]
  | cons p P ih =>
    simp only [List.cons_append, front, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

theorem front_lt {P : List Triple} {i z : Nat} (hz : 0 < z) :
    front P i < z ↔ ∀ p ∈ P, p.1 < i ∨ p.2.2 < z := by
  induction P with
  | nil => simp [front, hz]
  | cons p P ih =>
    change max (if i ≤ p.1 then p.2.2 else 0) (front P i) < z ↔ _
    rw [max_lt_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases h : i ≤ p.1
    · simp [h, not_lt_of_ge h]
    · simp [h, hz, Nat.lt_of_not_ge h]

theorem front_le {P : List Triple} {i : Nat}
    (h : ∀ p ∈ P, p.2.2 ≤ 11) : front P i ≤ 11 := by
  induction P with
  | nil => simp [front]
  | cons p P ih =>
    have hp := h p (by simp)
    have hrest := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [front, List.foldr_cons] at hrest ⊢
    split <;> omega

def minZ (Q : List Triple) (i : Nat) : Nat :=
  (Q.filter (fun q => q.1 == i)).foldr (fun q m => min q.2.2 m) 12

theorem foldr_min_spec : ∀ l : List Triple,
    l.foldr (fun q m => min q.2.2 m) 12 = 12 ∨
    ∃ q ∈ l, q.2.2 = l.foldr (fun q m => min q.2.2 m) 12
  | [] => Or.inl rfl
  | q :: l => by
      simp only [List.foldr_cons, List.mem_cons]
      rcases foldr_min_spec l with h | ⟨w, hw, hwz⟩
      · rw [h]
        by_cases hle : q.2.2 ≤ 12
        · exact Or.inr ⟨q, Or.inl rfl, by omega⟩
        · exact Or.inl (by omega)
      · by_cases hle : q.2.2 ≤ l.foldr (fun q m => min q.2.2 m) 12
        · exact Or.inr ⟨q, Or.inl rfl, by omega⟩
        · exact Or.inr ⟨w, Or.inr hw, by omega⟩

theorem minZ_spec (Q : List Triple) (i : Nat) :
    minZ Q i = 12 ∨ ∃ q ∈ Q, q.1 = i ∧ q.2.2 = minZ Q i := by
  unfold minZ
  rcases foldr_min_spec (Q.filter (fun q => q.1 == i)) with h | ⟨q, hq, hqz⟩
  · exact Or.inl h
  · rw [List.mem_filter] at hq
    exact Or.inr ⟨q, hq.1, by simpa using hq.2, hqz⟩

/-! ## Packed state/row field decoders -/

abbrev sL (s : State) : Nat := s % 16
abbrev sR (s : State) : Nat := (s / 16) % 16
abbrev sF0 (s : State) : Nat := (s / 256) % 16
abbrev sF1 (s : State) : Nat := (s / 4096) % 16
abbrev sF2 (s : State) : Nat := (s / 65536) % 16
abbrev sMask (s : State) : Nat := (s / 1048576) % 137438953472
abbrev sEMask (s : State) : Nat := s / 144115188075855872

abbrev riL (ri : RowInfo) : Nat := ri % 16
abbrev riR (ri : RowInfo) : Nat := (ri / 16) % 16
abbrev riF0 (ri : RowInfo) : Nat := (ri / 256) % 16
abbrev riF1 (ri : RowInfo) : Nat := (ri / 4096) % 16
abbrev riF2 (ri : RowInfo) : Nat := (ri / 65536) % 16
abbrev riMin0 (ri : RowInfo) : Nat := (ri / 1048576) % 16
abbrev riMin1 (ri : RowInfo) : Nat := (ri / 16777216) % 16
abbrev riMin2 (ri : RowInfo) : Nat := (ri / 268435456) % 16
abbrev riCMask (ri : RowInfo) : Nat := (ri / 4294967296) % 137438953472
abbrev riEMask (ri : RowInfo) : Nat := ri / 590295810358705651712

theorem sub_le {a b : Nat} (h : Sub a b) : a ≤ b := by
  unfold Sub at h
  rw [← h]
  exact Nat.and_le_right

theorem lor_lt_mask {a b : Nat} (ha : a < 137438953472)
    (hb : b < 137438953472) : (a ||| b) < 137438953472 := by
  have h := Nat.or_lt_two_pow (n := 37) (by exact ha) (by exact hb)
  exact h

theorem lor_lt_64 {a b : Nat} (ha : a < 64) (hb : b < 64) :
    (a ||| b) < 64 := by
  have h := Nat.or_lt_two_pow (n := 6) (by exact ha) (by exact hb)
  exact h

theorem tripleBit_lt (p : Triple) : tripleBit p < 137438953472 := by
  unfold tripleBit
  by_cases hp : p ∈ certTriples
  · rw [if_pos hp]
    have hidx : certTriples.idxOf p < 37 := by
      have h := List.idxOf_lt_length_of_mem hp
      have hlen : certTriples.length = 37 := by decide
      omega
    have h := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hidx
    norm_num at h ⊢
    exact h
  · rw [if_neg hp]
    norm_num

theorem certMaskOf_lt : ∀ P : List Triple, certMaskOf P < 137438953472
  | [] => by simp [certMaskOf]
  | p :: P => by
      simp only [certMaskOf]
      exact lor_lt_mask (tripleBit_lt p) (certMaskOf_lt P)

theorem edgeBit_lt (p : Triple) : edgeBit p < 64 := by
  unfold edgeBit
  by_cases hp : (p.1, p.2.1) ∈ certEdges
  · rw [if_pos hp]
    have hidx : certEdges.idxOf (p.1, p.2.1) < 6 := by
      have h := List.idxOf_lt_length_of_mem hp
      have hlen : certEdges.length = 6 := by decide
      omega
    have h := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hidx
    norm_num at h ⊢
    exact h
  · rw [if_neg hp]
    norm_num

theorem edgeMaskOf_lt : ∀ P : List Triple, edgeMaskOf P < 64
  | [] => by simp [edgeMaskOf]
  | p :: P => by
      simp only [edgeMaskOf]
      exact lor_lt_64 (edgeBit_lt p) (edgeMaskOf_lt P)

theorem minZ_le (Q : List Triple) (i : Nat) : minZ Q i ≤ 12 := by
  unfold minZ
  induction Q.filter (fun q => q.1 == i) with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; omega

def rowInfoOf (Q : List Triple) : RowInfo :=
  leftCount Q + 16 * rightCount Q + 256 * front Q 0 + 4096 * front Q 1 +
  65536 * front Q 2 + 1048576 * minZ Q 0 + 16777216 * minZ Q 1 +
  268435456 * minZ Q 2 + 4294967296 * certMaskOf Q +
  590295810358705651712 * edgeMaskOf Q

theorem rowInfo_mem {t : Nat} (ht : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) :
    ∀ Q : List Triple, Q ∈ genRow t (List.range t) 12 →
    rowInfoOf Q ∈ rowInfos t := by
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide

theorem row_bounds {t : Nat} (ht : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) :
    ∀ Q : List Triple, Q ∈ genRow t (List.range t) 12 →
    leftCount Q ≤ 3 ∧ rightCount Q ≤ 4 ∧
    ∀ p ∈ Q, p.1 < 12 ∧ 0 < p.2.2 ∧ p.2.2 < 12 := by
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide

theorem leftCount_append (P Q : List Triple) :
    leftCount (P ++ Q) = leftCount P + leftCount Q := by
  simp [leftCount]

theorem rightCount_append (P Q : List Triple) :
    rightCount (P ++ Q) = rightCount P + rightCount Q := by
  simp [rightCount]

/-! ## States, eligibility, dominance, layer checker -/

def advance (s : State) (ri : RowInfo) : State :=
  (sL s + riL ri) + 16 * (sR s + riR ri) +
  256 * max (sF0 s) (riF0 ri) + 4096 * max (sF1 s) (riF1 ri) +
  65536 * max (sF2 s) (riF2 ri) +
  1048576 * (sMask s ||| riCMask ri) +
  144115188075855872 * (sEMask s ||| riEMask ri)

def certFree (s : State) : Bool :=
  certs.all fun c =>
    !(((c.1 &&& sMask s) == c.1) && ((c.2 &&& sEMask s) == c.2))

def eligible (t : Nat) (s : State) (ri : RowInfo) : Bool :=
  Nat.ble (sL s + riL ri) 13 && Nat.ble (sR s + riR ri) 13 &&
  Nat.ble 13 (sL s + riL ri + 3 * (7 - t)) &&
  Nat.ble 13 (sR s + riR ri + 4 * (7 - t)) &&
  Nat.blt (sF0 s) (riMin0 ri) && Nat.blt (sF1 s) (riMin1 ri) &&
  Nat.blt (sF2 s) (riMin2 ri) && certFree (advance s ri)

def dominates (u s : State) : Bool :=
  (sL u == sL s) && (sR u == sR s) &&
  Nat.ble (sF0 u) (sF0 s) && Nat.ble (sF1 u) (sF1 s) &&
  Nat.ble (sF2 u) (sF2 s) &&
  ((sMask u &&& sMask s) == sMask u) &&
  ((sEMask u &&& sEMask s) == sEMask u)

def dominatedIn (B : Layer) (s : State) : Bool :=
  B.any fun g => ((g.1.1 == sL s) && (g.1.2 == sR s)) &&
    g.2.any fun u => dominates u s

def checkLayer (t : Nat) (A B : Layer) : Bool :=
  A.all fun g => g.2.all fun s => (rowInfos t).all fun ri =>
    if eligible t s ri then dominatedIn B (advance s ri) else true

def memLayer (s : State) (A : Layer) : Prop :=
  ∃ g ∈ A, s ∈ g.2

def Covers (s : State) (P : List Triple) : Prop :=
  sL s = leftCount P ∧ sR s = rightCount P ∧
  sF0 s ≤ front P 0 ∧ sF1 s ≤ front P 1 ∧ sF2 s ≤ front P 2 ∧
  Sub (sMask s) (certMaskOf P) ∧ Sub (sEMask s) (edgeMaskOf P)

theorem covers_of_dominates {u s : State} {P : List Triple}
    (hdom : dominates u s = true) (hcov : Covers s P) : Covers u P := by
  unfold dominates at hdom
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hdom
  obtain ⟨⟨⟨⟨⟨⟨hl, hr⟩, hf0⟩, hf1⟩, hf2⟩, hm⟩, he⟩ := hdom
  refine ⟨by rw [hl, hcov.1], by rw [hr, hcov.2.1],
    le_trans hf0 hcov.2.2.1, le_trans hf1 hcov.2.2.2.1,
    le_trans hf2 hcov.2.2.2.2.1, ?_, ?_⟩
  · exact sub_trans hm hcov.2.2.2.2.2.1
  · exact sub_trans he hcov.2.2.2.2.2.2

def CertFreePattern (P : List Triple) : Prop :=
  ∀ c ∈ certs, ¬ (Sub c.1 (certMaskOf P) ∧ Sub c.2 (edgeMaskOf P))

theorem pack_sL {l r f0 f1 f2 mask em : Nat} (hl : l < 16) :
    sL (l + 16 * r + 256 * f0 + 4096 * f1 + 65536 * f2 +
      1048576 * mask + 144115188075855872 * em) = l := by
  unfold sL; omega

theorem pack_sR {l r f0 f1 f2 mask em : Nat} (hl : l < 16) (hr : r < 16) :
    sR (l + 16 * r + 256 * f0 + 4096 * f1 + 65536 * f2 +
      1048576 * mask + 144115188075855872 * em) = r := by
  unfold sR; omega

theorem pack_sF0 {l r f0 f1 f2 mask em : Nat}
    (hl : l < 16) (hr : r < 16) (hf0 : f0 < 16) :
    sF0 (l + 16 * r + 256 * f0 + 4096 * f1 + 65536 * f2 +
      1048576 * mask + 144115188075855872 * em) = f0 := by
  unfold sF0; omega

theorem pack_sF1 {l r f0 f1 f2 mask em : Nat}
    (hl : l < 16) (hr : r < 16) (hf0 : f0 < 16) (hf1 : f1 < 16) :
    sF1 (l + 16 * r + 256 * f0 + 4096 * f1 + 65536 * f2 +
      1048576 * mask + 144115188075855872 * em) = f1 := by
  unfold sF1; omega

theorem pack_sF2 {l r f0 f1 f2 mask em : Nat}
    (hl : l < 16) (hr : r < 16) (hf0 : f0 < 16) (hf1 : f1 < 16)
    (hf2 : f2 < 16) :
    sF2 (l + 16 * r + 256 * f0 + 4096 * f1 + 65536 * f2 +
      1048576 * mask + 144115188075855872 * em) = f2 := by
  unfold sF2; omega

theorem pack_sMask {l r f0 f1 f2 mask em : Nat}
    (hl : l < 16) (hr : r < 16) (hf0 : f0 < 16) (hf1 : f1 < 16)
    (hf2 : f2 < 16) (hm : mask < 137438953472) :
    sMask (l + 16 * r + 256 * f0 + 4096 * f1 + 65536 * f2 +
      1048576 * mask + 144115188075855872 * em) = mask := by
  unfold sMask; omega

theorem pack_sEMask {l r f0 f1 f2 mask em : Nat}
    (hl : l < 16) (hr : r < 16) (hf0 : f0 < 16) (hf1 : f1 < 16)
    (hf2 : f2 < 16) (hm : mask < 137438953472) :
    sEMask (l + 16 * r + 256 * f0 + 4096 * f1 + 65536 * f2 +
      1048576 * mask + 144115188075855872 * em) = em := by
  unfold sEMask; omega

theorem advance_sound {t : Nat} {A B : Layer} {s : State}
    {P Q : List Triple}
    (hcert : checkLayer t A B = true) (hs : memLayer s A)
    (ht : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7)
    (hQ : Q ∈ genRow t (List.range t) 12)
    (hcov : Covers s P)
    (hfit : leftCount P + leftCount Q ≤ 13 ∧
      rightCount P + rightCount Q ≤ 13 ∧
      13 ≤ leftCount P + leftCount Q + 3 * (7 - t) ∧
      13 ≤ rightCount P + rightCount Q + 4 * (7 - t))
    (hPz : ∀ p ∈ P, p.2.2 ≤ 11)
    (hcross : ∀ q ∈ Q, ∀ p ∈ P, p.1 < q.1 ∨ p.2.2 < q.2.2)
    (hfree : CertFreePattern (P ++ Q)) :
    ∃ u, memLayer u B ∧ Covers u (P ++ Q) := by
  obtain ⟨hl, hr, hf0, hf1, hf2, hm, he⟩ := hcov
  set ri := rowInfoOf Q with hri
  have hri_mem : ri ∈ rowInfos t := rowInfo_mem ht Q hQ
  have hQb := row_bounds ht Q hQ
  have hlQ := hQb.1
  have hrQ := hQb.2.1
  have hfrontQ0 : front Q 0 ≤ 11 :=
    front_le (fun q hq => by have hz := (hQb.2.2 q hq).2.2; omega)
  have hfrontQ1 : front Q 1 ≤ 11 :=
    front_le (fun q hq => by have hz := (hQb.2.2 q hq).2.2; omega)
  have hfrontQ2 : front Q 2 ≤ 11 :=
    front_le (fun q hq => by have hz := (hQb.2.2 q hq).2.2; omega)
  have hcm := certMaskOf_lt Q
  have hem := edgeMaskOf_lt Q
  have hmin0 := minZ_le Q 0
  have hmin1 := minZ_le Q 1
  have hmin2 := minZ_le Q 2
  have hriL : riL ri = leftCount Q := by
    rw [hri]; unfold riL rowInfoOf; omega
  have hriR : riR ri = rightCount Q := by
    rw [hri]; unfold riR rowInfoOf; omega
  have hriF0 : riF0 ri = front Q 0 := by
    rw [hri]; unfold riF0 rowInfoOf; omega
  have hriF1 : riF1 ri = front Q 1 := by
    rw [hri]; unfold riF1 rowInfoOf; omega
  have hriF2 : riF2 ri = front Q 2 := by
    rw [hri]; unfold riF2 rowInfoOf; omega
  have hriMin0 : riMin0 ri = minZ Q 0 := by
    rw [hri]; unfold riMin0 rowInfoOf; omega
  have hriMin1 : riMin1 ri = minZ Q 1 := by
    rw [hri]; unfold riMin1 rowInfoOf; omega
  have hriMin2 : riMin2 ri = minZ Q 2 := by
    rw [hri]; unfold riMin2 rowInfoOf; omega
  have hriCM : riCMask ri = certMaskOf Q := by
    rw [hri]; unfold riCMask rowInfoOf; omega
  have hriEM : riEMask ri = edgeMaskOf Q := by
    rw [hri]; unfold riEMask rowInfoOf; omega
  have hsMask : sMask s < 137438953472 := Nat.mod_lt _ (by norm_num)
  have hsEM : sEMask s < 64 := by
    have h1 := sub_le he
    have h2 := edgeMaskOf_lt P
    omega
  have hsF0 : sF0 s ≤ 11 := le_trans hf0 (front_le hPz)
  have hsF1 : sF1 s ≤ 11 := le_trans hf1 (front_le hPz)
  have hsF2 : sF2 s ≤ 11 := le_trans hf2 (front_le hPz)
  have hriF0le : riF0 ri ≤ 11 := by rw [hriF0]; exact hfrontQ0
  have hriF1le : riF1 ri ≤ 11 := by rw [hriF1]; exact hfrontQ1
  have hriF2le : riF2 ri ≤ 11 := by rw [hriF2]; exact hfrontQ2
  have hsumL : sL s + riL ri ≤ 13 := by
    rw [hriL, hl]; exact hfit.1
  have hsumR : sR s + riR ri ≤ 13 := by
    rw [hriR, hr]; exact hfit.2.1
  have hmaskLor : (sMask s ||| riCMask ri) < 137438953472 :=
    lor_lt_mask hsMask (by rw [hriCM]; exact hcm)
  have hemLor : (sEMask s ||| riEMask ri) < 64 :=
    lor_lt_64 hsEM (by rw [hriEM]; exact hem)
  have hadvL : sL (advance s ri) = sL s + riL ri := by
    unfold advance; exact pack_sL (by omega)
  have hadvR : sR (advance s ri) = sR s + riR ri := by
    unfold advance; exact pack_sR (by omega) (by omega)
  have hadvF0 : sF0 (advance s ri) = max (sF0 s) (riF0 ri) := by
    unfold advance; exact pack_sF0 (by omega) (by omega) (by omega)
  have hadvF1 : sF1 (advance s ri) = max (sF1 s) (riF1 ri) := by
    unfold advance
    exact pack_sF1 (by omega) (by omega) (by omega) (by omega)
  have hadvF2 : sF2 (advance s ri) = max (sF2 s) (riF2 ri) := by
    unfold advance
    exact pack_sF2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hadvMask : sMask (advance s ri) = sMask s ||| riCMask ri := by
    unfold advance
    exact pack_sMask (by omega) (by omega) (by omega) (by omega)
      (by omega) hmaskLor
  have hadvEM : sEMask (advance s ri) = sEMask s ||| riEMask ri := by
    unfold advance
    exact pack_sEMask (by omega) (by omega) (by omega) (by omega)
      (by omega) hmaskLor
  -- eligibility of the actual transition
  have hacc : sF0 s < riMin0 ri ∧ sF1 s < riMin1 ri ∧
      sF2 s < riMin2 ri := by
    have key : ∀ i : Nat, i < 3 →
        (if i = 0 then sF0 s else if i = 1 then sF1 s else sF2 s) <
        minZ Q i := by
      intro i hi
      have hfront : (if i = 0 then sF0 s else if i = 1 then sF1 s
          else sF2 s) ≤ front P i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · simpa using hf0
        · simpa using hf1
        · simpa using hf2
      rcases minZ_spec Q i with hmin | ⟨q, hqQ, hqi, hqz⟩
      · rw [hmin]
        have hle := front_le hPz (i := i)
        omega
      · rw [← hqz]
        have hqzpos : 0 < q.2.2 := (hQb.2.2 q hqQ).2.1
        have hlt : front P i < q.2.2 := by
          rw [front_lt hqzpos]
          intro p hp
          have hcr := hcross q hqQ p hp
          omega
        omega
    have k0 := key 0 (by decide)
    have k1 := key 1 (by decide)
    have k2 := key 2 (by decide)
    simp only [hriMin0, hriMin1, hriMin2]
    exact ⟨k0, k1, k2⟩
  have hfree_adv : certFree (advance s ri) = true := by
    unfold certFree
    rw [List.all_eq_true]
    intro c hc
    by_cases h1 : ((c.1 &&& sMask (advance s ri)) == c.1) = true
    · by_cases h2 : ((c.2 &&& sEMask (advance s ri)) == c.2) = true
      · exfalso
        have hc1 : Sub c.1 (sMask (advance s ri)) := by
          unfold Sub
          exact eq_of_beq h1
        have hc2 : Sub c.2 (sEMask (advance s ri)) := by
          unfold Sub
          exact eq_of_beq h2
        have hsub : Sub c.1 (certMaskOf (P ++ Q)) ∧
            Sub c.2 (edgeMaskOf (P ++ Q)) := by
          constructor
          · rw [hadvMask, hriCM] at hc1
            rw [certMaskOf_append]
            exact sub_trans hc1 (sub_lor_mono hm (sub_refl _))
          · rw [hadvEM, hriEM] at hc2
            rw [edgeMaskOf_append]
            exact sub_trans hc2 (sub_lor_mono he (sub_refl _))
        exact hfree c hc hsub
      · simp [h1, h2]
    · simp [h1]
  have helig : eligible t s ri = true := by
    unfold eligible
    rw [hriL, hriR]
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hacc.1⟩, hacc.2.1⟩, hacc.2.2⟩,
      hfree_adv⟩ <;> omega
  -- extract the dominating state from the layer check
  obtain ⟨g, hgA, hsg⟩ := hs
  have hcheck := List.all_eq_true.mp hcert g hgA
  have hcheck := List.all_eq_true.mp hcheck s hsg
  have hcheck := List.all_eq_true.mp hcheck ri hri_mem
  rw [if_pos helig] at hcheck
  unfold dominatedIn at hcheck
  obtain ⟨g', hg'B, hg'⟩ := List.any_eq_true.mp hcheck
  rw [Bool.and_eq_true] at hg'
  obtain ⟨u, hu, hdom⟩ := List.any_eq_true.mp hg'.2
  refine ⟨u, ⟨g', hg'B, hu⟩, covers_of_dominates hdom ?_⟩
  -- the advanced state covers P ++ Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hadvL, hriL, hl, leftCount_append]
  · rw [hadvR, hriR, hr, rightCount_append]
  · rw [hadvF0, hriF0, front_append]
    exact max_le_max hf0 le_rfl
  · rw [hadvF1, hriF1, front_append]
    exact max_le_max hf1 le_rfl
  · rw [hadvF2, hriF2, front_append]
    exact max_le_max hf2 le_rfl
  · rw [hadvMask, hriCM, certMaskOf_append]
    exact sub_lor_mono hm (sub_refl _)
  · rw [hadvEM, hriEM, edgeMaskOf_append]
    exact sub_lor_mono he (sub_refl _)

theorem sub_certMaskOf_of_mem {p : Triple} {P : List Triple} (hp : p ∈ P) :
    Sub (tripleBit p) (certMaskOf P) := by
  induction P with
  | nil => simp at hp
  | cons q P ih =>
    simp only [certMaskOf, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact sub_lor_left _ _
    · exact sub_trans (ih hp) (sub_lor_right _ _)

theorem sub_edgeMaskOf_of_mem {p : Triple} {P : List Triple} (hp : p ∈ P) :
    Sub (edgeBit p) (edgeMaskOf P) := by
  induction P with
  | nil => simp at hp
  | cons q P ih =>
    simp only [edgeMaskOf, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact sub_lor_left _ _
    · exact sub_trans (ih hp) (sub_lor_right _ _)

theorem sub_certMaskOf_mono {P Q : List Triple}
    (h : ∀ p ∈ P, p ∈ Q) : Sub (certMaskOf P) (certMaskOf Q) := by
  induction P with
  | nil =>
    unfold Sub certMaskOf
    simp
  | cons p P ih =>
    have hp : p ∈ Q := h p (by simp)
    have hrest := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    exact sub_lor_of_sub (sub_certMaskOf_of_mem hp) hrest

theorem sub_edgeMaskOf_mono {P Q : List Triple}
    (h : ∀ p ∈ P, p ∈ Q) : Sub (edgeMaskOf P) (edgeMaskOf Q) := by
  induction P with
  | nil =>
    unfold Sub edgeMaskOf
    simp
  | cons p P ih =>
    have hp : p ∈ Q := h p (by simp)
    have hrest := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    exact sub_lor_of_sub (sub_edgeMaskOf_of_mem hp) hrest

/-! ## Certificate dispatch: a completed certificate contradicts
strictness + `Realizes`, by the 116 local obstruction theorems. -/


theorem cert_not_subset_000 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 66593 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction000 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_001 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 608338050 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction001 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_002 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2218919042 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction002 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_003 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 1145471650 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (3,7,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction003 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_004 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 8661665442 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h10 : (4,7,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction004 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9) (hr.1 _ h10)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_005 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 68791174786 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (6,7,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction005 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_006 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 612532354 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction006 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_007 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 1149665954 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (3,7,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction007 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_008 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 34435630722 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (5,7,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction008 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_009 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 75661442 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction009 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 2 3 (by decide) (by decide)
  omega

theorem cert_not_subset_010 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 621183618 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction010 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_011 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2231764610 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction011 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_012 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 17264150146 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (5,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction012 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_013 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 608404640 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction013 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_014 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2218983584 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction014 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_015 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 460452 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction015 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_016 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 138625152 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction016 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_017 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 71369768 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction017 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_018 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 172131496 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction018 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_019 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 138642600 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction019 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_020 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 75695272 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction020 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_021 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 142836904 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction021 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_022 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 84346536 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction022 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_023 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 201361442 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction023 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_024 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 608340096 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction024 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_025 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 1145079844 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (3,7,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction025 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_026 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 8661338148 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (4,7,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction026 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_027 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 68790978724 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (6,7,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction027 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_028 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 612534400 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction028 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_029 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 1149405348 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (3,7,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction029 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_030 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 34435434660 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (5,7,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction030 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_031 {x : Nat → ℤ} {P : List Triple}
    (_hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 196768 (certMaskOf P) ∧ Sub 10 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction031 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3)
  obtain ⟨p, hp, hpe⟩ := exists_of_sub_edgeMask hesub (e := (0,4)) (by decide) (by decide)
  obtain ⟨q, hq, hqe⟩ := exists_of_sub_edgeMask hesub (e := (1,6)) (by decide) (by decide)
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpe
  obtain ⟨hq1, hq2⟩ := Prod.mk.inj hqe
  have hgap : x p.2.1 - x p.1 = x q.2.1 - x q.1 := by
    rw [hp1, hp2, hq1, hq2]
    exact heq
  have hpair := hr.2.1 p hp q hq (by omega) (by omega) hgap
  rw [hp1, hp2, hq1, hq2] at hpair
  exact absurd hpair (by decide)

theorem cert_not_subset_032 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2152368256 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction032 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_033 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 71862280 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction033 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_034 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 142837896 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction034 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_035 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 202082432 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction035 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_036 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 143296680 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction036 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_037 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 143231016 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction037 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_038 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 9076808 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction038 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_039 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 604668040 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction039 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_040 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 352880776 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,7,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction040 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_041 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 67733536 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction041 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_042 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 202082368 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction042 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_043 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2219347976 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction043 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_044 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 71995528 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction044 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_045 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 1083150984 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h10 : (3,7,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction045 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9) (hr.1 _ h10)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_046 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 34360136328 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (5,7,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction046 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_047 {x : Nat → ℤ} {P : List Triple}
    (_hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 9076872 (certMaskOf P) ∧ Sub 5 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction047 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  obtain ⟨p, hp, hpe⟩ := exists_of_sub_edgeMask hesub (e := (0,3)) (by decide) (by decide)
  obtain ⟨q, hq, hqe⟩ := exists_of_sub_edgeMask hesub (e := (1,5)) (by decide) (by decide)
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpe
  obtain ⟨hq1, hq2⟩ := Prod.mk.inj hqe
  have hgap : x p.2.1 - x p.1 = x q.2.1 - x q.1 := by
    rw [hp1, hp2, hq1, hq2]
    exact heq
  have hpair := hr.2.1 p hp q hq (by omega) (by omega) hgap
  rw [hp1, hp2, hq1, hq2] at hpair
  exact absurd hpair (by decide)

theorem cert_not_subset_048 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 84841096 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction048 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_049 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 206114856 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction049 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_050 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 206245960 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction050 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_051 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 1082954280 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (3,7,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction051 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_052 {x : Nat → ℤ} {P : List Triple}
    (_hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 823816 (certMaskOf P) ∧ Sub 33 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction052 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  obtain ⟨p, hp, hpe⟩ := exists_of_sub_edgeMask hesub (e := (0,3)) (by decide) (by decide)
  obtain ⟨q, hq, hqe⟩ := exists_of_sub_edgeMask hesub (e := (2,7)) (by decide) (by decide)
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpe
  obtain ⟨hq1, hq2⟩ := Prod.mk.inj hqe
  have hgap : x p.2.1 - x p.1 = x q.2.1 - x q.1 := by
    rw [hp1, hp2, hq1, hq2]
    exact heq
  have hpair := hr.2.1 p hp q hq (by omega) (by omega) hgap
  rw [hp1, hp2, hq1, hq2] at hpair
  exact absurd hpair (by decide)

theorem cert_not_subset_053 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 545820680 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction053 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_054 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 344883464 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,7,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction054 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_055 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 604606504 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction055 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_056 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 352555048 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,7,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction056 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_057 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 84840776 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (0,5,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction057 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_058 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 608800784 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction058 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_059 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2219413520 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction059 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_060 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 72061072 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction060 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_061 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 143331472 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction061 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_062 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 604737680 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction062 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_063 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2215350416 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction063 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_064 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 17247735952 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (5,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction064 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_065 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 139137104 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction065 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_066 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 545951808 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction066 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_067 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 269357632 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,7,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction067 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_068 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 1150189904 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (3,7,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction068 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_069 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 34436190528 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (5,7,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction069 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_070 {x : Nat → ℤ} {P : List Triple}
    (_hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 76452160 (certMaskOf P) ∧ Sub 17 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction070 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  obtain ⟨p, hp, hpe⟩ := exists_of_sub_edgeMask hesub (e := (0,3)) (by decide) (by decide)
  obtain ⟨q, hq, hqe⟩ := exists_of_sub_edgeMask hesub (e := (1,7)) (by decide) (by decide)
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpe
  obtain ⟨hq1, hq2⟩ := Prod.mk.inj hqe
  have hgap : x p.2.1 - x p.1 = x q.2.1 - x q.1 := by
    rw [hp1, hp2, hq1, hq2]
    exact heq
  have hpair := hr.2.1 p hp q hq (by omega) (by omega) hgap
  rw [hp1, hp2, hq1, hq2] at hpair
  exact absurd hpair (by decide)

theorem cert_not_subset_071 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 604737616 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction071 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_072 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 84906320 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (0,5,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h10 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction072 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9) (hr.1 _ h10)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_073 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 206274696 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction073 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_074 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 84845192 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction074 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_075 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 336109696 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,7,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction075 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_076 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 4816936 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction076 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_077 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 206274632 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction077 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_078 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 612991016 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction078 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_079 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 75833896 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction079 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_080 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 671645736 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction080 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_081 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 151822888 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction081 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_082 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 403316768 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,7,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction082 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_083 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 218341448 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction083 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_084 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 206274640 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction084 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_085 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 613089360 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction085 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_086 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 76522064 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h10 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction086 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9) (hr.1 _ h10)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_087 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 76521808 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (0,5,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h10 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction087 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9) (hr.1 _ h10)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_088 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 621518928 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction088 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_089 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 84910672 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h10 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction089 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9) (hr.1 _ h10)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_090 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 84779280 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,4) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction090 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_091 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 9601160 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction091 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_092 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 135467136 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction092 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_093 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 143757320 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction093 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_094 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 605163656 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction094 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_095 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2215809160 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction095 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_096 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 17180004488 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (5,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction096 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_097 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 202477600 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction097 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_098 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 202608704 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (1,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction098 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_099 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 4379942920 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (4,7,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction099 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_100 {x : Nat → ℤ} {P : List Triple}
    (_hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 83927048 (certMaskOf P) ∧ Sub 5 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction100 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4)
  obtain ⟨p, hp, hpe⟩ := exists_of_sub_edgeMask hesub (e := (0,3)) (by decide) (by decide)
  obtain ⟨q, hq, hqe⟩ := exists_of_sub_edgeMask hesub (e := (1,5)) (by decide) (by decide)
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpe
  obtain ⟨hq1, hq2⟩ := Prod.mk.inj hqe
  have hgap : x p.2.1 - x p.1 = x q.2.1 - x q.1 := by
    rw [hp1, hp2, hq1, hq2]
    exact heq
  have hpair := hr.2.1 p hp q hq (by omega) (by omega) hgap
  rw [hp1, hp2, hq1, hq2] at hpair
  exact absurd hpair (by decide)

theorem cert_not_subset_101 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 210796584 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction101 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_102 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 210993224 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction102 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_103 {x : Nat → ℤ} {P : List Triple}
    (_hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 84975624 (certMaskOf P) ∧ Sub 33 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction103 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5)
  obtain ⟨p, hp, hpe⟩ := exists_of_sub_edgeMask hesub (e := (0,3)) (by decide) (by decide)
  obtain ⟨q, hq, hqe⟩ := exists_of_sub_edgeMask hesub (e := (2,7)) (by decide) (by decide)
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpe
  obtain ⟨hq1, hq2⟩ := Prod.mk.inj hqe
  have hgap : x p.2.1 - x p.1 = x q.2.1 - x q.1 := by
    rw [hp1, hp2, hq1, hq2]
    exact heq
  have hpair := hr.2.1 p hp q hq (by omega) (by omega) hgap
  rw [hp1, hp2, hq1, hq2] at hpair
  exact absurd hpair (by decide)

theorem cert_not_subset_104 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 210927760 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction104 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_105 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 218341520 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction105 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_106 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 210993232 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (2,6,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction106 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_107 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 85434960 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (0,6,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h10 : (1,7,11) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction107 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9) (hr.1 _ h10)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_108 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 4380008464 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (4,7,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction108 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_109 {x : Nat → ℤ} {P : List Triple}
    (_hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 85041168 (certMaskOf P) ∧ Sub 17 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,5) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction109 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  obtain ⟨p, hp, hpe⟩ := exists_of_sub_edgeMask hesub (e := (0,3)) (by decide) (by decide)
  obtain ⟨q, hq, hqe⟩ := exists_of_sub_edgeMask hesub (e := (1,7)) (by decide) (by decide)
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpe
  obtain ⟨hq1, hq2⟩ := Prod.mk.inj hqe
  have hgap : x p.2.1 - x p.1 = x q.2.1 - x q.1 := by
    rw [hp1, hp2, hq1, hq2]
    exact heq
  have hpair := hr.2.1 p hp q hq (by omega) (by omega) hgap
  rw [hp1, hp2, hq1, hq2] at hpair
  exact absurd hpair (by decide)

theorem cert_not_subset_110 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 623026312 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction110 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_111 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2233639048 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction111 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_112 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 17198915720 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (0,5,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (5,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction112 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_113 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 623091792 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (3,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction113 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_114 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 2216886352 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (2,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (4,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction114 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset_115 {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P) :
    ¬ (Sub 17266090064 (certMaskOf P) ∧ Sub 0 (edgeMaskOf P)) := by
  rintro ⟨hsub, hesub⟩
  have h0 : (0,3,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h1 : (1,3,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h2 : (2,3,6) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h3 : (0,4,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h4 : (1,4,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h5 : (2,4,7) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h6 : (1,5,9) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h7 : (2,5,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h8 : (1,6,10) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have h9 : (5,6,8) ∈ P := mem_of_sub_certMask hsub (by decide) (by decide)
  have heq := Erdos650RegularRank.reflectObstruction115 x (hr.1 _ h0) (hr.1 _ h1) (hr.1 _ h2) (hr.1 _ h3) (hr.1 _ h4) (hr.1 _ h5) (hr.1 _ h6) (hr.1 _ h7) (hr.1 _ h8) (hr.1 _ h9)
  have hlt := hs 0 1 (by decide) (by decide)
  omega

theorem cert_not_subset {x : Nat → ℤ} {P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x P)
    (c : Nat × Nat) (hc : c ∈ certs) :
    ¬ (Sub c.1 (certMaskOf P) ∧ Sub c.2 (edgeMaskOf P)) := by
  simp only [certs, List.mem_cons] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals first
    | exact cert_not_subset_000 hs hr
    | exact cert_not_subset_001 hs hr
    | exact cert_not_subset_002 hs hr
    | exact cert_not_subset_003 hs hr
    | exact cert_not_subset_004 hs hr
    | exact cert_not_subset_005 hs hr
    | exact cert_not_subset_006 hs hr
    | exact cert_not_subset_007 hs hr
    | exact cert_not_subset_008 hs hr
    | exact cert_not_subset_009 hs hr
    | exact cert_not_subset_010 hs hr
    | exact cert_not_subset_011 hs hr
    | exact cert_not_subset_012 hs hr
    | exact cert_not_subset_013 hs hr
    | exact cert_not_subset_014 hs hr
    | exact cert_not_subset_015 hs hr
    | exact cert_not_subset_016 hs hr
    | exact cert_not_subset_017 hs hr
    | exact cert_not_subset_018 hs hr
    | exact cert_not_subset_019 hs hr
    | exact cert_not_subset_020 hs hr
    | exact cert_not_subset_021 hs hr
    | exact cert_not_subset_022 hs hr
    | exact cert_not_subset_023 hs hr
    | exact cert_not_subset_024 hs hr
    | exact cert_not_subset_025 hs hr
    | exact cert_not_subset_026 hs hr
    | exact cert_not_subset_027 hs hr
    | exact cert_not_subset_028 hs hr
    | exact cert_not_subset_029 hs hr
    | exact cert_not_subset_030 hs hr
    | exact cert_not_subset_031 hs hr
    | exact cert_not_subset_032 hs hr
    | exact cert_not_subset_033 hs hr
    | exact cert_not_subset_034 hs hr
    | exact cert_not_subset_035 hs hr
    | exact cert_not_subset_036 hs hr
    | exact cert_not_subset_037 hs hr
    | exact cert_not_subset_038 hs hr
    | exact cert_not_subset_039 hs hr
    | exact cert_not_subset_040 hs hr
    | exact cert_not_subset_041 hs hr
    | exact cert_not_subset_042 hs hr
    | exact cert_not_subset_043 hs hr
    | exact cert_not_subset_044 hs hr
    | exact cert_not_subset_045 hs hr
    | exact cert_not_subset_046 hs hr
    | exact cert_not_subset_047 hs hr
    | exact cert_not_subset_048 hs hr
    | exact cert_not_subset_049 hs hr
    | exact cert_not_subset_050 hs hr
    | exact cert_not_subset_051 hs hr
    | exact cert_not_subset_052 hs hr
    | exact cert_not_subset_053 hs hr
    | exact cert_not_subset_054 hs hr
    | exact cert_not_subset_055 hs hr
    | exact cert_not_subset_056 hs hr
    | exact cert_not_subset_057 hs hr
    | exact cert_not_subset_058 hs hr
    | exact cert_not_subset_059 hs hr
    | exact cert_not_subset_060 hs hr
    | exact cert_not_subset_061 hs hr
    | exact cert_not_subset_062 hs hr
    | exact cert_not_subset_063 hs hr
    | exact cert_not_subset_064 hs hr
    | exact cert_not_subset_065 hs hr
    | exact cert_not_subset_066 hs hr
    | exact cert_not_subset_067 hs hr
    | exact cert_not_subset_068 hs hr
    | exact cert_not_subset_069 hs hr
    | exact cert_not_subset_070 hs hr
    | exact cert_not_subset_071 hs hr
    | exact cert_not_subset_072 hs hr
    | exact cert_not_subset_073 hs hr
    | exact cert_not_subset_074 hs hr
    | exact cert_not_subset_075 hs hr
    | exact cert_not_subset_076 hs hr
    | exact cert_not_subset_077 hs hr
    | exact cert_not_subset_078 hs hr
    | exact cert_not_subset_079 hs hr
    | exact cert_not_subset_080 hs hr
    | exact cert_not_subset_081 hs hr
    | exact cert_not_subset_082 hs hr
    | exact cert_not_subset_083 hs hr
    | exact cert_not_subset_084 hs hr
    | exact cert_not_subset_085 hs hr
    | exact cert_not_subset_086 hs hr
    | exact cert_not_subset_087 hs hr
    | exact cert_not_subset_088 hs hr
    | exact cert_not_subset_089 hs hr
    | exact cert_not_subset_090 hs hr
    | exact cert_not_subset_091 hs hr
    | exact cert_not_subset_092 hs hr
    | exact cert_not_subset_093 hs hr
    | exact cert_not_subset_094 hs hr
    | exact cert_not_subset_095 hs hr
    | exact cert_not_subset_096 hs hr
    | exact cert_not_subset_097 hs hr
    | exact cert_not_subset_098 hs hr
    | exact cert_not_subset_099 hs hr
    | exact cert_not_subset_100 hs hr
    | exact cert_not_subset_101 hs hr
    | exact cert_not_subset_102 hs hr
    | exact cert_not_subset_103 hs hr
    | exact cert_not_subset_104 hs hr
    | exact cert_not_subset_105 hs hr
    | exact cert_not_subset_106 hs hr
    | exact cert_not_subset_107 hs hr
    | exact cert_not_subset_108 hs hr
    | exact cert_not_subset_109 hs hr
    | exact cert_not_subset_110 hs hr
    | exact cert_not_subset_111 hs hr
    | exact cert_not_subset_112 hs hr
    | exact cert_not_subset_113 hs hr
    | exact cert_not_subset_114 hs hr
    | exact cert_not_subset_115 hs hr
    | simp at h

theorem certFreePattern_of_realizes {x : Nat → ℤ} {T P : List Triple}
    (hs : ∀ i j, i < j → j < 12 → x i < x j) (hr : Realizes x T)
    (hsub : ∀ p ∈ P, p ∈ T) : CertFreePattern P := by
  intro c hc hcon
  exact cert_not_subset hs hr c hc
    ⟨sub_trans hcon.1 (sub_certMaskOf_mono hsub),
     sub_trans hcon.2 (sub_edgeMaskOf_mono hsub)⟩

theorem checkLayer_append (t : Nat) (A1 A2 B : Layer) :
    checkLayer t (A1 ++ A2) B = (checkLayer t A1 B && checkLayer t A2 B) := by
  simp [checkLayer, List.all_append]

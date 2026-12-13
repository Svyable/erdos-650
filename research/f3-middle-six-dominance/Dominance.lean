import Frontier

/-! Exact dominance certificate for the middle-six reflection profile.
The front of a reachable prefix can be replaced by a coordinatewise smaller
front with the same two edge counts. Each transition is verified by reduction
in Lean, not by external computation or trusted native evaluation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Erdos650Twelve.MiddleSixRank

abbrev State := Nat × Nat × List Nat

private theorem split_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

def Fits (t l r : Nat) : Prop :=
  l ≤ 13 ∧ r ≤ 13 ∧ 13 ≤ l + 3*(8-t) ∧ 13 ≤ r + 3*(8-t)

instance (t l r : Nat) : Decidable (Fits t l r) := by
  unfold Fits
  infer_instance

def eligible (t : Nat) (s : State) (Q : List Triple) : Bool :=
  decide (Fits t (s.1 + leftCount Q) (s.2.1 + rightCount Q)) &&
    accepts s.2.2 Q

def advance (s : State) (Q : List Triple) : State :=
  (s.1+leftCount Q, s.2.1+rightCount Q, fused s.2.2 Q)

def dominates (u s : State) : Bool :=
  decide (u.1=s.1 ∧ u.2.1=s.2.1) &&
    (List.range 12).all (fun i => decide (atIndex u.2.2 i ≤ atIndex s.2.2 i))

def checkLayer (t : Nat) (A B : List State) : Bool :=
  A.all fun s => (genRow t (List.range t) 12).all fun Q =>
    if eligible t s Q then B.any (fun u => dominates u (advance s Q)) else true

def Covers (s : State) (P : List Triple) : Prop :=
  s.1=leftCount P ∧ s.2.1=rightCount P ∧
    ∀ i<12, atIndex s.2.2 i ≤ front P i

theorem leftCount_append (P Q : List Triple) :
    leftCount (P++Q)=leftCount P+leftCount Q := by
  simp [leftCount]

theorem rightCount_append (P Q : List Triple) :
    rightCount (P++Q)=rightCount P+rightCount Q := by
  simp [rightCount]

theorem leftCount_nil : leftCount [] = 0 := rfl
theorem rightCount_nil : rightCount [] = 0 := rfl

theorem at_fused (F : List Nat) (Q : List Triple) {i : Nat} (hi : i<12) :
    atIndex (fused F Q) i = max (atIndex F i) (front Q i) := by
  simp [fused, atIndex, hi]

/-- Sound one-sided compression: weakening a frontier preserves every
compatible continuation. The checker is allowed to replace a successor
by any still weaker state with exactly the same edge counts. -/
theorem advance_sound {t : Nat} {A B : List State} {s : State} {P Q : List Triple}
    (hcert : checkLayer t A B = true) (hs : s∈A)
    (hQ : Q∈genRow t (List.range t) 12)
    (hcov : Covers s P)
    (hfit : Fits t (leftCount P + leftCount Q) (rightCount P + rightCount Q))
    (hv : ∀ q∈Q, q.1<12 ∧ 0<q.2.2)
    (hcross : ∀ q∈Q, ∀ p∈P, p.1<q.1 ∨ p.2.2<q.2.2) :
    ∃ u∈B, Covers u (P++Q) := by
  obtain ⟨hl,hr,hdom⟩ := hcov
  have hacc : accepts s.2.2 Q = true := by
    unfold accepts
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    have hf := (front_lt (hv q hq).2).mpr (hcross q hq)
    exact lt_of_le_of_lt (hdom q.1 (hv q hq).1) hf
  have hpass : eligible t s Q = true := by
    unfold eligible
    rw [hacc,hl,hr]
    simp [hfit]
  have hs' := List.all_eq_true.mp hcert s hs
  have hq' := List.all_eq_true.mp hs' Q hQ
  have hex : B.any (fun u => dominates u (advance s Q)) = true := by
    simpa only [hpass, if_true] using hq'
  obtain ⟨u,hu,hdu⟩ := List.any_eq_true.mp hex
  have hpair := split_and hdu
  obtain ⟨hul,hur⟩ := of_decide_eq_true hpair.1
  refine ⟨u,hu,?_,?_,?_⟩
  · change u.1 = s.1 + leftCount Q at hul
    rw [leftCount_append, ← hl]
    exact hul
  · change u.2.1 = s.2.1 + rightCount Q at hur
    rw [rightCount_append, ← hr]
    exact hur
  · intro i hi
    have hh := of_decide_eq_true (List.all_eq_true.mp hpair.2 i (List.mem_range.mpr hi))
    change atIndex u.2.2 i ≤ atIndex (fused s.2.2 Q) i at hh
    rw [at_fused _ _ hi] at hh
    rw [front_append]
    exact hh.trans (max_le_max (hdom i hi) le_rfl)

def rowOK (Q : List Triple) : Bool :=
  decide (leftCount Q≤3 ∧ rightCount Q≤3) &&
    Q.all (fun p => decide (p.1<12 ∧ 0<p.2.2))

theorem row_checks (t : Nat) (ht : 3≤t) (hu : t≤8) :
    (genRow t (List.range t) 12).all rowOK = true := by
  interval_cases t <;> decide

theorem row_bounds (t : Nat) (Q : List Triple) (ht : 3≤t) (hu : t≤8)
    (hQ : Q∈genRow t (List.range t) 12) :
    leftCount Q≤3 ∧ rightCount Q≤3 ∧ (∀ p∈Q, p.1<12 ∧ 0<p.2.2) := by
  have h := List.all_eq_true.mp (row_checks t ht hu) Q hQ
  have hb := split_and h
  obtain ⟨hl,hr⟩ := of_decide_eq_true hb.1
  exact ⟨hl,hr,fun p hp => of_decide_eq_true (List.all_eq_true.mp hb.2 p hp)⟩

-- Explicit covering layers. The checker above, rather than the generator,
-- is the source of proof. A state need not itself be reachable.
def layer0 : List State := [(0, 0, [0,0,0,0,0,0,0,0,0,0,0,0])]

def layer1 : List State := [(0, 0, [0,0,0,0,0,0,0,0,0,0,0,0]),
  (1, 0, [4,0,0,0,0,0,0,0,0,0,0,0]),
  (1, 1, [9,0,0,0,0,0,0,0,0,0,0,0]),
  (2, 0, [5,4,0,0,0,0,0,0,0,0,0,0]),
  (2, 1, [9,4,0,0,0,0,0,0,0,0,0,0]),
  (2, 2, [10,9,0,0,0,0,0,0,0,0,0,0]),
  (3, 0, [6,5,4,0,0,0,0,0,0,0,0,0]),
  (3, 1, [9,5,4,0,0,0,0,0,0,0,0,0]),
  (3, 2, [10,9,4,0,0,0,0,0,0,0,0,0]),
  (3, 3, [11,10,9,0,0,0,0,0,0,0,0,0])]

def layer2 : List State := [(1, 1, [9,0,0,0,0,0,0,0,0,0,0,0]),
  (1, 2, [9,9,9,9,0,0,0,0,0,0,0,0]),
  (2, 1, [9,0,0,0,0,0,0,0,0,0,0,0]),
  (2, 2, [9,9,0,0,0,0,0,0,0,0,0,0]),
  (2, 2, [10,0,0,0,0,0,0,0,0,0,0,0]),
  (2, 3, [10,9,9,9,0,0,0,0,0,0,0,0]),
  (3, 1, [9,4,0,0,0,0,0,0,0,0,0,0]),
  (3, 2, [9,9,0,0,0,0,0,0,0,0,0,0]),
  (3, 2, [10,4,0,0,0,0,0,0,0,0,0,0]),
  (3, 3, [10,9,0,0,0,0,0,0,0,0,0,0]),
  (3, 4, [10,10,9,9,0,0,0,0,0,0,0,0]),
  (3, 4, [11,9,9,9,0,0,0,0,0,0,0,0]),
  (4, 1, [9,5,0,0,0,0,0,0,0,0,0,0]),
  (4, 2, [9,9,4,0,0,0,0,0,0,0,0,0]),
  (4, 2, [10,5,0,0,0,0,0,0,0,0,0,0]),
  (4, 3, [10,9,0,0,0,0,0,0,0,0,0,0]),
  (4, 4, [10,10,9,0,0,0,0,0,0,0,0,0]),
  (4, 4, [11,9,9,0,0,0,0,0,0,0,0,0]),
  (4, 4, [11,10,0,0,0,0,0,0,0,0,0,0]),
  (4, 5, [11,10,9,9,0,0,0,0,0,0,0,0]),
  (5, 1, [9,5,5,0,0,0,0,0,0,0,0,0]),
  (5, 1, [9,6,4,0,0,0,0,0,0,0,0,0]),
  (5, 2, [9,9,5,0,0,0,0,0,0,0,0,0]),
  (5, 2, [10,5,5,0,0,0,0,0,0,0,0,0]),
  (5, 2, [10,6,4,0,0,0,0,0,0,0,0,0]),
  (5, 3, [10,9,4,0,0,0,0,0,0,0,0,0]),
  (5, 4, [10,10,9,0,0,0,0,0,0,0,0,0]),
  (5, 4, [11,9,9,0,0,0,0,0,0,0,0,0]),
  (5, 4, [11,10,4,0,0,0,0,0,0,0,0,0]),
  (5, 5, [11,10,9,0,0,0,0,0,0,0,0,0]),
  (5, 6, [11,11,10,9,0,0,0,0,0,0,0,0]),
  (6, 1, [9,6,5,0,0,0,0,0,0,0,0,0]),
  (6, 2, [10,6,5,0,0,0,0,0,0,0,0,0]),
  (6, 3, [10,9,5,0,0,0,0,0,0,0,0,0]),
  (6, 4, [11,10,5,0,0,0,0,0,0,0,0,0]),
  (6, 5, [11,10,9,0,0,0,0,0,0,0,0,0])]

def layer3 : List State := [(4, 4, [10,9,9,0,0,0,0,0,0,0,0,0]),
  (4, 4, [10,10,0,0,0,0,0,0,0,0,0,0]),
  (4, 4, [11,9,0,0,0,0,0,0,0,0,0,0]),
  (4, 5, [10,10,9,9,0,0,0,0,0,0,0,0]),
  (4, 5, [11,9,9,9,0,0,0,0,0,0,0,0]),
  (4, 6, [10,10,10,9,9,0,0,0,0,0,0,0]),
  (4, 6, [11,10,9,9,9,0,0,0,0,0,0,0]),
  (4, 6, [11,10,10,10,0,0,0,0,0,0,0,0]),
  (4, 7, [11,10,10,10,9,0,0,0,0,0,0,0]),
  (5, 4, [10,9,9,0,0,0,0,0,0,0,0,0]),
  (5, 4, [10,10,0,0,0,0,0,0,0,0,0,0]),
  (5, 4, [11,9,0,0,0,0,0,0,0,0,0,0]),
  (5, 5, [10,10,9,0,0,0,0,0,0,0,0,0]),
  (5, 5, [11,9,9,0,0,0,0,0,0,0,0,0]),
  (5, 5, [11,10,0,0,0,0,0,0,0,0,0,0]),
  (5, 6, [10,10,10,9,0,0,0,0,0,0,0,0]),
  (5, 6, [11,10,9,9,0,0,0,0,0,0,0,0]),
  (5, 7, [11,10,10,9,9,0,0,0,0,0,0,0]),
  (5, 7, [11,11,9,9,9,0,0,0,0,0,0,0]),
  (5, 7, [11,11,10,10,0,0,0,0,0,0,0,0]),
  (5, 8, [11,11,10,10,9,0,0,0,0,0,0,0]),
  (6, 4, [10,9,9,0,0,0,0,0,0,0,0,0]),
  (6, 4, [10,10,4,0,0,0,0,0,0,0,0,0]),
  (6, 4, [11,9,0,0,0,0,0,0,0,0,0,0]),
  (6, 5, [10,10,9,0,0,0,0,0,0,0,0,0]),
  (6, 5, [11,9,9,0,0,0,0,0,0,0,0,0]),
  (6, 5, [11,10,0,0,0,0,0,0,0,0,0,0]),
  (6, 6, [10,10,10,9,0,0,0,0,0,0,0,0]),
  (6, 6, [11,10,9,0,0,0,0,0,0,0,0,0]),
  (6, 7, [11,10,10,9,0,0,0,0,0,0,0,0]),
  (6, 7, [11,11,9,9,0,0,0,0,0,0,0,0]),
  (6, 8, [11,11,10,9,9,0,0,0,0,0,0,0]),
  (6, 8, [11,11,11,10,0,0,0,0,0,0,0,0]),
  (6, 9, [11,11,11,10,9,0,0,0,0,0,0,0]),
  (7, 4, [10,9,9,0,0,0,0,0,0,0,0,0]),
  (7, 4, [10,10,5,0,0,0,0,0,0,0,0,0]),
  (7, 4, [11,9,4,0,0,0,0,0,0,0,0,0]),
  (7, 5, [10,10,9,0,0,0,0,0,0,0,0,0]),
  (7, 5, [11,9,9,0,0,0,0,0,0,0,0,0]),
  (7, 5, [11,10,4,0,0,0,0,0,0,0,0,0]),
  (7, 6, [11,10,9,0,0,0,0,0,0,0,0,0]),
  (7, 7, [11,10,10,9,0,0,0,0,0,0,0,0]),
  (7, 7, [11,11,9,9,0,0,0,0,0,0,0,0]),
  (7, 7, [11,11,10,0,0,0,0,0,0,0,0,0]),
  (7, 8, [11,11,10,9,0,0,0,0,0,0,0,0]),
  (8, 4, [10,10,6,0,0,0,0,0,0,0,0,0]),
  (8, 4, [11,9,5,0,0,0,0,0,0,0,0,0]),
  (8, 5, [10,10,9,0,0,0,0,0,0,0,0,0]),
  (8, 5, [11,9,9,0,0,0,0,0,0,0,0,0]),
  (8, 5, [11,10,5,0,0,0,0,0,0,0,0,0]),
  (8, 6, [11,10,9,0,0,0,0,0,0,0,0,0]),
  (8, 7, [11,11,10,0,0,0,0,0,0,0,0,0]),
  (8, 8, [11,11,10,9,0,0,0,0,0,0,0,0]),
  (9, 4, [11,9,6,0,0,0,0,0,0,0,0,0]),
  (9, 5, [11,10,6,0,0,0,0,0,0,0,0,0]),
  (9, 6, [11,10,9,0,0,0,0,0,0,0,0,0])]

def layer4 : List State := [(7, 7, [10,10,10,9,0,0,0,0,0,0,0,0]),
  (7, 7, [11,10,9,9,0,0,0,0,0,0,0,0]),
  (7, 7, [11,10,10,0,0,0,0,0,0,0,0,0]),
  (7, 7, [11,11,9,0,0,0,0,0,0,0,0,0]),
  (7, 8, [11,10,10,9,0,0,0,0,0,0,0,0]),
  (7, 8, [11,11,9,9,0,0,0,0,0,0,0,0]),
  (7, 9, [11,10,10,10,9,0,0,0,0,0,0,0]),
  (7, 9, [11,11,10,9,9,0,0,0,0,0,0,0]),
  (7, 9, [11,11,10,10,0,0,0,0,0,0,0,0]),
  (7, 10, [11,11,10,10,9,0,0,0,0,0,0,0]),
  (7, 10, [11,11,11,9,9,9,0,0,0,0,0,0]),
  (7, 11, [11,11,11,10,9,9,0,0,0,0,0,0]),
  (8, 7, [10,10,10,9,0,0,0,0,0,0,0,0]),
  (8, 7, [11,10,9,9,0,0,0,0,0,0,0,0]),
  (8, 7, [11,10,10,0,0,0,0,0,0,0,0,0]),
  (8, 7, [11,11,9,0,0,0,0,0,0,0,0,0]),
  (8, 8, [11,10,10,9,0,0,0,0,0,0,0,0]),
  (8, 8, [11,11,9,9,0,0,0,0,0,0,0,0]),
  (8, 8, [11,11,10,0,0,0,0,0,0,0,0,0]),
  (8, 9, [11,11,10,9,0,0,0,0,0,0,0,0]),
  (8, 10, [11,11,10,10,9,0,0,0,0,0,0,0]),
  (8, 10, [11,11,11,9,9,0,0,0,0,0,0,0]),
  (8, 10, [11,11,11,10,0,0,0,0,0,0,0,0]),
  (8, 11, [11,11,11,10,9,0,0,0,0,0,0,0]),
  (9, 7, [10,10,10,9,0,0,0,0,0,0,0,0]),
  (9, 7, [11,10,9,9,0,0,0,0,0,0,0,0]),
  (9, 7, [11,10,10,0,0,0,0,0,0,0,0,0]),
  (9, 7, [11,11,9,0,0,0,0,0,0,0,0,0]),
  (9, 8, [11,10,10,9,0,0,0,0,0,0,0,0]),
  (9, 8, [11,11,9,9,0,0,0,0,0,0,0,0]),
  (9, 8, [11,11,10,0,0,0,0,0,0,0,0,0]),
  (9, 9, [11,11,10,9,0,0,0,0,0,0,0,0]),
  (9, 10, [11,11,11,9,9,0,0,0,0,0,0,0]),
  (9, 10, [11,11,11,10,0,0,0,0,0,0,0,0]),
  (9, 11, [11,11,11,10,9,0,0,0,0,0,0,0]),
  (10, 7, [11,10,10,0,0,0,0,0,0,0,0,0]),
  (10, 7, [11,11,9,0,0,0,0,0,0,0,0,0]),
  (10, 8, [11,10,10,9,0,0,0,0,0,0,0,0]),
  (10, 8, [11,11,9,9,0,0,0,0,0,0,0,0]),
  (10, 8, [11,11,10,0,0,0,0,0,0,0,0,0]),
  (10, 9, [11,11,10,9,0,0,0,0,0,0,0,0]),
  (11, 7, [11,11,9,0,0,0,0,0,0,0,0,0]),
  (11, 8, [11,11,10,0,0,0,0,0,0,0,0,0]),
  (11, 9, [11,11,10,9,0,0,0,0,0,0,0,0])]

def layer5 : List State := [(10, 10, [11,10,10,10,9,0,0,0,0,0,0,0]),
  (10, 10, [11,11,10,9,9,0,0,0,0,0,0,0]),
  (10, 10, [11,11,10,10,0,0,0,0,0,0,0,0]),
  (10, 10, [11,11,11,9,0,0,0,0,0,0,0,0]),
  (10, 11, [11,11,10,10,9,0,0,0,0,0,0,0]),
  (10, 11, [11,11,11,9,9,0,0,0,0,0,0,0]),
  (10, 11, [11,11,11,10,0,0,0,0,0,0,0,0]),
  (10, 12, [11,11,11,10,9,0,0,0,0,0,0,0]),
  (11, 10, [11,11,10,9,9,0,0,0,0,0,0,0]),
  (11, 10, [11,11,10,10,0,0,0,0,0,0,0,0]),
  (11, 10, [11,11,11,9,0,0,0,0,0,0,0,0]),
  (11, 11, [11,11,10,10,9,0,0,0,0,0,0,0]),
  (11, 11, [11,11,11,9,9,0,0,0,0,0,0,0]),
  (11, 11, [11,11,11,10,0,0,0,0,0,0,0,0]),
  (11, 12, [11,11,11,10,9,0,0,0,0,0,0,0]),
  (12, 10, [11,11,11,9,0,0,0,0,0,0,0,0]),
  (12, 11, [11,11,11,9,9,0,0,0,0,0,0,0]),
  (12, 11, [11,11,11,10,0,0,0,0,0,0,0,0]),
  (12, 12, [11,11,11,10,9,0,0,0,0,0,0,0])]

def layer6 : List State := []


theorem check0 : checkLayer 3 layer0 layer1 = true := by decide
theorem check1 : checkLayer 4 layer1 layer2 = true := by decide
theorem check2 : checkLayer 5 layer2 layer3 = true := by decide
theorem check3 : checkLayer 6 layer3 layer4 = true := by decide
theorem check4 : checkLayer 7 layer4 layer5 = true := by decide
theorem check5 : checkLayer 8 layer5 layer6 = true := by decide

theorem initial_covers : ∃ s∈layer0, Covers s [] := by
  refine ⟨(0,0,[0,0,0,0,0,0,0,0,0,0,0,0]), by simp [layer0], ?_,?_,?_⟩
  · rfl
  · rfl
  · intro i hi
    interval_cases i <;> decide

/-- No ordered (3,6,3) reflection geometry can support thirteen edges on
each cut. This closes exactly the middle-six profile, unconditionally. -/
theorem middle_six_geometry_impossible {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card=3) (hM : M.card=6) (hR : R.card=3)
    (hE : E.card=13) (hF : F.card=13) : False := by
  obtain ⟨_x,rows,_hx,hgen,hrow,hl,hr,_hreal,hcompat⟩ :=
    actual_middle_six_packet h hL hM hR hE hF
  let A := ([3,4,5,6,7,8] : List Nat).flatMap rows
  have member_all (t : Nat) (ht : t∈([3,4,5,6,7,8] : List Nat))
      (p : Triple) (hp : p∈rows t) : p∈A :=
    List.mem_flatMap.mpr ⟨t,ht,hp⟩
  have cross (t : Nat) (P : List Triple)
      (ht : t∈([3,4,5,6,7,8] : List Nat))
      (hP : ∀ p∈P, p∈A ∧ p.2.1<t) :
      ∀ q∈rows t, ∀ p∈P, p.1<q.1 ∨ p.2.2<q.2.2 := by
    intro q hq p hp
    apply hcompat p (hP p hp).1 q (member_all t ht q hq)
    rw [hrow t q hq]
    exact (hP p hp).2
  have extend (t : Nat) (P : List Triple)
      (ht : t∈([3,4,5,6,7,8] : List Nat))
      (hP : ∀ p∈P, p∈A ∧ p.2.1<t) :
      ∀ p∈P++rows t, p∈A ∧ p.2.1<t+1 := by
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact ⟨(hP p hp).1, by have hh := (hP p hp).2; omega⟩
    · exact ⟨member_all t ht p hp, by rw [hrow t p hp]; omega⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, leftCount_append] at hl
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rightCount_append] at hr
  obtain ⟨l3,r3,v3⟩ := row_bounds 3 (rows 3) (by decide) (by decide) (hgen 3)
  obtain ⟨l4,r4,v4⟩ := row_bounds 4 (rows 4) (by decide) (by decide) (hgen 4)
  obtain ⟨l5,r5,v5⟩ := row_bounds 5 (rows 5) (by decide) (by decide) (hgen 5)
  obtain ⟨l6,r6,v6⟩ := row_bounds 6 (rows 6) (by decide) (by decide) (hgen 6)
  obtain ⟨l7,r7,v7⟩ := row_bounds 7 (rows 7) (by decide) (by decide) (hgen 7)
  obtain ⟨l8,r8,v8⟩ := row_bounds 8 (rows 8) (by decide) (by decide) (hgen 8)
  let P3 : List Triple := []
  have prefix3 : ∀ p∈P3, p∈A ∧ p.2.1<3 := by simp [P3]
  obtain ⟨s0,hs0,hc0⟩ := initial_covers
  change Covers s0 P3 at hc0
  have fit3 : Fits 3 (leftCount P3 + leftCount (rows 3))
      (rightCount P3 + rightCount (rows 3)) := by
    simp only [Fits, P3, leftCount_nil, rightCount_nil, Nat.zero_add]
    omega
  obtain ⟨s1,hs1,hc1⟩ := advance_sound check0 hs0 (hgen 3) hc0
    fit3 v3 (cross 3 P3 (by decide) prefix3)
  let P4 := P3 ++ rows 3
  have prefix4 : ∀ p∈P4, p∈A ∧ p.2.1 < 4 :=
    extend 3 P3 (by decide) prefix3
  change Covers s1 P4 at hc1
  have fit4 : Fits 4 (leftCount P4 + leftCount (rows 4))
      (rightCount P4 + rightCount (rows 4)) := by
    simp only [Fits, P3, P4, leftCount_append,
      rightCount_append, leftCount_nil, rightCount_nil, Nat.zero_add]
    omega
  obtain ⟨s2,hs2,hc2⟩ := advance_sound check1 hs1 (hgen 4) hc1
    fit4 v4 (cross 4 P4 (by decide) prefix4)
  let P5 := P4 ++ rows 4
  have prefix5 : ∀ p∈P5, p∈A ∧ p.2.1 < 5 :=
    extend 4 P4 (by decide) prefix4
  change Covers s2 P5 at hc2
  have fit5 : Fits 5 (leftCount P5 + leftCount (rows 5))
      (rightCount P5 + rightCount (rows 5)) := by
    simp only [Fits, P3, P4, P5, leftCount_append,
      rightCount_append, leftCount_nil, rightCount_nil, Nat.zero_add]
    omega
  obtain ⟨s3,hs3,hc3⟩ := advance_sound check2 hs2 (hgen 5) hc2
    fit5 v5 (cross 5 P5 (by decide) prefix5)
  let P6 := P5 ++ rows 5
  have prefix6 : ∀ p∈P6, p∈A ∧ p.2.1 < 6 :=
    extend 5 P5 (by decide) prefix5
  change Covers s3 P6 at hc3
  have fit6 : Fits 6 (leftCount P6 + leftCount (rows 6))
      (rightCount P6 + rightCount (rows 6)) := by
    simp only [Fits, P3, P4, P5, P6, leftCount_append,
      rightCount_append, leftCount_nil, rightCount_nil, Nat.zero_add]
    omega
  obtain ⟨s4,hs4,hc4⟩ := advance_sound check3 hs3 (hgen 6) hc3
    fit6 v6 (cross 6 P6 (by decide) prefix6)
  let P7 := P6 ++ rows 6
  have prefix7 : ∀ p∈P7, p∈A ∧ p.2.1 < 7 :=
    extend 6 P6 (by decide) prefix6
  change Covers s4 P7 at hc4
  have fit7 : Fits 7 (leftCount P7 + leftCount (rows 7))
      (rightCount P7 + rightCount (rows 7)) := by
    simp only [Fits, P3, P4, P5, P6, P7, leftCount_append,
      rightCount_append, leftCount_nil, rightCount_nil, Nat.zero_add]
    omega
  obtain ⟨s5,hs5,hc5⟩ := advance_sound check4 hs4 (hgen 7) hc4
    fit7 v7 (cross 7 P7 (by decide) prefix7)
  let P8 := P7 ++ rows 7
  have prefix8 : ∀ p∈P8, p∈A ∧ p.2.1 < 8 :=
    extend 7 P7 (by decide) prefix7
  change Covers s5 P8 at hc5
  have fit8 : Fits 8 (leftCount P8 + leftCount (rows 8))
      (rightCount P8 + rightCount (rows 8)) := by
    simp only [Fits, P3, P4, P5, P6, P7, P8, leftCount_append,
      rightCount_append, leftCount_nil, rightCount_nil, Nat.zero_add]
    omega
  obtain ⟨s6,hs6,_hc6⟩ := advance_sound check5 hs5 (hgen 8) hc5
    fit8 v8 (cross 8 P8 (by decide) prefix8)

  simp [layer6] at hs6

/-- The same exclusion on the actual open 3N window and cut construction,
not merely on a relaxation or externally enumerated rank model. -/
theorem middle_six_window_impossible {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=13)
    (hreg : ∀ a∈S, a<N ∨ ¬ N∣k)
    (hL : (Lcut G k N).card=3) (hM : (Mcut G k N).card=6)
    (hR : (Rcut G k N).card=3) : False := by
  exact middle_six_geometry_impossible (actual_geometry h hN hreg) hL hM hR
    ((cut_card h hN hreg _ (Or.inl rfl)).trans hS)
    ((cut_card h hN hreg _ (Or.inr rfl)).trans hS)

#print axioms advance_sound
#print axioms row_bounds
#print axioms check0
#print axioms check1
#print axioms check2
#print axioms check3
#print axioms check4
#print axioms check5
#print axioms middle_six_geometry_impossible
#print axioms middle_six_window_impossible
end Erdos650Twelve.MiddleSixRank

import MiddleSixModel

/-! Prefix domination is the exact state for cross-row compatibility. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace Erdos650Twelve.MiddleSixRank

def front (P : List Triple) (i : ℕ) : ℕ :=
  P.foldr (fun p z => max (if i≤p.1 then p.2.2 else 0) z) 0

def encode (P : List Triple) : List ℕ := (List.range 12).map (front P)

theorem front_append (P Q : List Triple) (i : ℕ) :
    front (P++Q) i = max (front P i) (front Q i) := by
  induction P with
  | nil => simp [front]
  | cons p P ih =>
    simp only [List.cons_append,front,List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

theorem front_lt {P : List Triple} {i z : ℕ} (hz : 0<z) :
    front P i < z ↔ ∀ p∈P, p.1<i ∨ p.2.2<z := by
  induction P with
  | nil => simp [front,hz]
  | cons p P ih =>
    change max (if i≤p.1 then p.2.2 else 0) (front P i) < z ↔ _
    rw [max_lt_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases h : i≤p.1
    · simp [h,not_lt_of_ge h]
    · simp [h,hz,Nat.lt_of_not_ge h]

def atIndex (F : List ℕ) (i : ℕ) : ℕ := F[i]?.getD 0

theorem at_encode {P : List Triple} {i : ℕ} (hi : i<12) :
    atIndex (encode P) i = front P i := by
  simp [atIndex,encode,hi]

def fused (F : List ℕ) (Q : List Triple) : List ℕ :=
  (List.range 12).map fun i => max (atIndex F i) (front Q i)

theorem fused_encode (P Q : List Triple) : fused (encode P) Q = encode (P++Q) := by
  unfold fused encode at *
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  change max (atIndex (encode P) i) (front Q i) = front (P++Q) i
  rw [at_encode hi',front_append]

def accepts (F : List ℕ) (Q : List Triple) : Bool :=
  Q.all fun q => decide (atIndex F q.1<q.2.2)

theorem accepts_iff (P Q : List Triple)
    (hQ : ∀ q∈Q, q.1<12 ∧ 0<q.2.2) :
    accepts (encode P) Q=true ↔ ∀ q∈Q, ∀ p∈P, p.1<q.1 ∨ p.2.2<q.2.2 := by
  rw [accepts,List.all_eq_true]
  constructor
  · intro h q hq
    have hh := of_decide_eq_true (h q hq)
    rw [at_encode (hQ q hq).1] at hh
    exact (front_lt (hQ q hq).2).mp hh
  · intro h q hq
    apply decide_eq_true
    rw [at_encode (hQ q hq).1]
    exact (front_lt (hQ q hq).2).mpr (h q hq)

#print axioms front_append
#print axioms front_lt
#print axioms fused_encode
#print axioms accepts_iff

end Erdos650Twelve.MiddleSixRank

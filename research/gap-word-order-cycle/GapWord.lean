import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650.GapWord

/-- A consecutive-multiple slot, represented by ranks in the sorted
neighborhood, not by the integer coordinates themselves. -/
structure Slot where
  label : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def StrictContains (u v : Slot) : Prop :=
  u.lo ≤ v.lo ∧ v.hi ≤ u.hi ∧ (u.lo < v.lo ∨ v.hi < u.hi)

instance (u v : Slot) : Decidable (StrictContains u v) := by
  unfold StrictContains
  infer_instance

/-- Realization forgets arithmetic divisibility but retains every
consecutive gap equation. Every genuine ordered multiple grid must
satisfy this condition on its slots. -/
def Realizes (slots : List Slot) (coord : Nat → Int) (step : Nat → Int) : Prop :=
  (∀ i j : Nat, i < j → coord i < coord j) ∧
  ∀ s ∈ slots, s.lo < s.hi ∧ coord s.hi - coord s.lo = step s.label

theorem coord_le (coord : Nat → Int)
    (h : ∀ i j : Nat, i < j → coord i < coord j)
    {i j : Nat} (hij : i ≤ j) : coord i ≤ coord j := by
  rcases Nat.eq_or_lt_of_le hij with he | hl
  · rw [he]
    exact Int.le_refl _
  · exact Int.le_of_lt (h i j hl)

theorem strict_contains_step {slots : List Slot} {coord step : Nat → Int}
    (hr : Realizes slots coord step) {u v : Slot}
    (hu : u ∈ slots) (hv : v ∈ slots) (hc : StrictContains u v) :
    step v.label < step u.label := by
  have hl := coord_le coord hr.1 hc.1
  have hh := coord_le coord hr.1 hc.2.1
  have eu := (hr.2 u hu).2
  have ev := (hr.2 v hv).2
  rcases hc.2.2 with h | h
  · have hs := hr.1 u.lo v.lo h
    omega
  · have hs := hr.1 v.hi u.hi h
    omega

/-- Disjoint packed subintervals pay their combined step to the outer
interval. This is stronger than either containment comparison alone. -/
theorem packed_steps {slots : List Slot} {coord step : Nat → Int}
    (hr : Realizes slots coord step) {u v w : Slot}
    (hu : u ∈ slots) (hv : v ∈ slots) (hw : w ∈ slots)
    (hl : u.lo ≤ v.lo) (hm : v.hi ≤ w.lo) (hh : w.hi ≤ u.hi) :
    step v.label + step w.label ≤ step u.label := by
  have h1 := coord_le coord hr.1 hl
  have h2 := coord_le coord hr.1 hm
  have h3 := coord_le coord hr.1 hh
  have eu := (hr.2 u hu).2
  have ev := (hr.2 v hv).2
  have ew := (hr.2 w hw).2
  omega

theorem packed_high_steps_impossible {slots : List Slot}
    {coord step : Nat → Int} (hr : Realizes slots coord step)
    {u v w : Slot} (hu : u ∈ slots) (hv : v ∈ slots) (hw : w ∈ slots)
    (hl : u.lo ≤ v.lo) (hm : v.hi ≤ w.lo) (hh : w.hi ≤ u.hi)
    (N : Int) (hcap : step u.label ≤ N)
    (hvbig : N < 2 * step v.label) (hwbig : N < 2 * step w.label) : False := by
  have h := packed_steps hr hu hv hw hl hm hh
  omega

/-- An edge a→b certifies that step a strictly exceeds step b. -/
def Edge (slots : List Slot) (a b : Nat) : Prop :=
  ∃ u ∈ slots, ∃ v ∈ slots,
    u.label = a ∧ v.label = b ∧ StrictContains u v

def edgeCheck (slots : List Slot) (a b : Nat) : Bool :=
  slots.any fun u => slots.any fun v =>
    decide (u.label = a ∧ v.label = b ∧ StrictContains u v)

theorem edgeCheck_iff (slots : List Slot) (a b : Nat) :
    edgeCheck slots a b = true ↔ Edge slots a b := by
  unfold edgeCheck Edge
  simp only [List.any_eq_true, decide_eq_true_eq]

theorem edge_step_lt {slots : List Slot} {coord step : Nat → Int}
    (hr : Realizes slots coord step) {a b : Nat} (he : Edge slots a b) :
    step b < step a := by
  obtain ⟨u, hu, v, hv, hua, hvb, hc⟩ := he
  simpa only [hua, hvb] using strict_contains_step hr hu hv hc

/-- A nonempty descending chain, including certificates longer than two. -/
inductive Descends (slots : List Slot) : Nat → Nat → Prop
  | edge {a b : Nat} : Edge slots a b → Descends slots a b
  | join {a b c : Nat} :
      Descends slots a b → Descends slots b c → Descends slots a c

theorem descends_step_lt {slots : List Slot} {coord step : Nat → Int}
    (hr : Realizes slots coord step) {a b : Nat}
    (h : Descends slots a b) : step b < step a := by
  induction h with
  | edge he => exact edge_step_lt hr he
  | join _ _ ih1 ih2 => omega

/-- Verify a walk from start to finish, through the listed intermediates.
The empty intermediate list still requires one actual edge. -/
def walkCheck (slots : List Slot) (start finish : Nat) : List Nat → Bool
  | [] => edgeCheck slots start finish
  | b :: bs => edgeCheck slots start b && walkCheck slots b finish bs

theorem walkCheck_sound (slots : List Slot) (finish : Nat)
    (via : List Nat) (start : Nat)
    (h : walkCheck slots start finish via = true) :
    Descends slots start finish := by
  induction via generalizing start with
  | nil =>
    exact Descends.edge ((edgeCheck_iff slots start finish).mp h)
  | cons b bs ih =>
    change (edgeCheck slots start b && walkCheck slots b finish bs) = true at h
    obtain ⟨he, ht⟩ := Bool.and_eq_true_iff.mp h
    exact Descends.join (Descends.edge ((edgeCheck_iff slots start b).mp he)) (ih b ht)

/-- A concrete closed walk is a coordinate-free nonrealizability certificate. -/
theorem cycle_impossible (slots : List Slot) (start : Nat) (via : List Nat)
    (h : walkCheck slots start start via = true) :
    ¬ ∃ coord step : Nat → Int, Realizes slots coord step := by
  intro ⟨coord, step, hr⟩
  have hc := descends_step_lt hr (walkCheck_sound slots start via start h)
  omega

/-- Three rows, with no common slot and no reciprocal containment edge:
A=(0,1,4), B=(1,3,6), C=(0,2,5,6). -/
def threeCycle : List Slot :=
  [⟨0,0,1⟩, ⟨0,1,4⟩, ⟨1,1,3⟩, ⟨1,3,6⟩,
   ⟨2,0,2⟩, ⟨2,2,5⟩, ⟨2,5,6⟩]

theorem three_cycle_checked : walkCheck threeCycle 0 0 [1,2] = true := by decide

theorem reverse_edges_absent :
    edgeCheck threeCycle 1 0 = false ∧ edgeCheck threeCycle 2 1 = false ∧
    edgeCheck threeCycle 0 2 = false := by decide

theorem three_cycle_impossible :
    ¬ ∃ coord step : Nat → Int, Realizes threeCycle coord step :=
  cycle_impossible threeCycle 0 [1,2] three_cycle_checked

/-- Positive control: a single directed edge is not an obstruction. -/
def positiveSlots : List Slot :=
  [⟨0,0,2⟩,⟨0,2,4⟩,⟨1,0,1⟩,⟨1,1,2⟩]

example : edgeCheck positiveSlots 0 1 = true ∧
    edgeCheck positiveSlots 1 0 = false := by decide

example : Realizes positiveSlots (fun i => Int.ofNat i)
    (fun a => if a = 0 then 2 else 1) := by
  constructor
  · intro i j h
    change (i : Int) < (j : Int)
    omega
  · intro s h
    simp [positiveSlots] at h
    rcases h with h | h | h | h <;> subst s <;> decide

/-- Boundary: allowing adjacent packed intervals to share an endpoint
gives equality, not a strict inequality. -/
example : (2 : Int) + 2 = 4 := by decide

#print axioms strict_contains_step
#print axioms packed_steps
#print axioms packed_high_steps_impossible
#print axioms edgeCheck_iff
#print axioms edge_step_lt
#print axioms descends_step_lt
#print axioms walkCheck_sound
#print axioms cycle_impossible
#print axioms three_cycle_checked
#print axioms reverse_edges_absent
#print axioms three_cycle_impossible

end Erdos650.GapWord

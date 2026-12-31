import Mathlib.Data.Finset.Card

/-! A graph-only bound for the Hall-profile search. This does not transport
arithmetic witnesses. The checker takes the compatibility relation as input;
the caller must obtain that relation from the validated vertex table. -/

namespace KernelTree.Domination

def Fits (C : α → α → Bool) (R S : Finset α) : Prop :=
  S ⊆ R ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = true

variable [DecidableEq α]

/-- Retain `v` and delete `u` if they conflict and all other live vertices
compatible with `u` are compatible with `v`. -/
def stepOK (C : α → α → Bool) (R : Finset α) (u v : α) : Bool :=
  ((((decide (u ∈ R) && decide (v ∈ R)) && decide (u ≠ v)) && !C u v) &&
    decide (R.filter (fun w => w ≠ u ∧ C u w = true ∧ C v w = false) = ∅))

theorem replace (C : α → α → Bool) (hsym : ∀ a b, C a b = C b a)
    {R S : Finset α} {u v : α} (hS : Fits C R S)
    (hv : v ∈ R) (hvu : v ≠ u) (hbad : C u v = false)
    (hdom : ∀ w ∈ R, w ≠ u → C u w = true → C v w = true) :
    ∃ T, Fits C (R.erase u) T ∧ T.card = S.card := by
  rcases hS with ⟨hsub, hpair⟩
  by_cases hu : u ∈ S
  · have hvS : v ∉ S := by
      intro h
      have ha := hpair u hu v h (Ne.symm hvu)
      rw [hbad] at ha
      contradiction
    have hve : v ∉ S.erase u := fun h => hvS (Finset.mem_of_mem_erase h)
    refine ⟨insert v (S.erase u), ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      rw [Finset.mem_insert] at ha
      rw [Finset.mem_erase]
      rcases ha with rfl | ha
      · exact ⟨hvu, hv⟩
      · exact ⟨(Finset.mem_erase.mp ha).1, hsub (Finset.mem_of_mem_erase ha)⟩
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with hb | hb
        · exact (hab hb.symm).elim
        · obtain ⟨hbu, hbS⟩ := Finset.mem_erase.mp hb
          exact hdom b (hsub hbS) hbu (hpair u hu b hbS (Ne.symm hbu))
      · obtain ⟨hau, haS⟩ := Finset.mem_erase.mp ha
        rcases hb with rfl | hb
        · rw [hsym]
          exact hdom a (hsub haS) hau (hpair u hu a haS (Ne.symm hau))
        · exact hpair a haS b (Finset.mem_of_mem_erase hb) hab
    · rw [Finset.card_insert_of_notMem hve, Finset.card_erase_add_one hu]
  · refine ⟨S, ⟨?_, hpair⟩, rfl⟩
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun e => hu (by simpa only [e] using ha), hsub ha⟩

theorem stepOK_sound (C : α → α → Bool) (hsym : ∀ a b, C a b = C b a)
    {R S : Finset α} {u v : α} (h : stepOK C R u v = true) (hS : Fits C R S) :
    ∃ T, Fits C (R.erase u) T ∧ T.card = S.card := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨_, hv⟩, huv⟩, hc⟩, hw⟩
  have hbad : C u v = false := by
    cases hval : C u v <;> simp_all
  apply replace C hsym hS hv (Ne.symm huv) hbad
  intro w hm hwu hcw
  cases he : C v w with
  | false =>
    exfalso
    have hin : w ∈ R.filter (fun x => x ≠ u ∧ C u x = true ∧ C v x = false) :=
      Finset.mem_filter.mpr ⟨hm, hwu, hcw, he⟩
    rw [hw] at hin
    exact Finset.notMem_empty w hin
  | true => rfl

/-- The script supplies hints only. A failed hint rejects the whole certificate. -/
def shrink (C : α → α → Bool) (R : Finset α) : List (α × α) → Option (Finset α)
  | [] => some R
  | (u, v) :: rest =>
    if stepOK C R u v then shrink C (R.erase u) rest else none

theorem shrink_sound (C : α → α → Bool) (hsym : ∀ a b, C a b = C b a)
    (hints : List (α × α)) {R R' S : Finset α}
    (hr : shrink C R hints = some R') (hS : Fits C R S) :
    ∃ T, Fits C R' T ∧ T.card = S.card := by
  induction hints generalizing R S with
  | nil =>
    have hRR' : R = R' := Option.some.inj hr
    exact ⟨S, hRR' ▸ hS, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    by_cases h : stepOK C R u v = true
    · have hr' : shrink C (R.erase u) rest = some R' := by simpa [shrink, h] using hr
      obtain ⟨U, hU, hcard⟩ := stepOK_sound C hsym h hS
      obtain ⟨T, hT, hcard'⟩ := ih hr' hU
      exact ⟨T, hT, hcard'.trans hcard⟩
    · simp [shrink, h] at hr

theorem bound_of_shrink (C : α → α → Bool) (hsym : ∀ a b, C a b = C b a)
    (hints : List (α × α)) {R R' S : Finset α} {k : Nat}
    (hr : shrink C R hints = some R') (hS : Fits C R S)
    (hb : ∀ T, Fits C R' T → T.card ≤ k) : S.card ≤ k := by
  obtain ⟨T, hT, heq⟩ := shrink_sound C hsym hints hr hS
  rw [← heq]
  exact hb T hT

private def pathCompat (a b : Nat) : Bool :=
  (a == 0 && b == 2) || (a == 2 && b == 0)

example : shrink pathCompat ({0, 1, 2} : Finset Nat) [(1, 0)] = some {0, 2} := by decide
example : shrink pathCompat ({0, 1, 2} : Finset Nat) [(0, 1)] = none := by decide
example : shrink pathCompat ({0, 2} : Finset Nat) [(2, 0)] = none := by decide
example : shrink pathCompat ({0, 1, 2} : Finset Nat) [(1, 0), (2, 1)] = none := by decide

#print axioms shrink_sound
#print axioms bound_of_shrink

/-- A checked domination chain followed by a small residual pool
excludes every compatible selection above the residual cardinality. -/
theorem bound_of_residual_card (C : α → α → Bool)
    (hsym : ∀ a b, C a b = C b a)
    (hints : List (α × α)) {R R' S : Finset α}
    (hr : shrink C R hints = some R') (hS : Fits C R S) :
    S.card ≤ R'.card := by
  apply bound_of_shrink C hsym hints hr hS
  intro T hT
  exact Finset.card_le_card hT.1

#print axioms bound_of_residual_card

end KernelTree.Domination

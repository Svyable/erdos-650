import Std
set_option warningAsError true
set_option autoImplicit false

namespace Erdos650NineHit

def canonPair (x y : Nat) : Nat × Nat := (min x y, max x y)

theorem canonPair_swap (x y : Nat) : canonPair x y = canonPair y x := by
  simp [canonPair, Nat.min_comm, Nat.max_comm]

def unorderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (canonPair x) ++ unorderedPairs xs

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => n + triangular n

theorem unorderedPairs_length (xs : List Nat) :
    (unorderedPairs xs).length = triangular xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [unorderedPairs, triangular, ih]

theorem mem_unorderedPairs {xs : List Nat} {x y : Nat}
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    canonPair x y ∈ unorderedPairs xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [unorderedPairs, List.mem_append]
    rcases List.mem_cons.mp hx with he | hxTail
    · subst a
      have hy' := (List.mem_cons.mp hy).resolve_left hne.symm
      exact Or.inl (List.mem_map.mpr ⟨y, hy', rfl⟩)
    · rcases List.mem_cons.mp hy with he | hyTail
      · subst a
        exact Or.inl (List.mem_map.mpr ⟨x, hxTail, canonPair_swap _ _⟩)
      · exact Or.inr (ih hxTail hyTail)

def crossEdges (ok : Nat → Nat → Bool) (fixed free : List Nat) : List (Nat × Nat) :=
  free.flatMap (fun y => (fixed.filter (fun x => ok x y)).map (fun x => canonPair x y))

theorem mem_crossEdges {ok : Nat → Nat → Bool} {fixed free : List Nat} {x y : Nat}
    (hx : x ∈ fixed) (hy : y ∈ free) (hxy : ok x y = true) :
    canonPair x y ∈ crossEdges ok fixed free :=
  List.mem_flatMap.mpr ⟨y, hy, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx,hxy⟩, rfl⟩⟩

theorem crossEdges_cap {ok : Nat → Nat → Bool} {fixed free : List Nat} {cap : Nat}
    (hcap : ∀ y ∈ free, (fixed.filter (fun x => ok x y)).length ≤ cap) :
    (crossEdges ok fixed free).length ≤ cap * free.length := by
  induction free with
  | nil => simp [crossEdges]
  | cons y ys ih =>
    have head := hcap y (by simp)
    have tail := ih (fun z hz => hcap z (by simp [hz]))
    simp [crossEdges, Nat.mul_succ] at *
    omega

private theorem badFilter_cap {ok : Nat → Nat → Bool} {fixed : List Nat} {y : Nat}
    (hbad : ∃ x ∈ fixed, ok x y = false) :
    (fixed.filter (fun x => ok x y)).length ≤ fixed.length - 1 := by
  apply Nat.le_sub_one_of_lt
  apply List.length_filter_lt_length_iff_exists.mpr
  obtain ⟨x, hx, hy⟩ := hbad
  exact ⟨x, hx, by simp [hy]⟩

/-- Take any duplicate-free list of selected charged edges. Fixed-fixed
edges are absent; good-good edges are absent; and every bad free vertex
misses a fixed neighbor. A finite explicit cover counts the charges. -/
theorem selected_charge_graph_cap {ok : Nat → Nat → Bool} {fixed good bad : List Nat}
    {charges : List (Nat × Nat)} (hnod : charges.Nodup)
    (hbad : ∀ y ∈ bad, ∃ x ∈ fixed, ok x y = false)
    (hc : ∀ e ∈ charges,
      (∃ x ∈ fixed, ∃ y ∈ good ++ bad, ok x y = true ∧ e = canonPair x y) ∨
      (∃ x ∈ good, ∃ y ∈ bad, e = canonPair x y) ∨
      (∃ x ∈ bad, ∃ y ∈ bad, x ≠ y ∧ e = canonPair x y)) :
    charges.length ≤ fixed.length * good.length + (fixed.length - 1) * bad.length +
      good.length * bad.length + triangular bad.length := by
  let all := crossEdges ok fixed good ++ crossEdges ok fixed bad ++
    crossEdges (fun _ _ => true) good bad ++ unorderedPairs bad
  have hsub : charges ⊆ all := by
    intro e he
    simp only [all, List.mem_append]
    rcases hc e he with ⟨x,hx,y,hy,hxy,rfl⟩ | ⟨x,hx,y,hy,rfl⟩ | ⟨x,hx,y,hy,hne,rfl⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact Or.inl (Or.inl (Or.inl (mem_crossEdges hx hy hxy)))
      · exact Or.inl (Or.inl (Or.inr (mem_crossEdges hx hy hxy)))
    · exact Or.inl (Or.inr (mem_crossEdges hx hy rfl))
    · exact Or.inr (mem_unorderedPairs hx hy hne)
  have ha := hnod.length_le_of_subset hsub
  have hfg : (crossEdges ok fixed good).length ≤ fixed.length * good.length :=
    crossEdges_cap (fun y _ => List.length_filter_le (fun x => ok x y) fixed)
  have hfb : (crossEdges ok fixed bad).length ≤ (fixed.length-1) * bad.length :=
    crossEdges_cap (fun y hy => badFilter_cap (hbad y hy))
  have hgb : (crossEdges (fun _ _ => true) good bad).length ≤ good.length * bad.length :=
    crossEdges_cap (fun _ _ => List.length_filter_le _ good)
  simp only [all, List.length_append, unorderedPairs_length] at ha
  omega

/-- The same explicit cover, without classifying good/bad, charges no
edge with both endpoints fixed. -/
theorem fixed_charge_graph_cap {fixed free : List Nat} {charges : List (Nat × Nat)}
    (hnod : charges.Nodup)
    (hc : ∀ e ∈ charges,
      (∃ x ∈ fixed, ∃ y ∈ free, e = canonPair x y) ∨
      (∃ x ∈ free, ∃ y ∈ free, x ≠ y ∧ e = canonPair x y)) :
    charges.length ≤ fixed.length * free.length + triangular free.length := by
  let all := crossEdges (fun _ _ => true) fixed free ++ unorderedPairs free
  have hsub : charges ⊆ all := by
    intro e he
    simp only [all, List.mem_append]
    rcases hc e he with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, hne, rfl⟩
    · exact Or.inl (mem_crossEdges hx hy rfl)
    · exact Or.inr (mem_unorderedPairs hx hy hne)
  have ha := hnod.length_le_of_subset hsub
  have hc' : (crossEdges (fun _ _ => true) fixed free).length ≤ fixed.length * free.length :=
    crossEdges_cap (fun _ _ => List.length_filter_le _ fixed)
  simp only [all, List.length_append, unorderedPairs_length] at ha
  omega

#print axioms selected_charge_graph_cap
#print axioms fixed_charge_graph_cap


def fullyAdjacent (ok : Nat → Nat → Bool) (fixed : List Nat) (y : Nat) : Bool :=
  fixed.all (fun x => ok x y)

def goodFree (ok : Nat → Nat → Bool) (fixed free : List Nat) : List Nat :=
  free.filter (fullyAdjacent ok fixed)

def badFree (ok : Nat → Nat → Bool) (fixed free : List Nat) : List Nat :=
  free.filter (fun y => !(fullyAdjacent ok fixed y))

theorem good_bad_partition (ok : Nat → Nat → Bool) (fixed free : List Nat) :
    (goodFree ok fixed free).length + (badFree ok fixed free).length = free.length := by
  induction free with
  | nil => rfl
  | cons y ys ih =>
    cases h : fullyAdjacent ok fixed y <;>
      simp [goodFree, badFree, h] at * <;> omega

/-- Cardinal transfer with the good/bad partition built from the selected
edge compatibility relation. No separately supplied count for missing
cross-edges is needed. -/
theorem selected_partition_charge_graph_cap {ok : Nat → Nat → Bool}
    {fixed free : List Nat} {charges : List (Nat × Nat)} (hnod : charges.Nodup)
    (hc : ∀ e ∈ charges,
      (∃ x ∈ fixed, ∃ y ∈ free, ok x y = true ∧ e = canonPair x y) ∨
      (∃ x ∈ free, ∃ y ∈ free, x ≠ y ∧
        ¬(fullyAdjacent ok fixed x = true ∧ fullyAdjacent ok fixed y = true) ∧
        e = canonPair x y)) :
    charges.length ≤ fixed.length * (goodFree ok fixed free).length +
      (fixed.length - 1) * (badFree ok fixed free).length +
      (goodFree ok fixed free).length * (badFree ok fixed free).length +
      triangular (badFree ok fixed free).length := by
  apply selected_charge_graph_cap hnod
  · intro y hy
    have hb := (List.mem_filter.mp hy).2
    have hN : ¬ fullyAdjacent ok fixed y = true := by
      intro h
      simp [h] at hb
    apply Classical.byContradiction
    intro h
    apply hN
    apply List.all_eq_true.mpr
    intro x hx
    cases hxy : ok x y
    · exact (h ⟨x,hx,hxy⟩).elim
    · rfl
  · intro e he
    rcases hc e he with ⟨x,hx,y,hy,hxy,rfl⟩ | ⟨x,hx,y,hy,hne,hn,rfl⟩
    · refine Or.inl ⟨x,hx,y,?_,hxy,rfl⟩
      apply List.mem_append.mpr
      cases h : fullyAdjacent ok fixed y
      · exact Or.inr (List.mem_filter.mpr ⟨hy, by simp [h]⟩)
      · exact Or.inl (List.mem_filter.mpr ⟨hy,h⟩)
    · cases hX : fullyAdjacent ok fixed x <;> cases hY : fullyAdjacent ok fixed y
      · exact Or.inr (Or.inr
          ⟨x, List.mem_filter.mpr ⟨hx, by simp [hX]⟩,
           y, List.mem_filter.mpr ⟨hy, by simp [hY]⟩, hne, rfl⟩)
      · exact Or.inr (Or.inl
          ⟨y,List.mem_filter.mpr ⟨hy,hY⟩,x,List.mem_filter.mpr ⟨hx,by simp [hX]⟩,
           canonPair_swap _ _⟩)
      · exact Or.inr (Or.inl
          ⟨x,List.mem_filter.mpr ⟨hx,hX⟩,y,List.mem_filter.mpr ⟨hy,by simp [hY]⟩,rfl⟩)
      · exact (hn ⟨hX,hY⟩).elim

theorem three_fixed_arithmetic {q good bad : Nat} (hcard : good + bad = 3)
    (h : q ≤ 3*good + 2*bad + good*bad + triangular bad) :
    q ≤ 10 := by
  have hsmall : bad = 0 ∨ bad = 1 ∨ bad = 2 ∨ bad = 3 := by omega
  rcases hsmall with rfl | rfl | rfl | rfl <;> simp [triangular] at h <;> omega

theorem two_fixed_arithmetic {q good bad : Nat} (hcard : good + bad = 4)
    (h : q ≤ 2*good + bad + good*bad + triangular bad) :
    q ≤ 11 := by
  have hsmall : bad = 0 ∨ bad = 1 ∨ bad = 2 ∨ bad = 3 ∨ bad = 4 := by omega
  rcases hsmall with rfl | rfl | rfl | rfl | rfl <;> simp [triangular] at h <;> omega

#print axioms good_bad_partition
#print axioms selected_partition_charge_graph_cap
#print axioms three_fixed_arithmetic
#print axioms two_fixed_arithmetic

end Erdos650NineHit

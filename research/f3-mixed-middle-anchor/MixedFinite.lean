/-!
Finite residual certificate for the mixed-middle anchor sieve.

For `q` labels, band profile `(l,m,r)` with `l+m+r=q-1`, and `s ≥ 1`
mixed-middle labels, `mixedCandidates q` lists the tuples `(l,m,r,s)`
not excluded by the three necessary conditions proved in
`MixedAnchor.lean`:

* the unique-middle subfamily (`q-s` labels) satisfies the collision
  sieve and pair capacities on `(l,m,r)`;
* the left-anchor grid (`q` cells) satisfies them on `(l,m,r+sp)` for
  some `1 ≤ sp ≤ min s m` (distinct second middle marks);
* the right-anchor grid satisfies them on `(l+spp,m,r)` for some
  `1 ≤ spp ≤ min s m` (distinct penultimate middle marks).

Only sieve parameters `t ≤ q` are checked; those are necessary
conditions, so exclusion by this finite list is sound.  No coordinate,
origin, or scale bound is involved: `l,m,r,s` are cardinalities.
-/
namespace Erdos650PureThree

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option warningAsError true

/-- Pair capacities plus collision sieve at parameters `t ≤ q`. -/
def sieveOK (q l m r : Nat) : Bool :=
  decide (q ≤ l * r ∧ q ≤ l * m ∧ q ≤ m * r) &&
    (List.range (q + 1)).all (fun t =>
      decide (2 * t * q ≤ min l r * (l * r - q) + m * t * (t + 1)))

/-- Residual `(l,m,r,s)` tuples for the mixed-middle anchor sieve. -/
def mixedCandidates (q : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range q).flatMap fun l =>
    (List.range q).flatMap fun m =>
      (List.range (q + 1)).filterMap fun s =>
        let r := q - 1 - l - m
        if 1 ≤ l ∧ 1 ≤ m ∧ 1 ≤ r ∧ 1 ≤ s ∧
            sieveOK (q - s) l m r = true ∧
            ((List.range (min s m + 1)).any fun sp =>
              decide (1 ≤ sp) && sieveOK q l m (r + sp)) = true ∧
            ((List.range (min s m + 1)).any fun spp =>
              decide (1 ≤ spp) && sieveOK q (l + spp) m r) = true
        then some (l, m, r, s) else none

/-- Histogram alone is dead: the anchor sieve still leaves 138 residual
tuples at `q=14`, 234 at `q=15`, and 311 at `q=16`. -/
theorem mixedCandidates_lengths :
    (mixedCandidates 14).length = 138 ∧
    (mixedCandidates 15).length = 234 ∧
    (mixedCandidates 16).length = 311 := by decide +kernel

/-- Exactly one mixed label at `q=14` forces the dense `(5,3,5)`
profile (closed for actual windows by the packet argument of PR #42;
that closure is not composed here). -/
theorem mixedCandidates14_s1 :
    (mixedCandidates 14).filter (fun x => x.2.2.2 == 1) =
      [(5, 3, 5, 1)] := by decide +kernel

theorem mixedCandidates14_s2 :
    (mixedCandidates 14).filter (fun x => x.2.2.2 == 2) =
      [(4, 4, 5, 2), (5, 3, 5, 2), (5, 4, 4, 2)] := by decide +kernel

theorem mixedCandidates15_s1 :
    (mixedCandidates 15).filter (fun x => x.2.2.2 == 1) =
      [(4, 4, 6, 1), (5, 3, 6, 1), (5, 4, 5, 1), (6, 3, 5, 1),
        (6, 4, 4, 1)] := by decide +kernel

theorem mixedCandidates16_s1 :
    (mixedCandidates 16).filter (fun x => x.2.2.2 == 1) =
      [(4, 4, 7, 1), (4, 5, 6, 1), (5, 4, 6, 1), (5, 5, 5, 1),
        (6, 3, 6, 1), (6, 4, 5, 1), (6, 5, 4, 1), (7, 4, 4, 1)] := by
  decide +kernel

/-- Membership in the finite list from the three sieve packages.
This is the bridge used by the actual-window adapter. -/
theorem mem_mixedCandidates {q l m r s sp spp : Nat}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (hsq : s ≤ q)
    (hsum : l + m + r = q - 1)
    (hsp : 1 ≤ sp ∧ sp ≤ s ∧ sp ≤ m)
    (hspp : 1 ≤ spp ∧ spp ≤ s ∧ spp ≤ m)
    (hUcap : q - s ≤ l * r ∧ q - s ≤ l * m ∧ q - s ≤ m * r)
    (hUsieve : ∀ t : Nat,
      2 * t * (q - s) ≤ min l r * (l * r - (q - s)) + m * t * (t + 1))
    (hLcap : q ≤ l * (r + sp) ∧ q ≤ l * m ∧ q ≤ m * (r + sp))
    (hLsieve : ∀ t : Nat,
      2 * t * q ≤ min l (r + sp) * (l * (r + sp) - q) + m * t * (t + 1))
    (hRcap : q ≤ (l + spp) * r ∧ q ≤ (l + spp) * m ∧ q ≤ m * r)
    (hRsieve : ∀ t : Nat,
      2 * t * q ≤ min (l + spp) r * ((l + spp) * r - q) + m * t * (t + 1)) :
    (l, m, r, s) ∈ mixedCandidates q := by
  have hq : l < q ∧ m < q ∧ s < q + 1 := by omega
  have hr' : q - 1 - l - m = r := by omega
  have hsieve : ∀ {q' l' m' r' : Nat},
      q' ≤ l' * r' ∧ q' ≤ l' * m' ∧ q' ≤ m' * r' →
      (∀ t : Nat, 2 * t * q' ≤ min l' r' * (l' * r' - q') + m' * t * (t + 1)) →
      sieveOK q' l' m' r' = true := by
    intro q' l' m' r' hcap hsiv
    unfold sieveOK
    rw [Bool.and_eq_true]
    constructor
    · exact decide_eq_true hcap
    · rw [List.all_eq_true]
      intro t _
      exact decide_eq_true (hsiv t)
  unfold mixedCandidates
  apply List.mem_flatMap.mpr
  refine ⟨l, List.mem_range.mpr hq.1, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨m, List.mem_range.mpr hq.2.1, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨s, List.mem_range.mpr hq.2.2, ?_⟩
  rw [hr']
  rw [if_pos]
  refine ⟨hl, hm, hr, hs, hsieve hUcap hUsieve, ?_, ?_⟩
  · rw [List.any_eq_true]
    exact ⟨sp, List.mem_range.mpr (by omega),
      by rw [Bool.and_eq_true]; exact ⟨decide_eq_true hsp.1, hsieve hLcap hLsieve⟩⟩
  · rw [List.any_eq_true]
    exact ⟨spp, List.mem_range.mpr (by omega),
      by rw [Bool.and_eq_true]; exact ⟨decide_eq_true hspp.1, hsieve hRcap hRsieve⟩⟩

/-- Profile forced by exactly one mixed label at `q=14`. -/
theorem profile_of_mem14_s1 {l m r : Nat}
    (h : (l, m, r, 1) ∈ mixedCandidates 14) : (l, m, r) = (5, 3, 5) := by
  have hf : (l, m, r, 1) ∈
      (mixedCandidates 14).filter (fun x => x.2.2.2 == 1) := by
    rw [List.mem_filter]
    exact ⟨h, rfl⟩
  rw [mixedCandidates14_s1] at hf
  simp only [List.mem_singleton] at hf
  have := congrArg (fun x : Nat × Nat × Nat × Nat => (x.1, x.2.1, x.2.2.1)) hf
  exact this

theorem profile_of_mem15_s1 {l m r : Nat}
    (h : (l, m, r, 1) ∈ mixedCandidates 15) :
    (l, m, r) = (4, 4, 6) ∨ (l, m, r) = (5, 3, 6) ∨ (l, m, r) = (5, 4, 5) ∨
      (l, m, r) = (6, 3, 5) ∨ (l, m, r) = (6, 4, 4) := by
  have hf : (l, m, r, 1) ∈
      (mixedCandidates 15).filter (fun x => x.2.2.2 == 1) := by
    rw [List.mem_filter]
    exact ⟨h, rfl⟩
  rw [mixedCandidates15_s1] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h1 | h1 | h1 | h1 | h1 <;>
    · have := congrArg (fun x : Nat × Nat × Nat × Nat => (x.1, x.2.1, x.2.2.1)) h1
      rw [this]
      decide

theorem profile_of_mem16_s1 {l m r : Nat}
    (h : (l, m, r, 1) ∈ mixedCandidates 16) :
    (l, m, r) = (4, 4, 7) ∨ (l, m, r) = (4, 5, 6) ∨ (l, m, r) = (5, 4, 6) ∨
      (l, m, r) = (5, 5, 5) ∨ (l, m, r) = (6, 3, 6) ∨ (l, m, r) = (6, 4, 5) ∨
      (l, m, r) = (6, 5, 4) ∨ (l, m, r) = (7, 4, 4) := by
  have hf : (l, m, r, 1) ∈
      (mixedCandidates 16).filter (fun x => x.2.2.2 == 1) := by
    rw [List.mem_filter]
    exact ⟨h, rfl⟩
  rw [mixedCandidates16_s1] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    · have := congrArg (fun x : Nat × Nat × Nat × Nat => (x.1, x.2.1, x.2.2.1)) h1
      rw [this]
      decide

#print axioms mixedCandidates_lengths
#print axioms mixedCandidates14_s1
#print axioms mixedCandidates14_s2
#print axioms mixedCandidates15_s1
#print axioms mixedCandidates16_s1
#print axioms mem_mixedCandidates
#print axioms profile_of_mem14_s1
#print axioms profile_of_mem15_s1
#print axioms profile_of_mem16_s1

end Erdos650PureThree

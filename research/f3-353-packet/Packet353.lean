/-! Erdős #650 aligned (3,5,3) fourteen-label residual: abstract packet core.
    Core-only (no Mathlib). Proved here: the order forcing and the
    successor/predecessor offset bounds that any packet must satisfy.
    NOT proved: packet impossibility (open; see README.md). -/
set_option autoImplicit false
set_option warningAsError true

namespace Packet353

/-- Order forcing: if at most 2 of the 15 L×M pairs are non-positive
    (m ≥ l), then m₃ < l₁.  (Otherwise (l₁,m₃),(l₁,m₄),(l₁,m₅) are three
    non-positive pairs.)  Stated as the contrapositive counting step:
    m₃ ≥ l₁ forces three distinct non-positive pairs. -/
theorem three_nonpos_of_m3_ge_l1 {l1 m3 m4 m5 : Int}
    (h34 : m3 < m4) (h45 : m4 < m5) (h : l1 ≤ m3) :
    l1 ≤ m3 ∧ l1 ≤ m4 ∧ l1 ≤ m5 := ⟨h, by omega, by omega⟩

/-- Successor bound: an E edge (l,m) with successor landing in
    M ∪ R ∪ {boundary} (offset form: 2m-l = 0, or 2m-l ∈ R, or
    W+2m-l ∈ M with M offsets < W) satisfies 2m - l ≤ r₃. -/
theorem succ_le_r3 {W l m r3 t : Int} (hr3 : 0 < r3)
    (h : 2 * m - l = 0 ∨ 2 * m - l ≤ r3 ∨ (W + 2 * m - l < W ∧ W + 2 * m - l = t)) :
    2 * m - l ≤ r3 := by
  rcases h with h | h | ⟨h, -⟩ <;> omega

/-- Predecessor bound: an F edge (m,r) with predecessor landing in
    L ∪ M ∪ {boundary} (offset form: 2m-r = W, or 2m-r ∈ L so ≥ l₁,
    or 2m-r-W ∈ M so 2m-r > W > l₁) satisfies l₁ ≤ 2m - r. -/
theorem l1_le_pred {W l1 m r t : Int} (hl1 : l1 < W)
    (h : 2 * m - r = W ∨ l1 ≤ 2 * m - r ∨ (W < 2 * m - r ∧ 2 * m - r - W = t)) :
    l1 ≤ 2 * m - r := by
  rcases h with h | h | ⟨h, -⟩ <;> omega

/-- Degree patterns: L-degrees in E sum to 13, each ≤ 5, sorted
    descending d₁ ≥ d₂ ≥ d₃, force (5,5,3) or (5,4,4). -/
theorem degree_patterns {d1 d2 d3 : Int}
    (hsum : d1 + d2 + d3 = 13) (h1 : d1 ≤ 5) (h2 : d2 ≤ 5) (h3 : d3 ≤ 5)
    (o1 : d2 ≤ d1) (o2 : d3 ≤ d2) (nn : 0 ≤ d3) :
    (d1 = 5 ∧ d2 = 5 ∧ d3 = 3) ∨ (d1 = 5 ∧ d2 = 4 ∧ d3 = 4) := by omega

/-- M-degrees in E (or F) sum to 13 over 5 vertices, each ≤ 3, sorted
    descending, force (3,3,3,3,1) or (3,3,3,2,2); in particular every
    middle mark has degree ≥ 1 on each side. -/
theorem middle_degree_patterns {d1 d2 d3 d4 d5 : Int}
    (hsum : d1 + d2 + d3 + d4 + d5 = 13)
    (h1 : d1 ≤ 3) (h2 : d2 ≤ 3) (h3 : d3 ≤ 3) (h4 : d4 ≤ 3) (h5 : d5 ≤ 3)
    (o1 : d2 ≤ d1) (o2 : d3 ≤ d2) (o3 : d4 ≤ d3) (o4 : d5 ≤ d4)
    (nn : 0 ≤ d5) :
    (d1 = 3 ∧ d2 = 3 ∧ d3 = 3 ∧ d4 = 3 ∧ d5 = 1) ∨
    (d1 = 3 ∧ d2 = 3 ∧ d3 = 3 ∧ d4 = 2 ∧ d5 = 2) := by omega

#print axioms three_nonpos_of_m3_ge_l1
#print axioms succ_le_r3
#print axioms l1_le_pred
#print axioms degree_patterns
#print axioms middle_degree_patterns

end Packet353

import F3Book.MiddleBand

/-!
# Difference classes: sixteen one-hit steps are never deficient

Companion to `FIBER-GRAPH.md`. Abstract setting: selected cells `E ⊆ L × R`, every left mark
below every right mark, pairwise distinct differences, and every sum in `T`.

For a difference `δ`, its rows are the left marks `a` with `a + δ ∈ R`. Its graph joins rows
`x < u` when both crossed cells `(x, u + δ)` and `(u, x + δ)` are selected. Every ordered
equal-sum pair of selected cells is an edge of exactly one such graph, met in one of its two
orders. Within one graph:

* `fiber_length`: two edges of the same length are equal (distinct differences);
* `fiber_cells`: `2c + s ≤ |E|` (the two crossed cells of an edge have differences above and
  below `δ`);
* `fiber_edges_le`: `2c + n ≤ n²`;
* `fiber_inner`, `fiber_complete_inner`: a complete graph has all edge sums distinct, so
  `c ≤ |T|`;
* `fiber_five_inner`: with five rows there are at most two repeated sums, so `c ≤ |T| + 2`
  (`three_nested`: three nested equal-sum quadruples in five numbers force an arithmetic
  progression, whose two long outer pairs have equal length).

Here `n` is the number of rows, `s ≤ 1` the number of selected cells of difference `δ`, and
`c` the number of edges. The rows of all classes number at most `|L| |R|`, and the selected
cells exactly `|E|`, so the classes carry `h = |L||R| − |E|` unused cells between them.
Equal-sum pairs number at least `K = 2tq − |T| t (t + 1)` with `t = ⌊q / |T|⌋`
(`fiber_collisions`). The private Boolean `fiberCheck`, evaluated by the kernel, shows that in
every profile with `|L| + |T| + |R| < |E| ≤ 16` each class satisfies
`2 c h + min(1, n − s) ≤ K (n − s)`. Summing gives a contradiction (`fiber_sixteen`).

* `window_center_sixteen`: at most 16 center-single steps are never deficient.
* `window_one_mid_sixteen`: **at most 16 steps, each with exactly one middle hit, are never
  deficient**, the aligned step `N` included.
-/

namespace F3Book
open Finset

/-! ## Five sorted numbers and the three-inner-edge lemma -/

private theorem fg_peel (A : Finset ℕ) (hA : A.Nonempty) :
    ∃ a, (∀ z, z ∈ A ↔ z = a ∨ z ∈ A.erase a) ∧ (A.erase a).card + 1 = A.card ∧
      ∀ z ∈ A.erase a, a < z := by
  refine ⟨A.min' hA, fun z => ?_, card_erase_add_one (min'_mem A hA), fun z hz => ?_⟩
  · constructor
    · intro hz
      by_cases e : z = A.min' hA
      · exact Or.inl e
      · exact Or.inr (mem_erase.mpr ⟨e, hz⟩)
    · rintro (e | e)
      · rw [e]
        exact min'_mem A hA
      · exact (mem_erase.mp e).2
  · obtain ⟨ne, hz⟩ := mem_erase.mp hz
    exact lt_of_le_of_ne (min'_le A z hz) (Ne.symm ne)

/-- A five-element set of naturals, listed in increasing order. -/
theorem sort_five (A : Finset ℕ) (h : A.card = 5) :
    ∃ a0 a1 a2 a3 a4 : ℕ, a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧
      ∀ z, z ∈ A ↔ (z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4) := by
  obtain ⟨a0, m0, c0, l0⟩ := fg_peel A (card_pos.mp (by omega))
  obtain ⟨a1, m1, c1, l1⟩ := fg_peel (A.erase a0) (card_pos.mp (by omega))
  obtain ⟨a2, m2, c2, l2⟩ := fg_peel ((A.erase a0).erase a1) (card_pos.mp (by omega))
  obtain ⟨a3, m3, c3, l3⟩ := fg_peel (((A.erase a0).erase a1).erase a2) (card_pos.mp (by omega))
  obtain ⟨a4, m4, c4, l4⟩ :=
    fg_peel ((((A.erase a0).erase a1).erase a2).erase a3) (card_pos.mp (by omega))
  have e5 : (((((A.erase a0).erase a1).erase a2).erase a3).erase a4) = ∅ :=
    card_eq_zero.mp (by omega)
  refine ⟨a0, a1, a2, a3, a4, l0 a1 ((m1 a1).mpr (Or.inl rfl)),
    l1 a2 ((m2 a2).mpr (Or.inl rfl)), l2 a3 ((m3 a3).mpr (Or.inl rfl)),
    l3 a4 ((m4 a4).mpr (Or.inl rfl)), fun z => ?_⟩
  rw [m0 z, m1 z, m2 z, m3 z, m4 z, e5]
  simp only [Finset.notMem_empty, or_false]

private theorem fg_quad {a0 a1 a2 a3 a4 o p q r : ℕ} (h01 : a0 < a1) (h12 : a1 < a2)
    (h23 : a2 < a3) (h34 : a3 < a4) (op : o < p) (pq : p < q) (qr : q < r)
    (ho : o = a0 ∨ o = a1 ∨ o = a2 ∨ o = a3 ∨ o = a4)
    (hp : p = a0 ∨ p = a1 ∨ p = a2 ∨ p = a3 ∨ p = a4)
    (hq : q = a0 ∨ q = a1 ∨ q = a2 ∨ q = a3 ∨ q = a4)
    (hr : r = a0 ∨ r = a1 ∨ r = a2 ∨ r = a3 ∨ r = a4) :
    (o = a1 ∧ p = a2 ∧ q = a3 ∧ r = a4) ∨ (o = a0 ∧ p = a2 ∧ q = a3 ∧ r = a4) ∨
    (o = a0 ∧ p = a1 ∧ q = a3 ∧ r = a4) ∨ (o = a0 ∧ p = a1 ∧ q = a2 ∧ r = a4) ∨
    (o = a0 ∧ p = a1 ∧ q = a2 ∧ r = a3) := by
  rcases ho with ho | ho | ho | ho | ho <;> rcases hp with hp | hp | hp | hp | hp <;>
    rcases hq with hq | hq | hq | hq | hq <;> rcases hr with hr | hr | hr | hr | hr <;> omega

/-- **Three nested equal-sum pairs in a five-set.** Inside five numbers, three nested
quadruples `o < p < q < r` with `o + r = p + q` and distinct inner pairs `(p, q)` force two
of the outer pairs `(o, r)` to have the same length. -/
theorem three_nested {a0 a1 a2 a3 a4 : ℕ} (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3)
    (h34 : a3 < a4) {o1 p1 q1 r1 o2 p2 q2 r2 o3 p3 q3 r3 : ℕ}
    (m1 : ∀ z, z = o1 ∨ z = p1 ∨ z = q1 ∨ z = r1 →
      z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4)
    (m2 : ∀ z, z = o2 ∨ z = p2 ∨ z = q2 ∨ z = r2 →
      z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4)
    (m3 : ∀ z, z = o3 ∨ z = p3 ∨ z = q3 ∨ z = r3 →
      z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4)
    (i1 : o1 < p1 ∧ p1 < q1 ∧ q1 < r1) (i2 : o2 < p2 ∧ p2 < q2 ∧ q2 < r2)
    (i3 : o3 < p3 ∧ p3 < q3 ∧ q3 < r3)
    (s1 : o1 + r1 = p1 + q1) (s2 : o2 + r2 = p2 + q2) (s3 : o3 + r3 = p3 + q3)
    (d12 : ¬ (p1 = p2 ∧ q1 = q2)) (d13 : ¬ (p1 = p3 ∧ q1 = q3)) (d23 : ¬ (p2 = p3 ∧ q2 = q3))
    (l12 : r1 - o1 = r2 - o2 → o1 = o2 ∧ r1 = r2) (l13 : r1 - o1 = r3 - o3 → o1 = o3 ∧ r1 = r3)
    (l23 : r2 - o2 = r3 - o3 → o2 = o3 ∧ r2 = r3) : False := by
  have k1 := fg_quad h01 h12 h23 h34 i1.1 i1.2.1 i1.2.2 (m1 _ (Or.inl rfl))
    (m1 _ (Or.inr (Or.inl rfl))) (m1 _ (Or.inr (Or.inr (Or.inl rfl))))
    (m1 _ (Or.inr (Or.inr (Or.inr rfl))))
  have k2 := fg_quad h01 h12 h23 h34 i2.1 i2.2.1 i2.2.2 (m2 _ (Or.inl rfl))
    (m2 _ (Or.inr (Or.inl rfl))) (m2 _ (Or.inr (Or.inr (Or.inl rfl))))
    (m2 _ (Or.inr (Or.inr (Or.inr rfl))))
  have k3 := fg_quad h01 h12 h23 h34 i3.1 i3.2.1 i3.2.2 (m3 _ (Or.inl rfl))
    (m3 _ (Or.inr (Or.inl rfl))) (m3 _ (Or.inr (Or.inr (Or.inl rfl))))
    (m3 _ (Or.inr (Or.inr (Or.inr rfl))))
  rcases k1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases k2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases k3 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega

/-! ## Sums over a finite index set -/

private theorem fg_tri (b t : ℕ) : 2 * t * b ≤ b * b - b + t * (t + 1) := by
  have h1 : b ≤ b * b := Nat.le_mul_self b
  suffices h : 2 * t * b + b ≤ b * b + t * (t + 1) by omega
  rcases le_or_gt b t with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (k * k), Nat.zero_le k]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    nlinarith [Nat.zero_le (k * k), Nat.zero_le k]

private theorem fg_scale (s : Finset ℕ) (f g : ℕ → ℕ) (c k : ℕ)
    (h : ∀ i ∈ s, c * f i ≤ g i + k) : c * ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i + s.card * k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha, Nat.mul_add, Nat.add_mul,
      Nat.one_mul]
    have := ih (fun i hi => h i (mem_insert_of_mem hi))
    have := h a (mem_insert_self _ _)
    omega

private theorem fg_le (s : Finset ℕ) (f g : ℕ → ℕ) (k : ℕ) (h : ∀ i ∈ s, f i ≤ k * g i) :
    ∑ i ∈ s, f i ≤ k * ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Nat.mul_add]
    have := ih (fun i hi => h i (mem_insert_of_mem hi))
    have := h a (mem_insert_self _ _)
    omega

private theorem fg_total (s : Finset ℕ) (c n e p : ℕ → ℕ) (h K : ℕ)
    (hen : ∀ i ∈ s, e i ≤ n i) (hf : ∀ i ∈ s, 2 * c i * h + p i ≤ K * (n i - e i)) :
    2 * (∑ i ∈ s, c i) * h + ∑ i ∈ s, p i + K * ∑ i ∈ s, e i ≤ K * ∑ i ∈ s, n i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha, sum_insert ha, Nat.mul_add 2, Nat.add_mul,
      Nat.mul_add K, Nat.mul_add K]
    have := ih (fun i hi => hen i (mem_insert_of_mem hi)) (fun i hi => hf i (mem_insert_of_mem hi))
    have h1 := hf a (mem_insert_self _ _)
    have h2 : K * (n a - e a) + K * e a = K * n a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (hen a (mem_insert_self _ _))]
    omega

private theorem fg_offdiag (A : Finset (ℕ × ℕ)) :
    A.card * A.card ≤ ((A ×ˢ A).filter fun p => p.1 ≠ p.2).card + A.card := by
  have u := card_union_add_card_inter ((A ×ˢ A).filter fun p => p.1 ≠ p.2)
    ((A ×ˢ A).filter fun p => p.1 = p.2)
  have cover : A ×ˢ A ⊆ ((A ×ˢ A).filter fun p => p.1 ≠ p.2) ∪
      ((A ×ˢ A).filter fun p => p.1 = p.2) := by
    intro p hp
    by_cases h : p.1 = p.2
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
  have dsub : ((A ×ˢ A).filter fun p => p.1 = p.2) ⊆ A.image fun a => (a, a) := by
    intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p.1, (mem_product.mp hp).1, Prod.ext rfl h⟩
  have c1 := card_le_card cover
  rw [card_product] at c1
  have c2 := (card_le_card dsub).trans card_image_le
  omega

/-- Strictly increasing pairs from `A`, together with their mirror images and the diagonal,
fit inside `A × A`. -/
private theorem fg_pairs (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hP : ∀ e ∈ P, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 < e.2) : 2 * P.card + A.card ≤ A.card * A.card := by
  have i1 : P ∩ P.image Prod.swap = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨he1, he2⟩ := mem_inter.mp he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he2
    have a := (hP _ he1).2.2
    have b := (hP _ hf).2.2
    simp only [Prod.fst_swap, Prod.snd_swap] at a
    omega
  have i2 : (P ∪ P.image Prod.swap) ∩ A.image (fun a => (a, a)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨he1, he2⟩ := mem_inter.mp he
    obtain ⟨a, -, rfl⟩ := mem_image.mp he2
    rcases mem_union.mp he1 with h | h
    · have := (hP _ h).2.2
      simp only at this
      omega
    · obtain ⟨f, hf, ef⟩ := mem_image.mp h
      have := (hP _ hf).2.2
      simp only [Prod.swap, Prod.mk.injEq] at ef
      omega
  have sub : (P ∪ P.image Prod.swap) ∪ A.image (fun a => (a, a)) ⊆ A ×ˢ A := by
    intro e he
    rcases mem_union.mp he with h | h
    · rcases mem_union.mp h with h | h
      · exact mem_product.mpr ⟨(hP _ h).1, (hP _ h).2.1⟩
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp h
        exact mem_product.mpr ⟨(hP _ hf).2.1, (hP _ hf).1⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨ha, ha⟩
  have u1 := card_union_add_card_inter P (P.image Prod.swap)
  have u2 := card_union_add_card_inter (P ∪ P.image Prod.swap) (A.image fun a => (a, a))
  rw [i1, card_empty] at u1
  rw [i2, card_empty] at u2
  have c1 : (P.image Prod.swap).card = P.card := card_image_of_injective P Prod.swap_injective
  have c2 : (A.image fun a => (a, a)).card = A.card :=
    card_image_of_injective A (fun a b h => congrArg Prod.fst h)
  have c3 := card_le_card sub
  rw [card_product] at c3
  omega

/-! ## The finite table -/

/-- Over all band counts with `l + m + r < q ≤ 16` meeting the three pair capacities, take
`t = ⌊q / m⌋` and `K = 2 t q - m t (t + 1)`. Every class with `n` rows, `s ≤ 1` selected cells
and `c` edges obeying the class bounds satisfies `2 c (l r - q) + min 1 (n - s) ≤ K (n - s)` and
`c ≤ 8 min 1 (n - s)`, and `K ≥ 1`. -/
private def fiberCheck : Bool :=
  (List.range 17).all fun q => (List.range q).all fun l => (List.range (q - l)).all fun m =>
    (List.range (q - l - m)).all fun r =>
      if q ≤ l * m ∧ q ≤ m * r ∧ q ≤ l * r then
        (decide (1 ≤ 2 * (q / m) * q - m * ((q / m) * (q / m + 1))) &&
        (List.range (min l r + 1)).all fun n => (List.range 2).all fun s =>
          (List.range 9).all fun c =>
            if s ≤ n ∧ 2 * c + n ≤ n * n ∧ 2 * c + s ≤ q ∧ (2 * c + n < n * n ∨ c ≤ m) ∧
                (n ≠ 5 ∨ c ≤ m + 2) then
              decide (2 * c * (l * r - q) + min 1 (n - s) ≤
                (2 * (q / m) * q - m * ((q / m) * (q / m + 1))) * (n - s) ∧
                c ≤ 8 * min 1 (n - s))
            else true)
      else true

private theorem fiberCheck_true : fiberCheck = true := by decide +kernel

private theorem fiber_table {q l m r t : ℕ} (ht : t = q / m) (hq : q < 17) (hl : l < q)
    (hm : m < q - l) (hr : r < q - l - m) (c1 : q ≤ l * m) (c2 : q ≤ m * r) (c3 : q ≤ l * r) :
    1 ≤ 2 * t * q - m * (t * (t + 1)) ∧
    ∀ n s c, n < min l r + 1 → s < 2 → c < 9 → s ≤ n → 2 * c + n ≤ n * n → 2 * c + s ≤ q →
      (2 * c + n < n * n ∨ c ≤ m) → (n ≠ 5 ∨ c ≤ m + 2) →
      2 * c * (l * r - q) + min 1 (n - s) ≤ (2 * t * q - m * (t * (t + 1))) * (n - s) ∧
        c ≤ 8 * min 1 (n - s) := by
  subst ht
  have h0 := fiberCheck_true
  unfold fiberCheck at h0
  have h1 := List.all_eq_true.mp h0 q (List.mem_range.mpr hq)
  have h2 := List.all_eq_true.mp h1 l (List.mem_range.mpr hl)
  have h3 := List.all_eq_true.mp h2 m (List.mem_range.mpr hm)
  have h4 := List.all_eq_true.mp h3 r (List.mem_range.mpr hr)
  rw [if_pos ⟨c1, c2, c3⟩, Bool.and_eq_true] at h4
  refine ⟨of_decide_eq_true h4.1, fun n s c hn hs hc a1 a2 a3 a4 a5 => ?_⟩
  have h5 := List.all_eq_true.mp h4.2 n (List.mem_range.mpr hn)
  have h6 := List.all_eq_true.mp h5 s (List.mem_range.mpr hs)
  have h7 := List.all_eq_true.mp h6 c (List.mem_range.mpr hc)
  rw [if_pos ⟨a1, a2, a3, a4, a5⟩] at h7
  exact of_decide_eq_true h7

/-! ## Difference classes and their graphs -/

/-- Rows of the difference class `δ`: left marks `a` whose translate `a + δ` is a right mark. -/
def fiberRows (L R : Finset ℕ) (δ : ℕ) : Finset ℕ := L.filter fun a => a + δ ∈ R

/-- The graph of the difference class `δ`: row pairs `x < u` whose two crossed cells
`(x, u + δ)` and `(u, x + δ)` are both selected. -/
def fiberEdges (L R : Finset ℕ) (E : Finset (ℕ × ℕ)) (δ : ℕ) : Finset (ℕ × ℕ) :=
  (fiberRows L R δ ×ˢ fiberRows L R δ).filter fun e =>
    e.1 < e.2 ∧ (e.1, e.2 + δ) ∈ E ∧ (e.2, e.1 + δ) ∈ E

/-- Inner edges: edges that share their sum with an edge starting further left. -/
def innerEdges (L R : Finset ℕ) (E : Finset (ℕ × ℕ)) (δ : ℕ) : Finset (ℕ × ℕ) :=
  (fiberEdges L R E δ).filter fun e =>
    ∃ f ∈ fiberEdges L R E δ, f.1 < e.1 ∧ f.1 + f.2 = e.1 + e.2

section Fiber

variable {L R T : Finset ℕ} {E : Finset (ℕ × ℕ)}

theorem mem_fiberEdges {δ : ℕ} {e : ℕ × ℕ} :
    e ∈ fiberEdges L R E δ ↔ e.1 ∈ L ∧ e.1 + δ ∈ R ∧ e.2 ∈ L ∧ e.2 + δ ∈ R ∧ e.1 < e.2 ∧
      (e.1, e.2 + δ) ∈ E ∧ (e.2, e.1 + δ) ∈ E := by
  simp only [fiberEdges, fiberRows, mem_filter, mem_product, and_assoc]

/-- Two edges of one difference class with the same length are equal. -/
theorem fiber_length
    (inj : ∀ e ∈ E, ∀ e' ∈ E, e.2 - e.1 = e'.2 - e'.1 → e = e') {δ : ℕ} {e f : ℕ × ℕ}
    (he : e ∈ fiberEdges L R E δ) (hf : f ∈ fiberEdges L R E δ) (h : e.2 - e.1 = f.2 - f.1) :
    e = f := by
  obtain ⟨-, -, -, -, el, eE, -⟩ := mem_fiberEdges.mp he
  obtain ⟨-, -, -, -, fl, fE, -⟩ := mem_fiberEdges.mp hf
  have := inj _ eE _ fE (by dsimp only; omega)
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.1 (by omega)

/-- A difference class with `n` rows has at most `n (n - 1) / 2` edges. -/
theorem fiber_edges_le {δ : ℕ} :
    2 * (fiberEdges L R E δ).card + (fiberRows L R δ).card ≤
      (fiberRows L R δ).card * (fiberRows L R δ).card := by
  apply fg_pairs
  intro e he
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := mem_fiberEdges.mp he
  exact ⟨mem_filter.mpr ⟨h1, h2⟩, mem_filter.mpr ⟨h3, h4⟩, h5⟩

/-- In a complete difference class every increasing row pair is an edge. -/
theorem fiber_complete {δ : ℕ}
    (h : 2 * (fiberEdges L R E δ).card + (fiberRows L R δ).card =
      (fiberRows L R δ).card * (fiberRows L R δ).card)
    {x u : ℕ} (hx : x ∈ fiberRows L R δ) (hu : u ∈ fiberRows L R δ) (xu : x < u) :
    (x, u) ∈ fiberEdges L R E δ := by
  by_contra hn
  have := fg_pairs (fiberRows L R δ) (insert (x, u) (fiberEdges L R E δ)) (by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨hx, hu, xu⟩
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := mem_fiberEdges.mp he
      exact ⟨mem_filter.mpr ⟨h1, h2⟩, mem_filter.mpr ⟨h3, h4⟩, h5⟩)
  rw [card_insert_of_notMem hn] at this
  omega

variable (hE : E ⊆ L ×ˢ R) (sep : ∀ a ∈ L, ∀ c ∈ R, a < c)
  (inj : ∀ e ∈ E, ∀ e' ∈ E, e.2 - e.1 = e'.2 - e'.1 → e = e')
  (sums : ∀ e ∈ E, e.1 + e.2 ∈ T)
include hE sep inj

omit inj in
/-- Each edge `x < u` of the class `δ` uses the two selected cells `(x, u + δ)` and
`(u, x + δ)`, of differences above and below `δ`; so twice the edges plus the selected cells
of difference `δ` is at most the number of selected cells. -/
theorem fiber_cells {δ : ℕ} :
    2 * (fiberEdges L R E δ).card + (E.filter fun e => e.2 - e.1 = δ).card ≤ E.card := by
  set P := fiberEdges L R E δ with hPdef
  have mP := fun e (he : e ∈ P) => mem_fiberEdges.mp he
  have i1 : P.image (fun e => (e.1, e.2 + δ)) ∩ P.image (fun e => (e.2, e.1 + δ)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨h1, h2⟩ := mem_inter.mp hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp h1
    obtain ⟨f, hf, ef⟩ := mem_image.mp h2
    have a := (mP e he).2.2.2.2.1
    have b := (mP f hf).2.2.2.2.1
    simp only [Prod.mk.injEq] at ef
    omega
  have i2 : (P.image (fun e => (e.1, e.2 + δ)) ∪ P.image (fun e => (e.2, e.1 + δ))) ∩
      (E.filter fun e => e.2 - e.1 = δ) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨h1, h2⟩ := mem_inter.mp hz
    have hd := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h
      have a := (mP e he).2.2.2.2.1
      simp only at hd
      omega
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h
      obtain ⟨-, -, eL, -, a, -, c⟩ := mP e he
      have := sep _ eL _ (mem_product.mp (hE c)).2
      simp only at hd
      omega
  have sub : (P.image (fun e => (e.1, e.2 + δ)) ∪ P.image (fun e => (e.2, e.1 + δ))) ∪
      (E.filter fun e => e.2 - e.1 = δ) ⊆ E := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨e, he, rfl⟩ := mem_image.mp h
        exact (mP e he).2.2.2.2.2.1
      · obtain ⟨e, he, rfl⟩ := mem_image.mp h
        exact (mP e he).2.2.2.2.2.2
    · exact (mem_filter.mp h).1
  have c1 : (P.image (fun e => (e.1, e.2 + δ))).card = P.card := by
    apply card_image_of_injOn
    intro e _ f _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have c2 : (P.image (fun e => (e.2, e.1 + δ))).card = P.card := by
    apply card_image_of_injOn
    intro e _ f _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.1
  have u1 := card_union_add_card_inter (P.image (fun e => (e.1, e.2 + δ)))
    (P.image (fun e => (e.2, e.1 + δ)))
  have u2 := card_union_add_card_inter
    (P.image (fun e => (e.1, e.2 + δ)) ∪ P.image (fun e => (e.2, e.1 + δ)))
    (E.filter fun e => e.2 - e.1 = δ)
  rw [i1, card_empty] at u1
  rw [i2, card_empty] at u2
  have c3 := card_le_card sub
  omega

/-- At most one selected cell has difference `δ`, and it sits in a row of the class. -/
theorem fiber_single {δ : ℕ} :
    (E.filter fun e => e.2 - e.1 = δ).card ≤ 1 ∧
      (E.filter fun e => e.2 - e.1 = δ).card ≤ (fiberRows L R δ).card := by
  constructor
  · apply card_le_one.mpr
    intro a ha b hb
    exact inj _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  · apply card_le_card_of_injOn Prod.fst
    · intro e he
      obtain ⟨eE, ed⟩ := mem_filter.mp (mem_coe.mp he)
      obtain ⟨eL, eR⟩ := mem_product.mp (hE eE)
      have := sep _ eL _ eR
      refine mem_coe.mpr (mem_filter.mpr ⟨eL, ?_⟩)
      rw [show e.1 + δ = e.2 by omega]
      exact eR
    · intro e he f hf h
      obtain ⟨eE, ed⟩ := mem_filter.mp (mem_coe.mp he)
      obtain ⟨fE, fd⟩ := mem_filter.mp (mem_coe.mp hf)
      exact inj _ eE _ fE (ed.trans fd.symm)

omit hE sep inj in
/-- A class has at most as many rows as there are left marks, and as right marks. -/
theorem fiber_rows_le {δ : ℕ} :
    (fiberRows L R δ).card ≤ L.card ∧ (fiberRows L R δ).card ≤ R.card := by
  refine ⟨card_le_card (filter_subset _ _), ?_⟩
  apply card_le_card_of_injOn (· + δ)
  · intro a ha
    exact mem_coe.mpr (mem_filter.mp (mem_coe.mp ha)).2
  · intro a _ b _ h
    simp only at h
    omega

omit hE sep inj in
/-- Outside the inner edges, the edge sum `x + u + δ` is injective, so a class has at most
`|T|` edges more than inner edges. -/
theorem fiber_inner (sums : ∀ e ∈ E, e.1 + e.2 ∈ T) {δ : ℕ} :
    (fiberEdges L R E δ).card ≤ T.card + (innerEdges L R E δ).card := by
  have hsub : innerEdges L R E δ ⊆ fiberEdges L R E δ := filter_subset _ _
  rw [← card_sdiff_add_card_eq_card hsub]
  have : (fiberEdges L R E δ \ innerEdges L R E δ).card ≤ T.card := by
    apply card_le_card_of_injOn (fun e => e.1 + (e.2 + δ))
    · intro e he
      have := (mem_sdiff.mp (mem_coe.mp he)).1
      exact mem_coe.mpr (sums _ (mem_fiberEdges.mp this).2.2.2.2.2.1)
    · intro e he f hf h
      obtain ⟨eP, eI⟩ := mem_sdiff.mp (mem_coe.mp he)
      obtain ⟨fP, fI⟩ := mem_sdiff.mp (mem_coe.mp hf)
      simp only at h
      rcases lt_trichotomy e.1 f.1 with lt | eq | gt
      · exact absurd (mem_filter.mpr ⟨fP, e, eP, lt, by omega⟩) fI
      · exact Prod.ext eq (by omega)
      · exact absurd (mem_filter.mpr ⟨eP, f, fP, gt, by omega⟩) eI
  omega

omit hE sep in
/-- In a complete class no edge is inner: an inner edge `(x, u)` under `(f₁, f₂)` would make
the two gap pairs `(f₁, x)` and `(u, f₂)` edges of the same length. -/
theorem fiber_complete_inner {δ : ℕ}
    (h : 2 * (fiberEdges L R E δ).card + (fiberRows L R δ).card =
      (fiberRows L R δ).card * (fiberRows L R δ).card) :
    (innerEdges L R E δ).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨eP, f, fP, lt, sm⟩ := mem_filter.mp he
  obtain ⟨e1L, e1R, e2L, e2R, el, -⟩ := mem_fiberEdges.mp eP
  obtain ⟨f1L, f1R, f2L, f2R, fl, -⟩ := mem_fiberEdges.mp fP
  have g1 := fiber_complete h (mem_filter.mpr ⟨f1L, f1R⟩) (mem_filter.mpr ⟨e1L, e1R⟩) lt
  have g2 := fiber_complete h (mem_filter.mpr ⟨e2L, e2R⟩) (mem_filter.mpr ⟨f2L, f2R⟩)
    (show e.2 < f.2 by omega)
  have := fiber_length inj g1 g2 (by dsimp only; omega)
  simp only [Prod.mk.injEq] at this
  omega

omit hE sep in
/-- A class with five rows has at most two inner edges. -/
theorem fiber_five_inner {δ : ℕ} (h5 : (fiberRows L R δ).card = 5) :
    (innerEdges L R E δ).card ≤ 2 := by
  by_contra hc
  obtain ⟨e1, e2, e3, h1, h2, h3, n12, n13, n23⟩ := two_lt_card_iff.mp (show 2 < (innerEdges L R E δ).card by omega)
  obtain ⟨a0, a1, a2, a3, a4, s01, s12, s23, s34, hs⟩ := sort_five _ h5
  obtain ⟨e1P, f1, f1P, lt1, sm1⟩ := mem_filter.mp h1
  obtain ⟨e2P, f2, f2P, lt2, sm2⟩ := mem_filter.mp h2
  obtain ⟨e3P, f3, f3P, lt3, sm3⟩ := mem_filter.mp h3
  have rows : ∀ e ∈ fiberEdges L R E δ, e.1 ∈ fiberRows L R δ ∧ e.2 ∈ fiberRows L R δ ∧
      e.1 < e.2 := by
    intro e he
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := mem_fiberEdges.mp he
    exact ⟨mem_filter.mpr ⟨h1, h2⟩, mem_filter.mpr ⟨h3, h4⟩, h5⟩
  have memq : ∀ e ∈ fiberEdges L R E δ, ∀ f ∈ fiberEdges L R E δ, ∀ z,
      z = f.1 ∨ z = e.1 ∨ z = e.2 ∨ z = f.2 → z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4 := by
    intro e he f hf z hz
    apply (hs z).mp
    rcases hz with rfl | rfl | rfl | rfl
    · exact (rows f hf).1
    · exact (rows e he).1
    · exact (rows e he).2.1
    · exact (rows f hf).2.1
  have len : ∀ f ∈ fiberEdges L R E δ, ∀ f' ∈ fiberEdges L R E δ,
      f.2 - f.1 = f'.2 - f'.1 → f.1 = f'.1 ∧ f.2 = f'.2 := by
    intro f hf f' hf' hl
    have := fiber_length inj hf hf' hl
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have r1 := (rows e1 e1P).2.2
  have r2 := (rows e2 e2P).2.2
  have r3 := (rows e3 e3P).2.2
  exact three_nested s01 s12 s23 s34 (memq e1 e1P f1 f1P) (memq e2 e2P f2 f2P)
    (memq e3 e3P f3 f3P) ⟨lt1, r1, by omega⟩ ⟨lt2, r2, by omega⟩ ⟨lt3, r3, by omega⟩
    (by omega) (by omega) (by omega)
    (fun ⟨a, b⟩ => n12 (Prod.ext a b)) (fun ⟨a, b⟩ => n13 (Prod.ext a b))
    (fun ⟨a, b⟩ => n23 (Prod.ext a b))
    (len f1 f1P f2 f2P) (len f1 f1P f3 f3P) (len f2 f2P f3 f3P)

/-! ## Counting over all difference classes -/

omit hE sep inj in
/-- Equal-sum pairs of selected cells, counted with order: for every `t`,
`2 t |E| ≤ #pairs + |T| t (t + 1)`. -/
theorem fiber_collisions (sums : ∀ e ∈ E, e.1 + e.2 ∈ T) (t : ℕ) :
    2 * t * E.card ≤ ((E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ p.1.1 + p.1.2 = p.2.1 + p.2.2).card +
      T.card * (t * (t + 1)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
      Q = (E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ p.1.1 + p.1.2 = p.2.1 + p.2.2 := ⟨_, rfl⟩
  rw [← hQ]
  have fib1 : E.card = ∑ s ∈ T, (E.filter fun e => e.1 + e.2 = s).card :=
    card_eq_sum_card_fiberwise (f := fun e : ℕ × ℕ => e.1 + e.2) sums
  have mapQ : ∀ p ∈ Q, p.1.1 + p.1.2 ∈ T := by
    intro p hp
    rw [hQ, mem_filter, mem_product] at hp
    exact sums _ hp.1.1
  have fibQ : Q.card = ∑ s ∈ T, (Q.filter fun p => p.1.1 + p.1.2 = s).card :=
    card_eq_sum_card_fiberwise (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 + p.1.2) mapQ
  have eqs : ∀ s, (Q.filter fun p => p.1.1 + p.1.2 = s) =
      ((E.filter fun e => e.1 + e.2 = s) ×ˢ (E.filter fun e => e.1 + e.2 = s)).filter
        fun p => p.1 ≠ p.2 := by
    intro s
    ext ⟨a, c⟩
    simp only [hQ, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨aE, cE⟩, ne, sm⟩, hs⟩
      exact ⟨⟨⟨aE, hs⟩, ⟨cE, by rw [← sm]; exact hs⟩⟩, ne⟩
    · rintro ⟨⟨⟨aE, ha⟩, ⟨cE, hc⟩⟩, ne⟩
      exact ⟨⟨⟨aE, cE⟩, ne, by rw [ha, hc]⟩, ha⟩
  have perfib : ∀ s ∈ T, 2 * t * (E.filter fun e => e.1 + e.2 = s).card ≤
      (Q.filter fun p => p.1.1 + p.1.2 = s).card + t * (t + 1) := by
    intro s _
    rw [eqs s]
    have h1 := fg_offdiag (E.filter fun e => e.1 + e.2 = s)
    have h2 := fg_tri (E.filter fun e => e.1 + e.2 = s).card t
    omega
  have hsum := fg_scale T _ _ _ _ perfib
  rw [← fib1, ← fibQ] at hsum
  exact hsum

omit inj in
/-- Every ordered equal-sum pair `((x, y), (u, v))` of distinct selected cells is an edge
`{x, u}` of the class `δ = v - x`, met in one of its two orders. -/
theorem fiber_pairs_le :
    ((E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ p.1.1 + p.1.2 = p.2.1 + p.2.2).card ≤
      2 * ∑ δ ∈ (L ×ˢ R).image (fun p => p.2 - p.1), (fiberEdges L R E δ).card := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
      Q = (E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ p.1.1 + p.1.2 = p.2.1 + p.2.2 := ⟨_, rfl⟩
  rw [← hQ]
  have facts : ∀ x y u v : ℕ, ((x, y), (u, v)) ∈ Q →
      (x, y) ∈ E ∧ (u, v) ∈ E ∧ x ∈ L ∧ y ∈ R ∧ u ∈ L ∧ v ∈ R ∧ x + y = u + v ∧ x ≠ u ∧
        x < v ∧ u < y := by
    intro x y u v hp
    rw [hQ, mem_filter, mem_product] at hp
    obtain ⟨⟨eE0, fE0⟩, ne0, sm0⟩ := hp
    have eE : (x, y) ∈ E := eE0
    have fE : (u, v) ∈ E := fE0
    have ne : (x, y) ≠ (u, v) := ne0
    have sm : x + y = u + v := sm0
    have h1 := mem_product.mp (hE eE)
    have h2 := mem_product.mp (hE fE)
    refine ⟨eE, fE, h1.1, h1.2, h2.1, h2.2, sm, ?_, sep x h1.1 v h2.2, sep u h2.1 y h1.2⟩
    intro hxu
    apply ne
    rw [hxu, show y = v by omega]
  have mapD : ∀ p ∈ Q, p.2.2 - p.1.1 ∈ (L ×ˢ R).image (fun p => p.2 - p.1) := by
    intro p hp
    obtain ⟨⟨x, y⟩, ⟨u, v⟩⟩ := p
    obtain ⟨-, -, xL, -, -, vR, -⟩ := facts x y u v hp
    exact mem_image.mpr ⟨(x, v), mem_product.mpr ⟨xL, vR⟩, rfl⟩
  rw [card_eq_sum_card_fiberwise mapD]
  apply fg_le
  intro δ _
  have : (Q.filter fun p => p.2.2 - p.1.1 = δ).card ≤ ((fiberEdges L R E δ) ×ˢ range 2).card := by
    apply card_le_card_of_injOn (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      if p.1.1 < p.2.1 then ((p.1.1, p.2.1), 0) else ((p.2.1, p.1.1), 1))
    · intro p hp
      obtain ⟨⟨x, y⟩, ⟨u, v⟩⟩ := p
      obtain ⟨hp, hd⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨eE, fE, xL, yR, uL, vR, sm, xu, xv, uy⟩ := facts x y u v hp
      have hd' : v - x = δ := hd
      have hy : u + δ = y := by omega
      have hv : x + δ = v := by omega
      show (if x < u then ((x, u), 0) else ((u, x), 1)) ∈ fiberEdges L R E δ ×ˢ range 2
      by_cases lt : x < u
      · rw [if_pos lt]
        refine mem_product.mpr ⟨mem_fiberEdges.mpr ⟨xL, ?_, uL, ?_, lt, ?_, ?_⟩, by simp⟩
        · rw [hv]; exact vR
        · rw [hy]; exact yR
        · rw [hy]; exact eE
        · rw [hv]; exact fE
      · rw [if_neg lt]
        refine mem_product.mpr ⟨mem_fiberEdges.mpr ⟨uL, ?_, xL, ?_, by dsimp only; omega, ?_, ?_⟩,
          by simp⟩
        · rw [hy]; exact yR
        · rw [hv]; exact vR
        · rw [hv]; exact fE
        · rw [hy]; exact eE
    · intro p hp p' hp' e
      obtain ⟨⟨x, y⟩, ⟨u, v⟩⟩ := p
      obtain ⟨⟨x', y'⟩, ⟨u', v'⟩⟩ := p'
      obtain ⟨hp, hd⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hp', hd'⟩ := mem_filter.mp (mem_coe.mp hp')
      obtain ⟨-, -, -, -, -, -, sm, xu, xv, uy⟩ := facts x y u v hp
      obtain ⟨-, -, -, -, -, -, sm', xu', xv', uy'⟩ := facts x' y' u' v' hp'
      have d1 : v - x = δ := hd
      have d2 : v' - x' = δ := hd'
      change (if x < u then ((x, u), 0) else ((u, x), 1)) =
        (if x' < u' then ((x', u'), 0) else ((u', x'), 1)) at e
      simp only [Prod.mk.injEq]
      by_cases c : x < u <;> by_cases c' : x' < u'
      · rw [if_pos c, if_pos c'] at e
        simp only [Prod.mk.injEq] at e
        omega
      · rw [if_pos c, if_neg c'] at e
        simp only [Prod.mk.injEq] at e
        omega
      · rw [if_neg c, if_pos c'] at e
        simp only [Prod.mk.injEq] at e
        omega
      · rw [if_neg c, if_neg c'] at e
        simp only [Prod.mk.injEq] at e
        omega
  rw [card_product, card_range] at this
  omega

omit sep inj in
/-- The selected cells split by difference. -/
theorem fiber_cells_sum :
    E.card = ∑ δ ∈ (L ×ˢ R).image (fun p => p.2 - p.1), (E.filter fun e => e.2 - e.1 = δ).card :=
  card_eq_sum_card_fiberwise (f := fun e : ℕ × ℕ => e.2 - e.1)
    (fun _ he => mem_image_of_mem _ (hE he))

omit hE sep inj in
/-- The rows of all classes together are at most the cells of `L × R`. -/
theorem fiber_rows_sum :
    ∑ δ ∈ (L ×ˢ R).image (fun p => p.2 - p.1), (fiberRows L R δ).card ≤ L.card * R.card := by
  have fib := card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.2 - p.1)
    (s := L ×ˢ R) (t := (L ×ˢ R).image (fun p => p.2 - p.1)) (fun p hp => mem_image_of_mem _ hp)
  rw [card_product] at fib
  rw [fib, ← Nat.one_mul (∑ δ ∈ _, (fiberRows L R δ).card)]
  have := fg_le ((L ×ˢ R).image (fun p => p.2 - p.1)) (fun δ => (fiberRows L R δ).card)
    (fun δ => ((L ×ˢ R).filter fun p => p.2 - p.1 = δ).card) 1 (by
      intro δ _
      rw [Nat.one_mul]
      apply card_le_card_of_injOn (fun a => (a, a + δ))
      · intro a ha
        obtain ⟨aL, aR⟩ := mem_filter.mp (mem_coe.mp ha)
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨aL, aR⟩, ?_⟩)
        dsimp only
        omega
      · intro a _ b _ h
        exact congrArg Prod.fst h)
  rw [Nat.one_mul] at this ⊢
  exact this

/-! ## The theorem -/

/-- **Sixteen center cells always fit.** Let `E ⊆ L × R` be selected cells, every left mark
below every right mark, with pairwise distinct differences and every sum in `T`. If
`|E| ≤ 16` then `|L| + |T| + |R| ≥ |E|`. -/
theorem fiber_sixteen (sums : ∀ e ∈ E, e.1 + e.2 ∈ T) (small : E.card ≤ 16)
    (deficit : L.card + T.card + R.card < E.card) : False := by
  have capLT : E.card ≤ L.card * T.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun e => (e.1, e.1 + e.2))
    · intro e he
      exact mem_coe.mpr (mem_product.mpr
        ⟨(mem_product.mp (hE (mem_coe.mp he))).1, sums _ (mem_coe.mp he)⟩)
    · intro e _ f _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
  have capTR : E.card ≤ T.card * R.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun e => (e.1 + e.2, e.2))
    · intro e he
      exact mem_coe.mpr (mem_product.mpr
        ⟨sums _ (mem_coe.mp he), (mem_product.mp (hE (mem_coe.mp he))).2⟩)
    · intro e _ f _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
  have capLR : E.card ≤ L.card * R.card := by
    rw [← card_product]
    exact card_le_card hE
  obtain ⟨t, ht⟩ : ∃ t, t = E.card / T.card := ⟨_, rfl⟩
  obtain ⟨Kpos, tab⟩ := fiber_table (q := E.card) (l := L.card) (m := T.card) (r := R.card) ht
    (by omega) (by omega) (by omega) (by omega) capLT capTR capLR
  have per : ∀ δ ∈ (L ×ˢ R).image (fun p => p.2 - p.1),
      2 * (fiberEdges L R E δ).card * (L.card * R.card - E.card) +
          min 1 ((fiberRows L R δ).card - (E.filter fun e => e.2 - e.1 = δ).card) ≤
        (2 * t * E.card - T.card * (t * (t + 1))) *
          ((fiberRows L R δ).card - (E.filter fun e => e.2 - e.1 = δ).card) ∧
      (fiberEdges L R E δ).card ≤
        8 * min 1 ((fiberRows L R δ).card - (E.filter fun e => e.2 - e.1 = δ).card) := by
    intro δ _
    obtain ⟨s1, sn⟩ := fiber_single hE sep inj (δ := δ)
    obtain ⟨nl, nr⟩ := fiber_rows_le (L := L) (R := R) (δ := δ)
    have b2 := fiber_edges_le (L := L) (R := R) (E := E) (δ := δ)
    have b1 := fiber_cells hE sep (δ := δ)
    have bc : 2 * (fiberEdges L R E δ).card + (fiberRows L R δ).card <
          (fiberRows L R δ).card * (fiberRows L R δ).card ∨
        (fiberEdges L R E δ).card ≤ T.card := by
      rcases lt_or_eq_of_le b2 with h | h
      · exact Or.inl h
      · right
        have := fiber_inner (L := L) (R := R) sums (δ := δ)
        have := fiber_complete_inner inj h
        omega
    have b5 : (fiberRows L R δ).card ≠ 5 ∨ (fiberEdges L R E δ).card ≤ T.card + 2 := by
      by_cases h : (fiberRows L R δ).card = 5
      · right
        have := fiber_inner (L := L) (R := R) sums (δ := δ)
        have := fiber_five_inner inj h
        omega
      · exact Or.inl h
    exact tab _ _ _ (by omega) (by omega) (by omega) sn b2 b1 bc b5
  have tot := fg_total ((L ×ˢ R).image (fun p => p.2 - p.1)) (fun δ => (fiberEdges L R E δ).card)
    (fun δ => (fiberRows L R δ).card) (fun δ => (E.filter fun e => e.2 - e.1 = δ).card)
    (fun δ => min 1 ((fiberRows L R δ).card - (E.filter fun e => e.2 - e.1 = δ).card))
    (L.card * R.card - E.card) (2 * t * E.card - T.card * (t * (t + 1)))
    (fun δ _ => (fiber_single hE sep inj).2) (fun δ hδ => (per δ hδ).1)
  have zero := fg_le ((L ×ˢ R).image (fun p => p.2 - p.1)) (fun δ => (fiberEdges L R E δ).card)
    (fun δ => min 1 ((fiberRows L R δ).card - (E.filter fun e => e.2 - e.1 = δ).card)) 8
    (fun δ hδ => (per δ hδ).2)
  rw [← fiber_cells_sum hE] at tot
  have rows := fiber_rows_sum (L := L) (R := R)
  have low := fiber_collisions sums t
  have pairs := fiber_pairs_le hE sep
  have hlr : L.card * R.card - E.card + E.card = L.card * R.card := by omega
  have m1 := Nat.mul_le_mul_left (2 * t * E.card - T.card * (t * (t + 1))) rows
  have m2 := Nat.mul_add (2 * t * E.card - T.card * (t * (t + 1))) (L.card * R.card - E.card)
    E.card
  rw [hlr] at m2
  have KleC : 2 * t * E.card - T.card * (t * (t + 1)) ≤
      2 * ∑ δ ∈ (L ×ˢ R).image (fun p => p.2 - p.1), (fiberEdges L R E δ).card := by omega
  have m3 := Nat.mul_le_mul_right (L.card * R.card - E.card) KleC
  omega

end Fiber

/-! ## The window -/

section Window

variable {x : ℝ} {N : ℕ} {S M : Finset ℕ}

/-- `b` is the only multiple of `d` in the middle band `(x + N, x + 2N]`. -/
def OneMid (x : ℝ) (N d b : ℕ) : Prop :=
  d ∣ b ∧ x + N < (b : ℝ) ∧ (b : ℝ) ≤ x + 2*N ∧
    ∀ c : ℕ, d ∣ c → x + N < (c : ℝ) → (c : ℝ) ≤ x + 2*N → c = b

/-- Center-single steps of a window, at most sixteen of them, have more marks among the left
band, their middle hits and the right band than there are steps. -/
theorem window_center_sixteen (W : Window x N S M) (b : ℕ → ℕ) {U : Finset ℕ} (sub : U ⊆ S)
    (single : ∀ d ∈ U, CenterSingle x N d (b d)) (small : U.card ≤ 16)
    (deficit : (leftBand x N M).card + (U.image b).card + (rightBand x N M).card < U.card) :
    False := by
  have tri := fun d (hd : d ∈ U) => window_center_triple W (sub hd) (single d hd)
  have injf : Set.InjOn (fun d => (b d - d, b d + d)) U := by
    intro d1 hd1 d2 hd2 e
    have h1 := (tri d1 (mem_coe.mp hd1)).1
    have h2 := (tri d2 (mem_coe.mp hd2)).1
    simp only [Prod.mk.injEq] at e
    omega
  have cE := card_image_of_injOn injf
  have cT : ((U.image b).image fun z => 2 * z).card ≤ (U.image b).card := card_image_le
  apply fiber_sixteen (L := leftBand x N M) (R := rightBand x N M)
    (T := (U.image b).image fun z => 2 * z) (E := U.image fun d => (b d - d, b d + d))
  · intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨(tri d hd).2.1, (tri d hd).2.2.2⟩
  · intro a ha c hc
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hc).2
    have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : (a : ℝ) < c := by linarith
    exact Nat.cast_lt.mp this
  · intro e he e' he' h
    obtain ⟨d1, hd1, rfl⟩ := mem_image.mp he
    obtain ⟨d2, hd2, rfl⟩ := mem_image.mp he'
    have h1 := (tri d1 hd1).1
    have h2 := (tri d2 hd2).1
    dsimp only at h
    rw [show d1 = d2 by omega]
  · intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    have h1 := (tri d hd).1
    exact mem_image.mpr ⟨b d, mem_image_of_mem b hd, by dsimp only; omega⟩
  · rw [cE]
    exact small
  · rw [cE]
    omega

/-- **Sixteen one-hit steps are never deficient.** In the open window `(x, x + 3N)`, a family
of at most 16 steps, each with exactly one multiple in the middle band, has at least as many
marks as steps. The aligned step `N` with middle hit `x + 2N` is allowed. -/
theorem window_one_mid_sixteen (W : Window x N S M) (b : ℕ → ℕ) (deficit : M.card < S.card)
    (small : S.card ≤ 16) (one : ∀ d ∈ S, OneMid x N d (b d)) : False := by
  have bs := window_band_sum N x M
  by_cases al : N ∈ S ∧ (b N : ℝ) = x + 2*N
  · -- the aligned step: drop it and its middle hit `x + 2N`, which no other step uses
    obtain ⟨hN, hbN⟩ := al
    have single : ∀ d ∈ S.erase N, CenterSingle x N d (b d) := by
      intro d hd
      obtain ⟨ne, hd⟩ := mem_erase.mp hd
      obtain ⟨o1, o2, o3, o4⟩ := one d hd
      exact ⟨o1, o2, o3, o4, fun h => ne h.1⟩
    have midN : b N ∈ midBand x N M := by
      obtain ⟨o1, o2, o3, -⟩ := one N hN
      have hx := W.left
      have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      exact mem_filter.mpr ⟨(W.marks _).mpr ⟨by linarith, by linarith, N, hN, o1⟩, o2, o3⟩
    have sub : (S.erase N).image b ⊆ (midBand x N M).erase (b N) := by
      intro z hz
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
      have t := window_center_triple W (mem_of_mem_erase hd) (single d hd)
      refine mem_erase.mpr ⟨fun e => ?_, t.2.2.1⟩
      have lft := (mem_filter.mp t.2.1).2
      rw [Nat.cast_sub t.1] at lft
      have dN : (d : ℝ) ≤ N := Nat.cast_le.mpr (W.steps d (mem_of_mem_erase hd)).2
      have hb : (b d : ℝ) = x + 2*N := by rw [e]; exact hbN
      have : (d : ℝ) = N := by linarith
      exact (mem_erase.mp hd).1 (by exact_mod_cast this)
    have c1 := card_le_card sub
    rw [card_erase_of_mem midN] at c1
    have c2 := card_erase_of_mem hN
    have m1 : 1 ≤ (midBand x N M).card := card_pos.mpr ⟨_, midN⟩
    exact window_center_sixteen W b (erase_subset N S) single (by omega) (by omega)
  · have single : ∀ d ∈ S, CenterSingle x N d (b d) := by
      intro d hd
      obtain ⟨o1, o2, o3, o4⟩ := one d hd
      refine ⟨o1, o2, o3, o4, fun h => al ?_⟩
      obtain ⟨rfl, h2⟩ := h
      exact ⟨hd, h2⟩
    have sub : S.image b ⊆ midBand x N M := by
      intro z hz
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
      exact (window_center_triple W hd (single d hd)).2.2.1
    have c1 := card_le_card sub
    exact window_center_sixteen W b (subset_refl S) single small (by omega)

end Window

end F3Book

#print axioms F3Book.sort_five
#print axioms F3Book.three_nested
#print axioms F3Book.fiber_length
#print axioms F3Book.fiber_edges_le
#print axioms F3Book.fiber_complete
#print axioms F3Book.fiber_cells
#print axioms F3Book.fiber_single
#print axioms F3Book.fiber_rows_le
#print axioms F3Book.fiber_inner
#print axioms F3Book.fiber_complete_inner
#print axioms F3Book.fiber_five_inner
#print axioms F3Book.fiber_collisions
#print axioms F3Book.fiber_pairs_le
#print axioms F3Book.fiber_cells_sum
#print axioms F3Book.fiber_rows_sum
#print axioms F3Book.fiber_sixteen
#print axioms F3Book.window_center_sixteen
#print axioms F3Book.window_one_mid_sixteen

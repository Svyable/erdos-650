import WindowBudget

/-! Long gaps outside the divisible rectangles. -/
set_option autoImplicit false
namespace WindowBudget
open Finset

variable {k N a : ℤ} {L M R D A : Marks} {E F : Edges}

def holes (E : Edges) (a : ℤ) (L M : Marks) : Edges :=
  (L ×ˢ M) \ ((part a L ×ˢ part a M) ∪ E)

lemma account (c : Cut N L M E) (a : ℤ) (S : Marks) (g : ℤ → ℤ)
    (maps : ∀ d : ℤ, a ∣ d → 0 < d → d ≤ N → g d ∈ S)
    (inj : Function.Injective g) :
    (part a L).card * (part a M).card + E.card + (holes E a L M).card ≤ L.card*M.card + S.card := by
  let P := part a L ×ˢ part a M
  have p : P ⊆ L ×ˢ M := product_subset_product (filter_subset _ _) (filter_subset _ _)
  have used : (P ∩ E).card ≤ S.card := by
    apply card_le_card_of_injOn (fun e => g (gap e))
    · intro e he
      obtain ⟨u,v⟩ := mem_inter.mp he
      obtain ⟨x,y⟩ := mem_product.mp u
      exact maps _ (Int.dvd_sub (mem_filter.mp y).2 (mem_filter.mp x).2) (c.size e v).1 (c.size e v).2
    · intro e he f hf eq
      exact c.unique _ (mem_inter.mp he).2 _ (mem_inter.mp hf).2 (inj eq)
  have t := card_union_add_card_inter P E
  have r := card_sdiff_add_card_eq_card (union_subset p c.inside)
  rw [card_product] at r
  rw [show P.card = _ from card_product (part a L) (part a M)] at t
  change (holes E a L M).card + (P ∪ E).card = L.card*M.card at r
  omega

/-- Match the first two and last two multiples across the window.
Each matched pair costs one extra cell per off-grid middle mark. -/
theorem outer_loss (w : Window k N a L M R) (c : Cut N L M E) (d : Cut N M R F)
    (inside : ∀ y ∈ M, k+N < y) (wide : 3*a < N) :
    2*M.card ≤ 2*(part a M).card + (holes E a L M).card + (holes F a M R).card := by
  have p := w.pos
  let x := (edge k a).2
  let z := (edge (k+3*N-1) a).1
  obtain ⟨_,xl,xh,_,dx⟩ := across k a p
  obtain ⟨zh,zl,_,dz,_⟩ := across (k+3*N-1) a p
  have bx : k < x ∧ x ≤ k+a := ⟨xl,xh⟩
  have bz : k+3*N-a ≤ z ∧ z < k+3*N := by
    have e := gap_edge (k+3*N-1) a
    unfold gap at e
    unfold z
    omega
  let U := M \ part a M
  let charge (l r y : ℤ) : ℤ × ℤ := if l+N < y then (l,y) else (y,r)
  let T := holes E a L M ∪ holes F a M R
  have valid (l r : ℤ) (hl : l ∈ L) (hr : r ∈ R) (far : l+2*N < r) :
      U.image (charge l r) ⊆ T := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨m,n⟩ := mem_sdiff.mp hy
    unfold charge
    split
    · refine mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_product.mpr ⟨hl,m⟩,?_⟩))
      intro g
      rcases mem_union.mp g with f|f
      · exact n (mem_product.mp f).2
      have h : y-l ≤ N := (c.size (l,y) f).2
      omega
    · refine mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_product.mpr ⟨m,hr⟩,?_⟩))
      intro g
      rcases mem_union.mp g with f|f
      · exact n (mem_product.mp f).1
      have h : r-y ≤ N := (d.size (y,r) f).2
      omega
  have one := valid x (z-a) (w.left x dx (by omega) (by omega))
    (w.right _ (Int.dvd_sub dz (dvd_refl a)) (by omega) (by omega)) (by omega)
  have two := valid (x+a) z (w.left _ (Int.dvd_add dx (dvd_refl a)) (by omega) (by omega))
    (w.right z dz (by omega) (by omega)) (by omega)
  have inj (l r : ℤ) (small : l ≤ k+N) : Set.InjOn (charge l r) U := by
    intro i hi j hj eq
    have h := inside i (mem_sdiff.mp hi).1
    have h' := inside j (mem_sdiff.mp hj).1
    unfold charge at eq
    split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega
  have dis : Disjoint (U.image (charge x (z-a))) (U.image (charge (x+a) z)) := by
    rw [disjoint_left]
    intro e he hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,eq⟩ := mem_image.mp hf
    have h := inside i (mem_sdiff.mp hi).1
    have h' := inside j (mem_sdiff.mp hj).1
    unfold charge at eq
    split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega
  have h := (card_le_card (union_subset one two)).trans (card_union_le (holes E a L M) (holes F a M R))
  rw [card_union_of_disjoint dis,card_image_of_injOn (inj x (z-a) (by omega)),
    card_image_of_injOn (inj (x+a) z (by omega))] at h
  have sz : U.card + (part a M).card = M.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

lemma span (w : Window k N a L M R) (four : 4 ≤ (part a M).card) : 3*a < N := by
  by_contra! small
  let Y := part a M
  have ne : Y.Nonempty := card_pos.mp (by change 0 < (part a M).card; omega)
  let u := Y.min' ne
  obtain ⟨mu,du⟩ := mem_filter.mp (show u ∈ part a M from min'_mem Y ne)
  have hu := (w.middle u du).mp mu
  have p := w.pos
  have sub : Y ⊆ {u,u+a,u+a+a} := by
    intro t ht
    have lo : u ≤ t := min'_le Y _ ht
    obtain ⟨mt,dt⟩ := mem_filter.mp ht
    have hi := (w.middle t dt).mp mt
    simp only [mem_insert,mem_singleton]
    by_contra! h
    have d := Int.dvd_sub dt du
    have := Int.le_of_dvd (by omega : 0 < t-u) d
    have d' := Int.dvd_sub d (dvd_refl a)
    have := Int.le_of_dvd (by omega : 0 < t-u-a) d'
    have := Int.le_of_dvd (by omega : 0 < t-u-a-a) (Int.dvd_sub d' (dvd_refl a))
    omega
  have h := card_le_card sub
  have := card_insert_le u ({u+a,u+a+a} : Marks)
  have := card_insert_le (u+a) ({u+a+a} : Marks)
  have := card_singleton (u+a+a)
  change 4 ≤ Y.card at four
  omega

theorem reinforced (w : Window k N a L M R) (c : Cut N L M E) (d : Cut N M R F)
    (inside : ∀ y ∈ M, k+N < y) (four : 4 ≤ (part a M).card) :
    10 + 2*M.card + E.card + F.card ≤ M.card*(L.card+R.card) := by
  have ne : (part a M).Nonempty := card_pos.mp (by omega)
  have loss := outer_loss w c d inside (span w four)
  obtain ⟨hx,hz,_⟩ := budgets w c d ne
  let u := (edge (k+N) a).2
  obtain ⟨_,lo,hi,_,du⟩ := across (k+N) a w.pos
  have left (b : ℤ) (db : a ∣ b) (bp : 0 < b) (bn : b ≤ N) : u-b ∈ part a L := by
    have ba := Int.le_of_dvd bp db
    unfold u
    exact mem_filter.mpr ⟨w.left _ (Int.dvd_sub du db) (by omega) (by omega),Int.dvd_sub du db⟩
  have inj : Function.Injective (fun b : ℤ => u-b) := by intro i j e; exact sub_right_injective e
  have h1 := account c a _ _ left inj
  have h2 := account d a _ _ left inj
  have m1 := Nat.mul_le_mul_left (part a L).card four
  have m2 := Nat.mul_le_mul_right (part a R).card four
  rw [Nat.mul_add, Nat.mul_comm M.card L.card]
  omega

theorem Data.outer_budget (h : Data k N D A) (ha : a ∈ D)
    (four : 4 ≤ (part a (bandM k N A)).card) :
    10 + 2*(bandM k N A).card + 2*D.card ≤
      (bandM k N A).card * ((bandL k N A).card + (bandR k N A).card) := by
  obtain ⟨⟨c,hc⟩,d,hd⟩ := h.cuts
  have t := reinforced (h.window ha) c d (fun _ hy => (mem_filter.mp hy).2.1) four
  rw [hc,hd] at t
  omega

/-- Six possible (active label count, middle band size) pairs remain. -/
theorem Data.residual (h : Data k N D A) (ha : a ∈ D) (marks : A.card ≤ 15)
    (labels : A.card ≤ D.card) (four : 4 ≤ (part a (bandM k N A)).card) :
    A.card = 15 ∧ ((D.card = 15 ∧ 5 ≤ (bandM k N A).card ∧ (bandM k N A).card ≤ 8) ∨
      (D.card = 16 ∧ ((bandM k N A).card = 6 ∨ (bandM k N A).card = 7))) := by
  have h1 := h.outer_budget ha four
  have h2 := band_count k N A
  have cap : ∀ m t : Fin 16, m.val+t.val ≤ 15 →
      10 + 2*m.val + 2*(m.val+t.val) ≤ m.val*t.val →
      m.val+t.val = 15 ∧ 5 ≤ m.val ∧ m.val ≤ 8 ∧ m.val*t.val ≤ 42+2*m.val ∧
        (42+2*m.val ≤ m.val*t.val → m.val=6 ∨ m.val=7) := by decide
  have := cap ⟨(bandM k N A).card,by omega⟩
    ⟨(bandL k N A).card+(bandR k N A).card,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  dsimp at this
  omega

theorem Data.fourteen (h : Data k N D A) (ha : a ∈ D) (marks : A.card ≤ 14)
    (labels : A.card ≤ D.card) : (part a (bandM k N A)).card ≤ 3 := by
  by_contra! bad
  have := h.residual ha (by omega) labels bad
  omega

end WindowBudget
#print axioms WindowBudget.outer_loss
#print axioms WindowBudget.reinforced
#print axioms WindowBudget.Data.outer_budget
#print axioms WindowBudget.Data.residual
#print axioms WindowBudget.Data.fourteen

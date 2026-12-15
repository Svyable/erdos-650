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
theorem outer_loss_tight (w : Window k N a L M R) (c : Cut N L M E) (d : Cut N M R F)
    (inside : ∀ y ∈ M, k+N < y) (wide : 3*a < N) :
    2*M.card ≤ 2*(part a M).card + (holes E a L M).card + (holes F a M R).card ∧
    (2*M.card = 2*(part a M).card + (holes E a L M).card + (holes F a M R).card →
      ∀ e ∈ holes E a L M ∪ holes F a M R, (e.1 ≤ k+N ∧ a ∣ e.1) ∨ (k+N < e.1 ∧ a ∣ e.2)) := by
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
  have sub := union_subset one two
  have h := card_le_card sub
  have upper : T.card ≤ (holes E a L M).card + (holes F a M R).card := card_union_le _ _
  rw [card_union_of_disjoint dis,card_image_of_injOn (inj x (z-a) (by omega)),
    card_image_of_injOn (inj (x+a) z (by omega))] at h
  have sz : U.card + (part a M).card = M.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  refine ⟨by omega,?_⟩
  intro tight pair extra
  change pair ∈ T at extra
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_union_of_disjoint dis,card_image_of_injOn (inj x (z-a) (by omega)),
      card_image_of_injOn (inj (x+a) z (by omega))]
    omega)
  rw [← eq] at extra
  change a ∣ x at dx
  have dx' := Int.dvd_add dx (dvd_refl a)
  change a ∣ z at dz
  have dz' := Int.dvd_sub dz (dvd_refl a)
  rcases mem_union.mp extra with e|e <;>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp e <;>
    have hli := inside i (mem_sdiff.mp hi).1 <;>
    unfold charge <;> split_ifs
  · exact Or.inl ⟨by dsimp; omega,dx⟩
  · exact Or.inr ⟨hli,dz'⟩
  · exact Or.inl ⟨by dsimp; omega,dx'⟩
  · exact Or.inr ⟨hli,dz⟩

theorem outer_loss (w : Window k N a L M R) (c : Cut N L M E) (d : Cut N M R F)
    (inside : ∀ y ∈ M, k+N < y) (wide : 3*a < N) :
    2*M.card ≤ 2*(part a M).card + (holes E a L M).card + (holes F a M R).card :=
  (outer_loss_tight w c d inside wide).1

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

theorem tight_budget (w : Window k N a L M R) (c : Cut N L M E) (d : Cut N M R F)
    (inside : ∀ y ∈ M, k+N < y) (four : 4 ≤ (part a M).card) :
    10 + 2*M.card + E.card + F.card ≤ M.card*(L.card+R.card) ∧
    (10 + 2*M.card + E.card + F.card = M.card*(L.card+R.card) →
      (part a L).card = 3 ∧ (part a R).card = 3 ∧
      (∀ e ∈ holes E a L M ∪ holes F a M R, (e.1 ≤ k+N ∧ a ∣ e.1) ∨ (k+N < e.1 ∧ a ∣ e.2))) := by
  have ne : (part a M).Nonempty := card_pos.mp (by omega)
  obtain ⟨loss,sat⟩ := outer_loss_tight w c d inside (span w four)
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
  refine ⟨by omega,fun _ => ⟨by omega,by omega,sat (by omega)⟩⟩

theorem reinforced (w : Window k N a L M R) (c : Cut N L M E) (d : Cut N M R F)
    (inside : ∀ y ∈ M, k+N < y) (four : 4 ≤ (part a M).card) :
    10 + 2*M.card + E.card + F.card ≤ M.card*(L.card+R.card) :=
  (tight_budget w c d inside four).1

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


/-- Equality would force all cross-residue cells at the two extreme
middle multiples. Alternating reflections then strictly decrease a mark. -/
theorem Data.tight_outer (h : Data k N D A) (ha : a ∈ D)
    (four : 4 ≤ (part a (bandM k N A)).card)
    (eq : 10 + 2*(bandM k N A).card + 2*D.card =
      (bandM k N A).card * ((bandL k N A).card + (bandR k N A).card)) :
    (bandL k N A).card = 3 ∧ (bandR k N A).card = 3 := by
  let L := bandL k N A
  let M := bandM k N A
  let R := bandR k N A
  let E := D.image (edge (k+N))
  let F := D.image (edge (k+2*N))
  obtain ⟨⟨c,hc⟩,d,hd⟩ := h.cuts
  have w := h.window ha
  have ap := w.pos
  have wide := span w four
  obtain ⟨xl,xr,sat⟩ := (tight_budget w c d
    (fun _ hy => (mem_filter.mp hy).2.1) four).2 (by rw [hc,hd]; omega)
  let u := (edge (k+N) a).2
  let v := (edge (k+2*N) a).1
  obtain ⟨_,lo,hi,_,du⟩ := across (k+N) a w.pos
  obtain ⟨hi',lo',_,dv,_⟩ := across (k+2*N) a w.pos
  have bu : k+N < u ∧ u ≤ k+N+a := ⟨lo,hi⟩
  have bv : k+2*N-a < v ∧ v ≤ k+2*N := by
    have e := gap_edge (k+2*N) a
    unfold gap at e
    unfold v
    omega
  change a ∣ u at du
  change a ∣ v at dv
  have hu : u ∈ M := (w.middle u du).mpr ⟨bu.1,by omega⟩
  have hv : v ∈ M := (w.middle v dv).mpr ⟨by omega,bv.2⟩
  let X := L \ part a L
  let Z := R \ part a R
  have up (x : ℤ) (hx : x ∈ X) : 2*v-x ∈ Z := by
    obtain ⟨l,n⟩ := mem_sdiff.mp hx
    have sl := (mem_filter.mp l).2.2
    have nd : ¬a ∣ x := fun e => n (mem_filter.mpr ⟨l,e⟩)
    have used : (x,v) ∈ E := by
      by_contra absent
      have hole : (x,v) ∈ holes E a L M := by
        refine mem_sdiff.mpr ⟨mem_product.mpr ⟨l,hv⟩,fun e => ?_⟩
        exact n (mem_product.mp ((mem_union.mp e).resolve_right absent)).1
      rcases sat (x,v) (mem_union.mpr (.inl hole)) with h'|h'
      · exact nd h'.2
      · exact (not_lt_of_ge sl) h'.1
    obtain ⟨b,hb,eb⟩ := mem_image.mp used
    have g := gap_edge (k+N) b
    rw [eb] at g
    change v-x = b at g
    have db := (across (k+N) b (h.bounds b hb).1).2.2.2.2
    rw [eb] at db
    change b ∣ v at db
    have p := h.bounds b hb
    have top : 2*v-x < k+3*N := by
      by_contra! big
      have bn : b = N := by omega
      rw [bn] at hb db
      apply h.active hb
      rw [show v = k+2*N by omega] at db
      simpa using Int.dvd_sub db (Int.dvd_mul_left 2 N)
    have div : b ∣ 2*v-x := by rw [show 2*v-x=v+b by omega]; exact Int.dvd_add db (dvd_refl b)
    have r : 2*v-x ∈ R := (h.window hb).right _ div (by omega) top
    refine mem_sdiff.mpr ⟨r,fun m => nd ?_⟩
    have dup : a ∣ 2*v := by rw [show 2*v = v+v by omega]; exact Int.dvd_add dv dv
    simpa using Int.dvd_sub dup (mem_filter.mp m).2
  have down (z : ℤ) (hz : z ∈ Z) : 2*u-z ∈ X := by
    obtain ⟨r,n⟩ := mem_sdiff.mp hz
    have sr := (mem_filter.mp r).2.1
    have nd : ¬a ∣ z := fun e => n (mem_filter.mpr ⟨r,e⟩)
    have used : (u,z) ∈ F := by
      by_contra absent
      have hole : (u,z) ∈ holes F a M R := by
        refine mem_sdiff.mpr ⟨mem_product.mpr ⟨hu,r⟩,fun e => ?_⟩
        exact n (mem_product.mp ((mem_union.mp e).resolve_right absent)).2
      rcases sat (u,z) (mem_union.mpr (.inr hole)) with h'|h'
      · exact (not_lt_of_ge h'.1) bu.1
      · exact nd h'.2
    obtain ⟨b,hb,eb⟩ := mem_image.mp used
    have g := gap_edge (k+2*N) b
    rw [eb] at g
    change z-u = b at g
    have db := (across (k+2*N) b (h.bounds b hb).1).2.2.2.1
    rw [eb] at db
    change b ∣ u at db
    have p := h.bounds b hb
    have div : b ∣ 2*u-z := by rw [show 2*u-z=u-b by omega]; exact Int.dvd_sub db (dvd_refl b)
    have l : 2*u-z ∈ L := (h.window hb).left _ div (by omega) (by omega)
    refine mem_sdiff.mpr ⟨l,fun m => nd ?_⟩
    have dup : a ∣ 2*u := by rw [show 2*u = u+u by omega]; exact Int.dvd_add du du
    simpa using Int.dvd_sub dup (mem_filter.mp m).2
  have nil : ¬ X.Nonempty := by
    intro ne
    have descent : X.min' ne ≤ 2*u-(2*v-X.min' ne) := min'_le X _ (down _ (up _ (min'_mem X ne)))
    omega
  have nil' : ¬ Z.Nonempty := fun ⟨z,hz⟩ => nil ⟨_,down z hz⟩
  have sx : X.card + (part a L).card = L.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have sz : Z.card + (part a R).card = R.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have : ¬ 0 < X.card := fun e => nil (card_pos.mp e)
  have : ¬ 0 < Z.card := fun e => nil' (card_pos.mp e)
  change (part a L).card = 3 at xl
  change (part a R).card = 3 at xr
  change L.card = 3 ∧ R.card = 3
  omega

/-- Four middle multiples can only survive after deletion of the
exceptional label, and then only with six or seven middle marks. -/
theorem Data.only_aligned_counts (h : Data k N D A) (ha : a ∈ D) (marks : A.card ≤ 15)
    (labels : A.card ≤ D.card) (four : 4 ≤ (part a (bandM k N A)).card) :
    A.card = 15 ∧ D.card = 15 ∧
      ((bandM k N A).card = 6 ∨ (bandM k N A).card = 7) := by
  have h1 := h.outer_budget ha four
  have h2 := band_count k N A
  obtain ⟨sz,opts⟩ := h.residual ha marks labels four
  have strict : 10 + 2*(bandM k N A).card + 2*D.card <
      (bandM k N A).card * ((bandL k N A).card + (bandR k N A).card) := by
    apply lt_of_le_of_ne h1
    intro e
    obtain ⟨l,r⟩ := h.tight_outer ha four e
    rw [l,r] at e
    omega
  have cap : ∀ m t : Fin 16, m.val+t.val ≤ 15 →
      40 + 2*m.val < m.val*t.val →
      (m.val = 6 ∨ m.val = 7) ∧ m.val*t.val ≤ 42+2*m.val := by decide
  have := cap ⟨(bandM k N A).card,by omega⟩
    ⟨(bandL k N A).card+(bandR k N A).card,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  dsimp at this
  omega

theorem Data.regular_sixteen (h : Data k N D A) (ha : a ∈ D) (marks : A.card ≤ 15)
    (labels : A.card < D.card) : (part a (bandM k N A)).card ≤ 3 := by
  by_contra! bad
  have := h.only_aligned_counts ha marks labels.le bad
  omega

end WindowBudget
#print axioms WindowBudget.Data.tight_outer
#print axioms WindowBudget.Data.only_aligned_counts
#print axioms WindowBudget.Data.regular_sixteen
#print axioms WindowBudget.outer_loss
#print axioms WindowBudget.reinforced
#print axioms WindowBudget.Data.outer_budget
#print axioms WindowBudget.Data.residual
#print axioms WindowBudget.Data.fourteen

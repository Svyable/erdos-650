import WindowBudget

/-! A label with four middle hits forces too many marks on one grid.
The other labels can be recovered from pairs of marks off that grid,
apart from a short explicit list of half-integral ratios. -/
set_option autoImplicit false
namespace WindowBudget
open Finset
variable {k N a b : ℤ} {D A : Marks}

def outside (a : ℤ) (A : Marks) := A.filter (fun x => ¬ a ∣ x)

def readGap (a N g : ℤ) := if a ∣ g ∨ N < g then g/2 else g

def pool (a N : ℤ) (S : Marks) :=
  (S.offDiag.filter (fun p => p.1 < p.2)).image (fun p => readGap a N (p.2-p.1))

lemma pool_size (a N : ℤ) (S : Marks) :
    2 * (pool a N S).card ≤ S.card*S.card-S.card := by
  let U := S.offDiag.filter (fun p => p.1 < p.2)
  let V := S.offDiag.filter (fun p => ¬ p.1 < p.2)
  have uv : U.card ≤ V.card := by
    apply card_le_card_of_injOn Prod.swap
    · intro p hp
      obtain ⟨m,lt⟩ := mem_filter.mp hp
      obtain ⟨x,y,ne⟩ := mem_offDiag.mp m
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨y,x,ne.symm⟩,not_lt_of_ge lt.le⟩
    · exact Prod.swap_injective.injOn
  have sum : U.card + V.card = S.card*S.card-S.card := by
    unfold U V
    rw [card_filter_add_card_filter_not,offDiag_card]
  have sz : (pool a N S).card ≤ U.card := card_image_le
  omega

lemma Data.decode (h : Data k N D A) (hb : b ∈ D) :
    b ∈ pool a N (outside a A) ∨ a ∣ b ∨ (a ∣ 2*b ∧ 3*N ≤ 4*b) := by
  obtain ⟨p,q⟩ := h.bounds b hb
  obtain ⟨_,l,u,_,dv⟩ := across k b p
  let x := (edge k b).2
  change k < x at l
  change x ≤ k+b at u
  change b ∣ x at dv
  have top : x+2*b < k+3*N := by
    by_contra! t
    have e : b=N := by omega
    subst b
    exact h.active hb (by rw [show k=x-N by omega]; exact Int.dvd_sub dv (dvd_refl N))
  have dx := Int.dvd_add dv (dvd_refl b)
  have dy : b ∣ x+2*b := Int.dvd_add dv (Int.dvd_mul_left 2 b)
  have m0 := h.covers b hb x dv l (by omega)
  have m1 := h.covers b hb _ dx (by omega) (by omega)
  have m2 := h.covers b hb _ dy (by omega) top
  by_cases ab : a ∣ b
  · exact .inr (.inl ab)
  have sep (y : ℤ) (ay : a ∣ y) : ¬ a ∣ y+b := by
    intro az
    exact ab (by simpa using Int.dvd_sub az ay)
  have usePair {y z : ℤ} (my : y ∈ A) (mz : z ∈ A) (ny : ¬ a ∣ y) (nz : ¬ a ∣ z)
      (lt : y < z) (e : readGap a N (z-y) = b) : b ∈ pool a N (outside a A) :=
    mem_image.mpr ⟨(y,z),mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨my,ny⟩,mem_filter.mpr ⟨mz,nz⟩,lt.ne⟩,lt⟩,e⟩
  have one : readGap a N b = b := if_neg (by exact fun t => t.elim ab (not_lt_of_ge q))
  have two (t : a ∣ 2*b ∨ N < 2*b) : readGap a N (2*b) = b := by
    rw [readGap,if_pos t]; omega
  by_cases mid : a ∣ x+b
  · have n0 : ¬ a ∣ x := fun ax => sep x ax mid
    have n2 : ¬ a ∣ x+2*b := by rw [show x+2*b=x+b+b by omega]; exact sep _ mid
    by_cases t : a ∣ 2*b ∨ N < 2*b
    · exact .inl (usePair m0 m2 n0 n2 (by omega) (by rw [show x+2*b-x=2*b by omega,two t]))
    have lo : 2*b ≤ N := le_of_not_gt (fun r => t (.inr r))
    have m3 := h.covers b hb _ (Int.dvd_add dy (dvd_refl b)) (by omega) (by omega)
    have n3 : ¬ a ∣ x+2*b+b := fun r => t (.inl (by
      rw [show 2*b=x+2*b+b-(x+b) by omega]; exact Int.dvd_sub r mid))
    exact .inl (usePair m2 m3 n2 n3 (by omega) (by simpa using one))
  by_cases ax : a ∣ x
  · by_cases az : a ∣ x+2*b
    · by_cases t : 3*N ≤ 4*b
      · exact .inr (.inr ⟨by simpa using Int.dvd_sub az ax,t⟩)
      have m3 := h.covers b hb _ (Int.dvd_add dy (dvd_refl b)) (by omega) (by omega)
      exact .inl (usePair m1 m3 mid (sep _ az) (by omega) (by
        rw [show x+2*b+b-(x+b)=2*b by omega,two (.inl (by simpa using Int.dvd_sub az ax))]))
    exact .inl (usePair m1 m2 mid az (by omega) (by rw [show x+2*b-(x+b)=b by omega,one]))
  exact .inl (usePair m0 m1 ax mid (by omega) (by simpa using one))

lemma Data.grid_lower (h : Data k N D A) (ha : a ∈ D) (t : ℕ)
    (fit : (t : ℤ)*a < 3*N) : t ≤ (part a A).card := by
  have p := (h.bounds a ha).1
  obtain ⟨l,_,_,d,_⟩ := across k a p
  let x := (edge k a).1
  change x ≤ k at l
  change a ∣ x at d
  have hi : k < x+a := (across k a p).2.1
  rw [← card_range t]
  apply card_le_card_of_injOn (fun i : ℕ => x+((i:ℤ)+1)*a)
  · intro i hi'
    have up := Int.ofNat_lt.mpr (mem_range.mp hi')
    have lo := Int.mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ i+1 by omega) p.le
    have u := Int.mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ t by omega) p.le
    have dm := Int.dvd_add d (Int.dvd_mul_left ((i:ℤ)+1) a)
    exact mem_filter.mpr ⟨h.covers a ha (x+((i:ℤ)+1)*a) dm (by omega) (by omega),dm⟩
  · intro i _ j _ e
    dsimp only at e
    have := Int.eq_of_mul_eq_mul_right p.ne' (add_left_cancel e)
    omega

lemma Data.four (h : Data k N D A) (ha : a ∈ D)
    (many : 4 ≤ (part a (bandM k N A)).card) : 3*a<N ∧ 10 ≤ (part a A).card := by
  obtain ⟨⟨c,_⟩,d,_⟩ := h.cuts
  obtain ⟨l,r,_⟩ := budgets (h.window ha) c d (card_pos.mp (by omega))
  have size := band_count k N (part a A)
  have eqL : bandL k N (part a A) = part a (bandL k N A) := by
    ext; simp [part,bandL,and_assoc,and_left_comm,and_comm]
  have eqM : bandM k N (part a A) = part a (bandM k N A) := by
    ext; simp [part,bandM,and_assoc,and_left_comm,and_comm]
  have eqR : bandR k N (part a A) = part a (bandR k N A) := by
    ext; simp [part,bandR,and_assoc,and_comm]
  rw [eqL,eqM,eqR] at size
  refine ⟨?_,by omega⟩
  by_contra! bad
  have p := (h.bounds a ha).1
  obtain ⟨_,lo,_,_,dv⟩ := across (k+N) a p
  let u := (edge (k+N) a).2
  change k+N < u at lo
  change a ∣ u at dv
  have sub : part a (bandM k N A) ⊆ {u,u+a,u+2*a} := by
    intro y hy
    obtain ⟨m,dy⟩ := mem_filter.mp hy
    have yr := (mem_filter.mp m).2
    have up : u ≤ k+N+a := (across (k+N) a p).2.2.1
    have e0 : u ≤ y := by
      by_contra! v
      have := Int.le_of_dvd (by omega : 0 < u-y) (Int.dvd_sub dv dy)
      omega
    simp only [mem_insert,mem_singleton]
    by_cases h0 : y=u
    · exact Or.inl h0
    have := Int.le_of_dvd (by omega : 0 < y-u) (Int.dvd_sub dy dv)
    by_cases h1 : y=u+a
    · exact Or.inr (.inl h1)
    have := Int.le_of_dvd (by omega : 0 < y-(u+a)) (Int.dvd_sub dy (Int.dvd_add dv (dvd_refl a)))
    by_cases h2 : y=u+2*a
    · exact Or.inr (.inr h2)
    have := Int.le_of_dvd (by omega : 0 < y-(u+2*a))
      (Int.dvd_sub dy (Int.dvd_add dv (Int.dvd_mul_left 2 a)))
    omega
  have := card_le_card sub
  have := card_insert_le u ({u+a,u+2*a} : Marks)
  have := card_insert_le (u+a) ({u+2*a} : Marks)
  have := card_singleton (u+2*a)
  omega

def ratios (a N : ℤ) : Marks :=
  if 11*a < 3*N then {2,4,6,7,8,9,10}
  else if 7*a ≤ 2*N then {2,4,6,7} else {2,4,5,6}

set_option maxHeartbeats 800000 in
lemma ratio_mem (p : 0<a) (l : 3*a<N) (u : 3*N≤16*a)
    (bp : 0<b) (bq : b≤N) (e : a ∣ b ∨ (a ∣ 2*b ∧ 3*N≤4*b)) :
    ∃ i ∈ ratios a N, 2*b=i*a := by
  rcases e with ab|⟨ab,s⟩
  · obtain ⟨j,hj⟩ := ab
    rw [Int.mul_comm a j] at hj
    have lo : 0<j := by
      by_contra! t
      have := Int.mul_le_mul_of_nonneg_right t p.le
      omega
    have hi : j<6 := by
      by_contra! t
      have := Int.mul_le_mul_of_nonneg_right t p.le
      omega
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    refine ⟨2*j,?_,by rw [Int.mul_assoc,← hj]⟩
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> unfold ratios <;> split <;> try split
    all_goals simp only [mem_insert,mem_singleton]; omega
  · obtain ⟨j,hj⟩ := ab
    rw [Int.mul_comm a j] at hj
    have lo : 5≤j := by
      by_contra! t
      have := Int.mul_le_mul_of_nonneg_right (show j≤4 by omega) p.le
      omega
    have hi : j≤10 := by
      by_contra! t
      have := Int.mul_le_mul_of_nonneg_right (show 11≤j by omega) p.le
      omega
    refine ⟨j,?_,hj⟩
    have cases : j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold ratios <;> split <;> try split
    all_goals simp only [mem_insert,mem_singleton]; omega

theorem Data.sparse (h : Data k N D A) (ha : a ∈ D)
    (marks : A.card ≤ 15) (labels : A.card ≤ D.card) :
    (low : 3*a<N) : (part a A).card ≤ 9 := by
  by_contra! grid
  have sum : (part a A).card + (outside a A).card = A.card :=
    card_filter_add_card_filter_not (fun x => a ∣ x)
  have high : 3*N ≤ 16*a := by
    by_contra! nh
    have := h.grid_lower ha 16 nh
    omega
  let S := outside a A
  let T := (ratios a N).image (fun j => j*a/2)
  have sub : D ⊆ pool a N S ∪ T := by
    intro b hb
    rcases h.decode (a:=a) hb with m|e
    · exact mem_union_left _ m
    obtain ⟨p,q⟩ := h.bounds b hb
    obtain ⟨i,hi,eq⟩ := ratio_mem (h.bounds a ha).1 low high p q e
    exact mem_union_right _ (mem_image.mpr ⟨i,hi,by rw [← eq]; omega⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  have sz : T.card ≤ (ratios a N).card := card_image_le
  have pairs := pool_size a N S
  change (part a A).card + S.card = A.card at sum
  by_cases e : 11*a < 3*N
  · have := h.grid_lower ha 11 e
    have cap : (ratios a N).card ≤ 7 := by rw [ratios,if_pos e]; decide
    have cases : S.card=0 ∨ S.card=1 ∨ S.card=2 ∨ S.card=3 ∨ S.card=4 := by omega
    rcases cases with c|c|c|c|c <;> rw [c] at pairs sum <;> omega
  · have cap : (ratios a N).card ≤ 4 := by rw [ratios,if_neg e]; split <;> decide
    have cases : S.card=0 ∨ S.card=1 ∨ S.card=2 ∨ S.card=3 ∨ S.card=4 ∨ S.card=5 := by omega
    rcases cases with c|c|c|c|c|c <;> rw [c] at pairs sum <;> omega

theorem Data.step_lower (h : Data k N D A) (ha : a ∈ D)
    (marks : A.card ≤ 15) (labels : A.card ≤ D.card) : 3*N ≤ 10*a := by
  by_contra! fit
  have := (h.bounds a ha).1
  have := h.grid_lower ha 10 fit
  have := h.sparse ha marks labels (by omega)
  omega

theorem Data.at_most_three_of_fifteen (h : Data k N D A) (ha : a ∈ D)
    (marks : A.card ≤ 15) (labels : A.card ≤ D.card) :
    (part a (bandM k N A)).card ≤ 3 := by
  by_contra! bad
  obtain ⟨low,grid⟩ := h.four ha bad
  have := h.sparse ha marks labels low
  omega

end WindowBudget
#print axioms WindowBudget.Data.sparse
#print axioms WindowBudget.Data.step_lower
#print axioms WindowBudget.pool_size
#print axioms WindowBudget.Data.decode
#print axioms WindowBudget.Data.grid_lower
#print axioms WindowBudget.Data.four
#print axioms WindowBudget.ratio_mem
#print axioms WindowBudget.Data.at_most_three_of_fifteen

import FiveFour

open Finset
open scoped BigOperators
namespace F3RankClosure

noncomputable def rankFamily {m : ℕ} (P : Fin m→Row ℝ) (S : Finset (Fin m)) :
    Finset (Fin 4 × ℝ) := by
  classical
  exact S.biUnion (fun i=>rankMarks (P i))

theorem rankFamily_mono {m : ℕ} (P : Fin m→Row ℝ) {S T : Finset (Fin m)}
    (h : S⊆T) : rankFamily P S⊆rankFamily P T := by
  classical
  unfold rankFamily
  intro x hx
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨i,h hi,hx⟩

theorem rankFamily_reindex {m k : ℕ} (P : Fin m→Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2)) (S : Finset (Fin m)) (hc : S.card=k) :
    ∃ Q : Fin k→Row ℝ, Function.Injective (fun i=>(Q i).2) ∧
      rankFamily Q univ=rankFamily P S := by
  classical
  let e : Fin k ≃ ↥S := Fintype.equivOfCardEq (by simp [hc])
  let Q : Fin k→Row ℝ := fun i=>P (e i)
  refine ⟨Q,?_,?_⟩
  · intro i j he
    exact e.injective (Subtype.ext (hd he))
  · unfold rankFamily
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e i,(e i).property,hi⟩
    · rintro ⟨j,hj,hx⟩
      refine ⟨e.symm ⟨j,hj⟩,?_⟩
      change x∈rankMarks (P ((e (e.symm ⟨j,hj⟩) : ↥S):Fin m))
      simpa using hx

noncomputable def markDegree {m : ℕ} (P : Fin m→Row ℝ) (x : Fin 4×ℝ) : ℕ :=
  ((univ : Finset (Fin m)).filter (fun i=>x∈rankMarks (P i))).card

/-- If deleting any row retains the entire union cardinality, no hit has
a unique owner. -/
theorem degree_two_of_omit {m k : ℕ} (P : Fin m→Row ℝ)
    (hU : (rankFamily P univ).card≤k)
    (ho : ∀ i,(rankFamily P (univ.erase i)).card≥k) :
    ∀ x∈rankFamily P univ, 2 ≤ markDegree P x := by
  classical
  intro x hx
  have hei (i : Fin m) : rankFamily P (univ.erase i)=rankFamily P univ :=
    Finset.eq_of_subset_of_card_le (rankFamily_mono P (Finset.subset_univ _))
      (hU.trans (ho i))
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (show x∈(univ : Finset (Fin m)).biUnion
    (fun i=>rankMarks (P i)) from hx)
  have hjx : x∈rankFamily P (univ.erase i) := by rwa [hei]
  obtain ⟨j,hj,hjmark⟩ := Finset.mem_biUnion.mp (show x∈(univ.erase i).biUnion
    (fun i=>rankMarks (P i)) from hjx)
  change 1<((univ : Finset (Fin m)).filter (fun i=>x∈rankMarks (P i))).card
  exact Finset.one_lt_card.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
    j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjmark⟩,(Finset.mem_erase.mp hj).1.symm⟩

theorem rankFamily_degree_sum {m : ℕ} (P : Fin m→Row ℝ) :
    (∑ x∈rankFamily P univ,markDegree P x)=4*m := by
  classical
  let U := rankFamily P univ
  calc
    _ = ∑ x∈U,∑ i : Fin m,if x∈rankMarks (P i) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      unfold markDegree
      rw [←Finset.sum_filter]
      simp
    _ = ∑ i : Fin m,∑ x∈U,if x∈rankMarks (P i) then 1 else 0 := Finset.sum_comm
    _ = ∑ _i : Fin m,4 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_filter]
      have he : U.filter (fun x=>x∈rankMarks (P i))=rankMarks (P i) := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun hx=>⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩,hx⟩⟩
      rw [he]
      simp [rankMarks_card]
    _ = _ := by simp [mul_comm]

theorem degree_sum_rank {m : ℕ} (P : Fin m→Row ℝ) (r : Fin 4) :
    (∑ x∈(rankFamily P univ).filter (fun x=>x.1=r),markDegree P x)=m := by
  classical
  let U := (rankFamily P univ).filter (fun x=>x.1=r)
  calc
    _ = ∑ x∈U,∑ i : Fin m,if x∈rankMarks (P i) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      unfold markDegree
      rw [←Finset.sum_filter]
      simp
    _ = ∑ i : Fin m,∑ x∈U,if x∈rankMarks (P i) then 1 else 0 := Finset.sum_comm
    _ = ∑ _i : Fin m,1 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_filter]
      have he : U.filter (fun x=>x∈rankMarks (P i))={(r,atRank (P i) r)} := by
        ext x
        obtain ⟨s,y⟩ := x
        simp only [U,Finset.mem_filter,Finset.mem_singleton,Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_,hs⟩,hy⟩
          subst s
          exact ⟨rfl,(mem_rankMarks _ _ _).mp hy⟩
        · rintro ⟨hs,hy⟩
          subst s
          subst y
          have hmark := (mem_rankMarks (P i) r (atRank (P i) r)).mpr rfl
          exact ⟨⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hmark⟩,rfl⟩,hmark⟩
      rw [he]
      simp
    _ = _ := by simp

theorem six_four_tagged (P : Fin 6→Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2)) :
    14≤(rankFamily P univ).card := by
  classical
  by_contra h
  have hU : (rankFamily P univ).card≤13 := by omega
  have ho (i : Fin 6) : 13≤(rankFamily P (univ.erase i)).card := by
    obtain ⟨Q,hQ,he⟩ := rankFamily_reindex (k:=5) P hd (univ.erase i)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; decide)
    rw [←he]
    exact five_four_tagged Q hQ
  have hLow := (ho 0).trans (Finset.card_le_card (rankFamily_mono P (Finset.subset_univ _)))
  have hg := degree_two_of_omit P hU ho
  have hsum : 2*(rankFamily P univ).card≤4*6 := by
    calc
      _ = ∑ _x∈rankFamily P univ,2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hg
      _ = _ := rankFamily_degree_sum P
  omega

theorem seven_four_tagged (P : Fin 7→Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2)) :
    15≤(rankFamily P univ).card := by
  classical
  by_contra h
  have hU : (rankFamily P univ).card≤14 := by omega
  have ho (i : Fin 7) : 14≤(rankFamily P (univ.erase i)).card := by
    obtain ⟨Q,hQ,he⟩ := rankFamily_reindex (k:=6) P hd (univ.erase i)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; decide)
    rw [←he]
    exact six_four_tagged Q hQ
  have hLow := (ho 0).trans (Finset.card_le_card (rankFamily_mono P (Finset.subset_univ _)))
  have hg := degree_two_of_omit P hU ho
  have hEq (x : Fin 4×ℝ) (hx : x∈rankFamily P univ) : markDegree P x=2 := by
    by_contra hn
    have hgt : 2 < markDegree P x := by have := hg x hx; omega
    have hsum : (∑ _x∈rankFamily P univ,2)<∑ y∈rankFamily P univ,markDegree P y :=
      Finset.sum_lt_sum hg ⟨x,hx,hgt⟩
    rw [rankFamily_degree_sum] at hsum
    simp at hsum
    omega
  have hr := degree_sum_rank P 0
  have he : (∑ x∈(rankFamily P univ).filter (fun x=>x.1=0),markDegree P x)=
      ∑ _x∈(rankFamily P univ).filter (fun x=>x.1=0),2 := by
    exact Finset.sum_congr rfl (fun x hx=>hEq x (Finset.mem_filter.mp hx).1)
  rw [he] at hr
  simp at hr
  omega

theorem window_rank_inj {m : ℕ} (L R : ℝ) (P : Fin m → Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2))
    (hpos : ∀ i,0<(P i).2)
    (hleft : ∀ i,L<(P i).1 ∧ (P i).1-(P i).2≤L)
    (hright : ∀ i,(P i).1+3*(P i).2<R ∧ R≤(P i).1+4*(P i).2) :
    ((rankFamily P univ).image Prod.snd).card=(rankFamily P univ).card := by
  classical
  have hi : Set.InjOn (fun a : Fin 4 × ℝ=>a.2) (↑(rankFamily P univ) : Set (Fin 4 × ℝ)) := by
    rintro ⟨r,x⟩ hx ⟨s,y⟩ hy he
    change (r,x) ∈ rankFamily P univ at hx
    change (s,y) ∈ rankFamily P univ at hy
    unfold rankFamily at hx hy
    obtain ⟨i,_,hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,_,hyj⟩ := Finset.mem_biUnion.mp hy
    have hm : atRank (P i) r=atRank (P j) s :=
      ((mem_rankMarks (P i) r x).mp hxi).symm.trans
        (he.trans ((mem_rankMarks (P j) s y).mp hyj))
    have hrs : r=s := by
      by_cases hij : i=j
      · subst j
        unfold atRank at hm
        have h0 : ((r.val:ℝ)-s.val)*(P i).2=0 := by linear_combination hm
        have h1 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt (hpos i))
        exact Fin.ext (by exact_mod_cast (sub_eq_zero.mp h1))
      · rcases lt_or_gt_of_ne (fun he=>hij (hd he)) with h|h
        · apply Fin.ext
          exact F3CommonRank.shared_rank (n:=4) (hpos i) h r.isLt s.isLt
            (hleft i).2 (hleft j).1 (by exact_mod_cast (hright i).2)
            (by norm_num; exact (hright j).1) hm
        · apply Fin.ext
          symm
          exact F3CommonRank.shared_rank (n:=4) (hpos j) h s.isLt r.isLt
            (hleft j).2 (hleft i).1 (by exact_mod_cast (hright j).2)
            (by norm_num; exact (hright i).1) hm.symm
    exact Prod.ext hrs he
  exact Finset.card_image_of_injOn hi

/-- Six exactly four-hit real rows in a common window need 14 marks. -/
theorem six_four_window (L R : ℝ) (P : Fin 6→Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2))
    (hpos : ∀ i,0<(P i).2)
    (hleft : ∀ i,L<(P i).1 ∧ (P i).1-(P i).2≤L)
    (hright : ∀ i,(P i).1+3*(P i).2<R ∧ R≤(P i).1+4*(P i).2) :
    14≤((rankFamily P univ).image Prod.snd).card := by
  rw [window_rank_inj L R P hd hpos hleft hright]
  exact six_four_tagged P hd

/-- Seven exactly four-hit real rows in a common window need 15 marks. -/
theorem seven_four_window (L R : ℝ) (P : Fin 7→Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2))
    (hpos : ∀ i,0<(P i).2)
    (hleft : ∀ i,L<(P i).1 ∧ (P i).1-(P i).2≤L)
    (hright : ∀ i,(P i).1+3*(P i).2<R ∧ R≤(P i).1+4*(P i).2) :
    15≤((rankFamily P univ).image Prod.snd).card := by
  rw [window_rank_inj L R P hd hpos hleft hright]
  exact seven_four_tagged P hd

def witness6 (i : Fin 6) : Row ℤ := ![(7,19),(1,22),(7,16),(7,20),(13,14),(13,17)] i
def witness7 (i : Fin 7) : Row ℤ := ![(13,17),(7,23),(1,26),(7,20),(7,24),(13,18),(13,21)] i

theorem witness6_card :
    (((univ : Finset (Fin 6)).biUnion (fun i=>rankMarks (witness6 i))).image Prod.snd).card=14 := by
  decide +kernel
theorem witness7_card :
    (((univ : Finset (Fin 7)).biUnion (fun i=>rankMarks (witness7 i))).image Prod.snd).card=15 := by
  decide +kernel

theorem witness6_lattice :
    Function.Injective (fun i=>(witness6 i).2) ∧
    ∀ i,0<(witness6 i).2 ∧ (witness6 i).2≤23 ∧
      0<(witness6 i).1 ∧ (witness6 i).1-(witness6 i).2≤0 ∧
      (witness6 i).1+3*(witness6 i).2<69 ∧ 69≤(witness6 i).1+4*(witness6 i).2 ∧
      (witness6 i).2 ∣ (522873+(witness6 i).1) := by
  decide +kernel
theorem witness7_lattice :
    Function.Injective (fun i=>(witness7 i).2) ∧
    ∀ i,0<(witness7 i).2 ∧ (witness7 i).2≤27 ∧
      0<(witness7 i).1 ∧ (witness7 i).1-(witness7 i).2≤0 ∧
      (witness7 i).1+3*(witness7 i).2<81 ∧ 81≤(witness7 i).1+4*(witness7 i).2 ∧
      (witness7 i).2 ∣ (9709673+(witness7 i).1) := by
  decide +kernel

end F3RankClosure

#print axioms F3RankClosure.rankFamily_reindex
#print axioms F3RankClosure.degree_two_of_omit
#print axioms F3RankClosure.rankFamily_degree_sum
#print axioms F3RankClosure.degree_sum_rank
#print axioms F3RankClosure.six_four_tagged
#print axioms F3RankClosure.seven_four_tagged
#print axioms F3RankClosure.window_rank_inj
#print axioms F3RankClosure.six_four_window
#print axioms F3RankClosure.seven_four_window
#print axioms F3RankClosure.witness6_card
#print axioms F3RankClosure.witness7_card
#print axioms F3RankClosure.witness6_lattice
#print axioms F3RankClosure.witness7_lattice

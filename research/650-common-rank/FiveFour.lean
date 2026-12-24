import RankClosure

open Finset
open scoped BigOperators
namespace F3RankClosure

abbrev Row (K : Type*) := K × K

def atRank {K : Type*} [Semiring K] (p : Row K) (r : Fin 4) : K :=
  p.1+(r.val:K)*p.2

def rankMarks {K : Type*} [Semiring K] [DecidableEq K] (p : Row K) :
    Finset (Fin 4 × K) :=
  univ.image (fun r=> (r,atRank p r))

theorem mem_rankMarks {K : Type*} [Semiring K] [DecidableEq K]
    (p : Row K) (r : Fin 4) (x : K) :
    (r,x)∈rankMarks p ↔ x=atRank p r := by
  unfold rankMarks
  constructor
  · intro h
    obtain ⟨s,_,he⟩ := Finset.mem_image.mp h
    cases he
    rfl
  · intro h
    subst x
    exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩

theorem rankMarks_card {K : Type*} [Semiring K] [DecidableEq K] (p : Row K) :
    (rankMarks p).card=4 := by
  unfold rankMarks
  rw [Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
  simp

theorem two_ranks_determine (p q : Row ℝ) {r s : Fin 4} (hne : r≠s)
    (hr : atRank p r=atRank q r) (hs : atRank p s=atRank q s) : p=q := by
  have hrs : (r.val:ℝ)≠s.val := by exact_mod_cast (fun h=>hne (Fin.ext h))
  have hh : ((r.val:ℝ)-s.val)*(p.2-q.2)=0 := by
    unfold atRank at hr hs
    linear_combination hr-hs
  have hd : p.2=q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hrs))
  apply Prod.ext
  · unfold atRank at hr
    rw [hd] at hr
    linarith
  · exact hd

theorem rankMarks_pair (p q : Row ℝ) (hne : p.2≠q.2) :
    (rankMarks p ∩ rankMarks q).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  rintro ⟨r,x⟩ hx ⟨s,y⟩ hy
  obtain ⟨hpx,hqx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hpy,hqy⟩ := Finset.mem_inter.mp hy
  have h1 := (mem_rankMarks p r x).mp hpx
  have h2 := (mem_rankMarks q r x).mp hqx
  have h3 := (mem_rankMarks p s y).mp hpy
  have h4 := (mem_rankMarks q s y).mp hqy
  by_cases hrs : r=s
  · subst s
    exact Prod.ext rfl (h1.trans h3.symm)
  · exact False.elim (hne (congrArg Prod.snd (two_ranks_determine p q hrs
      (h1.symm.trans h2) (h3.symm.trans h4))))

def ratRow (p : Row ℚ) : Row ℝ := (p.1,p.2)

theorem ratRow_eval (p : Row ℚ) (r : Fin 4) :
    atRank (ratRow p) r=(atRank p r:ℝ) := by
  simp [ratRow,atRank]

def joinRow (p q : Row ℚ) (r s : Fin 4) : Row ℚ :=
  let d := (atRank q s-atRank p r)/((s.val:ℚ)-r.val)
  (atRank p r-(r.val:ℚ)*d,d)

theorem joinRow_matches (p q : Row ℚ) {r s : Fin 4} (hne : r≠s) :
    atRank (joinRow p q r s) r=atRank p r ∧
    atRank (joinRow p q r s) s=atRank q s := by
  have h : (s.val:ℚ)≠r.val := by exact_mod_cast (fun he=>hne (Fin.ext he.symm))
  constructor
  · simp [joinRow,atRank]
  · unfold joinRow
    simp only [atRank]
    field_simp [sub_ne_zero.mpr h]
    ring

def ranks : List (Fin 4) := [0,1,2,3]

theorem mem_ranks (r : Fin 4) : r∈ranks := by fin_cases r <;> decide

def grow (S : List (Row ℚ)) : List (List (Row ℚ)) :=
  S.flatMap fun p => S.flatMap fun q =>
    ranks.flatMap fun r => ranks.flatMap fun s =>
      if r=s then [] else
      let z := joinRow p q r s
      if z.2 ∈ S.map Prod.snd then [] else [z::S]

theorem grow_mem {S : List (Row ℚ)} {p q : Row ℚ} {r s : Fin 4}
    (hp : p∈S) (hq : q∈S) (hrs : r≠s)
    (hn : (joinRow p q r s).2∉S.map Prod.snd) :
    joinRow p q r s::S∈grow S := by
  unfold grow
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,?_⟩⟩
  exact List.mem_flatMap.mpr ⟨r,mem_ranks r,List.mem_flatMap.mpr
    ⟨s,mem_ranks s,by simp [hrs,hn]⟩⟩

def seed (t : Fin 4) : List (Row ℚ) := [(0,0), (-(t.val:ℚ),1)]
def gen1 (t : Fin 4) := grow (seed t)
def gen2 (t : Fin 4) := (gen1 t).flatMap grow
def gen3 (t : Fin 4) := (gen2 t).flatMap grow

def rationalUnion (S : List (Row ℚ)) : Finset (Fin 4 × ℚ) :=
  S.toFinset.biUnion rankMarks

-- Four small, finite ordered-rank certificates. The computation is by
-- kernel reduction of the exact rational arithmetic and mark counts.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_gen3_bound (t : Fin 4) : ∀ S∈gen3 t,13≤(rationalUnion S).card := by
  fin_cases t <;> decide

/-- Exact closure invariant: known rows are precisely the realized list. -/
def Represents (P : Fin 5 → Row ℝ) (C : Finset (Fin 5)) (S : List (Row ℚ)) : Prop :=
  (∀ i∈C,∃ z∈S,P i=ratRow z) ∧ (∀ z∈S,∃ i∈C,P i=ratRow z)

noncomputable def family (P : Fin 5 → Row ℝ) (C : Finset (Fin 5)) :
    Finset (Fin 4 × ℝ) := by
  classical
  exact C.biUnion (fun i=>rankMarks (P i))

theorem reconstruct_one (P : Fin 5 → Row ℝ) (hd : Function.Injective (fun i=>(P i).2))
    (C : Finset (Fin 5)) (S : List (Row ℚ)) (hrep : Represents P C S)
    (j : Fin 5) (hj : j∉C) (hcross : 1<(rankMarks (P j) ∩ family P C).card) :
    ∃ T∈grow S,Represents P (insert j C) T := by
  classical
  obtain ⟨⟨r,x⟩,hx,⟨s,y⟩,hy,hxy⟩ := Finset.one_lt_card.mp hcross
  obtain ⟨hxj,hxC⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyj,hyC⟩ := Finset.mem_inter.mp hy
  obtain ⟨u,hu,hxu⟩ := Finset.mem_biUnion.mp hxC
  obtain ⟨v,hv,hyv⟩ := Finset.mem_biUnion.mp hyC
  have h1 := (mem_rankMarks (P j) r x).mp hxj
  have h2 := (mem_rankMarks (P j) s y).mp hyj
  have h3 := (mem_rankMarks (P u) r x).mp hxu
  have h4 := (mem_rankMarks (P v) s y).mp hyv
  have hrs : r≠s := by
    intro he
    subst s
    exact hxy (Prod.ext rfl (h1.trans h2.symm))
  obtain ⟨p,hp,hpu⟩ := hrep.1 u hu
  obtain ⟨q,hq,hqv⟩ := hrep.1 v hv
  let z := joinRow p q r s
  have hz : P j=ratRow z := by
    have hh := joinRow_matches p q hrs
    apply two_ranks_determine _ _ hrs
    · rw [ratRow_eval,hh.1,←ratRow_eval,←hpu]
      exact h1.symm.trans h3
    · rw [ratRow_eval,hh.2,←ratRow_eval,←hqv]
      exact h2.symm.trans h4
  have hn : z.2∉S.map Prod.snd := by
    intro hn
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hn
    obtain ⟨i,hi,hiw⟩ := hrep.2 w hw
    apply hj
    have hji : j=i := hd (by rw [hz,hiw]; simpa [ratRow] using congrArg (fun a : ℚ=>(a:ℝ)) he.symm)
    simpa [hji] using hi
  refine ⟨z::S,grow_mem hp hq hrs hn,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨z,List.mem_cons_self,hz⟩
    · obtain ⟨p,hp,he⟩ := hrep.1 i hi
      exact ⟨p,List.mem_cons_of_mem _ hp,he⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨j,Finset.mem_insert_self _ _,hz⟩
    · obtain ⟨i,hi,he⟩ := hrep.2 p hp
      exact ⟨i,Finset.mem_insert_of_mem hi,he⟩

theorem rationalUnion_le_of_rep (P : Fin 5 → Row ℝ) (C : Finset (Fin 5))
    (S : List (Row ℚ)) (hrep : Represents P C S) :
    (rationalUnion S).card≤(family P C).card := by
  classical
  let f (p : Fin 4 × ℚ) : Fin 4 × ℝ := (p.1,p.2)
  have hf : Function.Injective f := by
    rintro ⟨r,x⟩ ⟨s,y⟩ h
    have h1 : r=s := congrArg Prod.fst h
    have h2 : x=y := by exact_mod_cast (congrArg Prod.snd h)
    exact Prod.ext h1 h2
  have hsub : (rationalUnion S).image f⊆family P C := by
    intro a ha
    obtain ⟨⟨r,x⟩,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,hi,he⟩ := hrep.2 z (by simpa using hz)
    apply Finset.mem_biUnion.mpr
    refine ⟨i,hi,?_⟩
    change (r,(x:ℝ))∈rankMarks (P i)
    rw [he,mem_rankMarks,ratRow_eval]
    exact_mod_cast (mem_rankMarks z r x).mp hx
  rw [←Finset.card_image_of_injective (rationalUnion S) hf]
  exact Finset.card_le_card hsub

end F3RankClosure

#print axioms F3RankClosure.two_ranks_determine
#print axioms F3RankClosure.rankMarks_pair
#print axioms F3RankClosure.joinRow_matches
#print axioms F3RankClosure.all_gen3_bound
#print axioms F3RankClosure.reconstruct_one
#print axioms F3RankClosure.rationalUnion_le_of_rep

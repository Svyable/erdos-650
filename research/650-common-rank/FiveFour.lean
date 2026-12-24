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
    atRank (ratRow p) r=(atRank (K:=ℚ) p r:ℝ) := by
  simp [ratRow,atRank]

def joinRow (p q : Row ℚ) (r s : Fin 4) : Row ℚ :=
  let d := (atRank q s-atRank p r)/((s.val:ℚ)-r.val)
  (atRank p r-(r.val:ℚ)*d,d)

theorem joinRow_matches (p q : Row ℚ) {r s : Fin 4} (hne : r≠s) :
    atRank (joinRow p q r s) r=atRank p r ∧
    atRank (joinRow p q r s) s=atRank q s := by
  have h : (s.val:ℚ)≠r.val := by exact_mod_cast (fun he : s.val = r.val => hne (Fin.ext he.symm))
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

/-- A list evaluator avoids repeated quotient-level finite-set cardinality
checks during certificate replay. -/
def rationalMarksList (S : List (Row ℚ)) : List (Fin 4 × ℚ) :=
  S.flatMap (fun p=>ranks.map (fun r=>(r,atRank p r)))

theorem rationalMarksList_eq (S : List (Row ℚ)) :
    (rationalMarksList S).toFinset = rationalUnion S := by
  classical
  ext a
  simp only [List.mem_toFinset,rationalMarksList,List.mem_flatMap,List.mem_map,
    rationalUnion,Finset.mem_biUnion,rankMarks,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨p,hp,r,_,he⟩
    exact ⟨p,by simpa using hp,r,he⟩
  · rintro ⟨p,hp,r,he⟩
    exact ⟨p,by simpa using hp,r,mem_ranks r,he⟩

def checkRowList (S : List (Row ℚ)) : Bool :=
  decide (13≤(rationalMarksList S).dedup.length)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gen1_length (t : Fin 4) : (gen1 t).length=12 := by
  fin_cases t <;> decide +kernel

-- Shard by the third row (four seed ranks, twelve ordered third rows).
-- Boolean list checking avoids proof terms for every individual path.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_row_packet (t : Fin 4) (j : Fin 12) :
    ((grow ((gen1 t).getD j.val [])).flatMap grow).all checkRowList = true := by
  fin_cases t <;> fin_cases j <;> decide +kernel

theorem all_gen3_bound (t : Fin 4) : ∀ S∈gen3 t,13≤(rationalUnion S).card := by
  intro S hS
  obtain ⟨S2,h2,hS2⟩ := List.mem_flatMap.mp hS
  obtain ⟨S1,h1,hS1⟩ := List.mem_flatMap.mp h2
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h1
  let j : Fin 12 := ⟨i.val,by simpa only [gen1_length] using i.isLt⟩
  have he : (gen1 t).getD j.val []=S1 := by
    change (gen1 t).getD i.val []=S1
    rw [List.getD_eq_get i]
    exact hi
  have hb := third_row_packet t j
  rw [he] at hb
  have hmem : S∈(grow S1).flatMap grow := List.mem_flatMap.mpr ⟨S2,hS1,hS2⟩
  have hc : 13≤(rationalMarksList S).dedup.length :=
    of_decide_eq_true (List.all_eq_true.mp hb S hmem)
  rw [←rationalMarksList_eq,List.card_toFinset]
  exact hc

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
    have hji : j=i := hd (by
      change (P j).2 = (P i).2
      rw [hz,hiw]
      simpa [ratRow] using congrArg (fun a : ℚ=>(a:ℝ)) he.symm)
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
    have h2 : x=y := by
      have he : (x:ℝ)=(y:ℝ) := congrArg Prod.snd h
      exact_mod_cast he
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
#print axioms F3RankClosure.rationalMarksList_eq
#print axioms F3RankClosure.gen1_length
#print axioms F3RankClosure.third_row_packet
#print axioms F3RankClosure.all_gen3_bound
#print axioms F3RankClosure.reconstruct_one
#print axioms F3RankClosure.rationalUnion_le_of_rep

namespace F3RankClosure

/-- Affine change of coordinates fixes the seed line to zero and scales
the difference of the other line's slopes to one. It preserves all marks
rank by rank. -/
theorem five_four_tagged (P : Fin 5 → Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2)) :
    13≤(family P univ).card := by
  classical
  by_contra hn
  have ht : (family P univ).card≤12 := by omega
  obtain ⟨u,v,huv,⟨⟨t,x⟩,hx⟩⟩ := five_four_seed (fun i=>rankMarks (P i))
    (fun i=>rankMarks_card (P i)) ht
  have hmeet := ((mem_rankMarks (P u) t x).mp (Finset.mem_inter.mp hx).1).symm.trans
    ((mem_rankMarks (P v) t x).mp (Finset.mem_inter.mp hx).2)
  let D := (P v).2-(P u).2
  have hD : D≠0 := sub_ne_zero.mpr (fun he=>huv ((hd he).symm))
  let Q (i : Fin 5) : Row ℝ := (((P i).1-(P u).1)/D,((P i).2-(P u).2)/D)
  let f (a : Fin 4 × ℝ) : Fin 4 × ℝ := (a.1,(a.2-atRank (P u) a.1)/D)
  have hQ (i : Fin 5) (r : Fin 4) :
      atRank (Q i) r=(atRank (P i) r-atRank (P u) r)/D := by
    simp only [Q,atRank,div_eq_mul_inv]
    ring
  have hf : Function.Injective f := by
    rintro ⟨r,a⟩ ⟨s,b⟩ he
    have hr : r=s := congrArg Prod.fst he
    subst s
    have h2 : (a-atRank (P u) r)/D=(b-atRank (P u) r)/D := congrArg Prod.snd he
    have h3 := (div_eq_div_iff hD hD).mp h2
    have h4 := mul_right_cancel₀ hD h3
    exact Prod.ext rfl (by linarith)
  have hImage : (family P univ).image f=family Q univ := by
    ext a
    rcases a with ⟨r,y⟩
    constructor
    · intro ha
      obtain ⟨⟨s,x⟩,hx,he⟩ := Finset.mem_image.mp ha
      obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
      apply Finset.mem_biUnion.mpr
      refine ⟨i,hi,?_⟩
      have hs : s=r := congrArg Prod.fst he
      subst s
      have he2 : (x-atRank (P u) r)/D=y := congrArg Prod.snd he
      rw [mem_rankMarks,hQ,←(mem_rankMarks (P i) r x).mp hxi]
      exact he2.symm
    · intro ha
      obtain ⟨i,hi,hyi⟩ := Finset.mem_biUnion.mp ha
      refine Finset.mem_image.mpr ⟨(r,atRank (P i) r),?_,?_⟩
      · exact Finset.mem_biUnion.mpr ⟨i,hi,(mem_rankMarks (P i) r _).mpr rfl⟩
      · change (r,(atRank (P i) r-atRank (P u) r)/D)=(r,y)
        apply Prod.ext (show r=r by rfl)
        change (atRank (P i) r-atRank (P u) r)/D=y
        rw [←hQ]
        exact ((mem_rankMarks (Q i) r y).mp hyi).symm
  have hQt : (family Q univ).card≤12 := by
    rw [←hImage,Finset.card_image_of_injective _ hf]
    exact ht
  have hdQ : Function.Injective (fun i=>(Q i).2) := by
    intro i j he
    change ((P i).2-(P u).2)/D=((P j).2-(P u).2)/D at he
    have h := mul_right_cancel₀ hD ((div_eq_div_iff hD hD).mp he)
    exact hd (by linarith)
  have hQu : Q u=ratRow (0,0) := by simp [Q,ratRow]
  have hQv : Q v=ratRow (-(t.val:ℚ),1) := by
    have hh : (P v).1-(P u).1=-(t.val:ℝ)*D := by
      unfold atRank at hmeet
      dsimp [D]
      linarith
    apply Prod.ext
    · simp only [Q,ratRow,Prod.fst]
      rw [hh]
      push_cast
      field_simp [hD]
    · simp only [Q,ratRow,Prod.snd,Rat.cast_one]
      exact div_self hD
  let C0 : Finset (Fin 5) := {u,v}
  have hc0 : C0.card=2 := Finset.card_pair huv
  have hr0 : Represents Q C0 (seed t) := by
    constructor
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ⟨(0,0),by simp [seed],hQu⟩
      · have he : i=v := Finset.mem_singleton.mp hi
        subst i
        exact ⟨(-(t.val:ℚ),1),by simp [seed],hQv⟩
    · intro z hz
      simp only [seed,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact ⟨u,by simp [C0],hQu⟩
      · exact ⟨v,by simp [C0],hQv⟩
  have extnd (C : Finset (Fin 5)) (S : List (Row ℚ)) (hr : Represents Q C S)
      (hlo : 2≤C.card) (hhi : C.card≤4) :
      ∃ j∉C, ∃ T∈grow S, Represents Q (insert j C) T := by
    obtain ⟨j,hj,hc⟩ := five_four_extend (fun i=>rankMarks (Q i))
      (fun i=>rankMarks_card (Q i)) (fun i j he=>rankMarks_pair (Q i) (Q j) (fun h=>he (hdQ h)))
      hQt C hlo hhi
    obtain ⟨T,hT,hrep⟩ := reconstruct_one Q hdQ C S hr j hj hc
    exact ⟨j,hj,T,hT,hrep⟩
  obtain ⟨i1,hi1,S1,hS1,hr1⟩ := extnd C0 (seed t) hr0 (by omega) (by omega)
  let C1 := insert i1 C0
  have hC1 : C1.card=3 := by simp [C1,Finset.card_insert_of_notMem hi1,hc0]
  obtain ⟨i2,hi2,S2,hS2,hr2⟩ := extnd C1 S1 hr1 (by omega) (by omega)
  let C2 := insert i2 C1
  have hC2 : C2.card=4 := by simp [C2,Finset.card_insert_of_notMem hi2,hC1]
  obtain ⟨i3,hi3,S3,hS3,hr3⟩ := extnd C2 S2 hr2 (by omega) (by omega)
  let C3 := insert i3 C2
  have hC3 : C3.card=5 := by simp [C3,Finset.card_insert_of_notMem hi3,hC2]
  have hC3full : C3=univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hC3])
  have hgen : S3∈gen3 t := List.mem_flatMap.mpr
    ⟨S2,List.mem_flatMap.mpr ⟨S1,hS1,hS2⟩,hS3⟩
  have hl := all_gen3_bound t S3 hgen
  have hu := rationalUnion_le_of_rep Q C3 S3 hr3
  rw [hC3full] at hu
  omega

/-- Actual common open interval, independently phased real progressions.
All rows have exactly four hits, and the steps are distinct. -/
theorem five_four_window (L R : ℝ) (P : Fin 5 → Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2))
    (hpos : ∀ i,0<(P i).2)
    (hleft : ∀ i,L<(P i).1 ∧ (P i).1-(P i).2≤L)
    (hright : ∀ i,(P i).1+3*(P i).2<R ∧ R≤(P i).1+4*(P i).2) :
    13≤((family P univ).image Prod.snd).card := by
  classical
  have htag := five_four_tagged P hd
  have hi : Set.InjOn (fun a : Fin 4 × ℝ=>a.2) (↑(family P univ) : Set (Fin 4 × ℝ)) := by
    rintro ⟨r,x⟩ hx ⟨s,y⟩ hy he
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
  rw [Finset.card_image_of_injOn hi]
  exact htag

def witness (i : Fin 5) : Row ℚ :=
  ![(50,100),(50,102),(46,104),(47,103),(54,98)] i

theorem witness_card :
    (((univ : Finset (Fin 5)).biUnion (fun i=>rankMarks (witness i))).image Prod.snd).card=13 := by
  decide +kernel

theorem witness_window (i : Fin 5) :
    0<(witness i).2 ∧ (witness i).2≤133 ∧
    0<(witness i).1 ∧ (witness i).1-(witness i).2≤0 ∧
    (witness i).1+3*(witness i).2<399 ∧ 399≤(witness i).1+4*(witness i).2 := by
  fin_cases i <;> norm_num [witness]

theorem witness_steps : Function.Injective (fun i=>(witness i).2) := by decide

end F3RankClosure

#print axioms F3RankClosure.five_four_tagged
#print axioms F3RankClosure.five_four_window
#print axioms F3RankClosure.witness_card
#print axioms F3RankClosure.witness_window
#print axioms F3RankClosure.witness_steps

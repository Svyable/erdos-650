import FiveFourCore

open Finset
open scoped BigOperators
namespace F3RankClosure

/-- Integer rows are rescaled by six on each growth step. Every nonzero
rank difference divides six, so no rational normalization is needed. -/
def scaleRow (p : Row ℤ) : Row ℤ := (6*p.1,6*p.2)

def decodeRow (k : ℤ) (p : Row ℤ) : Row ℚ :=
  ((p.1:ℚ)/(k:ℚ),(p.2:ℚ)/(k:ℚ))

def intJoin (p q : Row ℤ) (r s : Fin 4) : Row ℤ :=
  let d := 6*(atRank q s-atRank p r)/((s.val:ℤ)-r.val)
  (6*atRank p r-(r.val:ℤ)*d,d)

theorem decodeRow_scale (k : ℤ) (hk : k≠0) (p : Row ℤ) :
    decodeRow (6*k) (scaleRow p)=decodeRow k p := by
  have hk' : (k:ℚ)≠0 := by exact_mod_cast hk
  apply Prod.ext <;> simp [decodeRow,scaleRow] <;> field_simp [hk']

theorem decodeRow_eval (k : ℤ) (p : Row ℤ) (r : Fin 4) :
    atRank (decodeRow k p) r=(atRank (K:=ℤ) p r:ℚ)/(k:ℚ) := by
  simp [decodeRow,atRank,div_eq_mul_inv]
  ring

theorem intJoin_matches (p q : Row ℤ) {r s : Fin 4} (hrs : r≠s) :
    atRank (intJoin p q r s) r=6*atRank p r ∧
    atRank (intJoin p q r s) s=6*atRank q s := by
  have hdiv : ((s.val:ℤ)-r.val) ∣ (6:ℤ) := by
    fin_cases r <;> fin_cases s <;> simp_all
  let d := 6*(atRank q s-atRank p r)/((s.val:ℤ)-r.val)
  have hh : d*((s.val:ℤ)-r.val)=6*(atRank q s-atRank p r) :=
    Int.ediv_mul_cancel (dvd_mul_of_dvd_left hdiv _)
  constructor
  · change (6*atRank p r-(r.val:ℤ)*d)+(r.val:ℤ)*d=_
    ring
  · change (6*atRank p r-(r.val:ℤ)*d)+(s.val:ℤ)*d=_
    linear_combination hh

theorem rational_two_ranks_determine (p q : Row ℚ) {r s : Fin 4} (hne : r≠s)
    (hr : atRank p r=atRank q r) (hs : atRank p s=atRank q s) : p=q := by
  have hrs : (r.val:ℚ)≠s.val := by exact_mod_cast (fun h=>hne (Fin.ext h))
  have hh : ((r.val:ℚ)-s.val)*(p.2-q.2)=0 := by
    unfold atRank at hr hs
    linear_combination hr-hs
  have hd : p.2=q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hrs))
  apply Prod.ext
  · unfold atRank at hr
    rw [hd] at hr
    linarith
  · exact hd

theorem decode_intJoin (k : ℤ) (hk : k≠0) (p q : Row ℤ) {r s : Fin 4}
    (hrs : r≠s) :
    decodeRow (6*k) (intJoin p q r s)=joinRow (decodeRow k p) (decodeRow k q) r s := by
  have hk' : (k:ℚ)≠0 := by exact_mod_cast hk
  have h := intJoin_matches p q hrs
  have h' := joinRow_matches (decodeRow k p) (decodeRow k q) hrs
  apply rational_two_ranks_determine _ _ hrs
  · rw [h'.1,decodeRow_eval,decodeRow_eval,h.1]
    push_cast
    field_simp [hk']
  · rw [h'.2,decodeRow_eval,decodeRow_eval,h.2]
    push_cast
    field_simp [hk']

theorem joinRow_swap (p q : Row ℚ) {r s : Fin 4} (hrs : r≠s) :
    joinRow p q r s=joinRow q p s r := by
  apply rational_two_ranks_determine _ _ hrs
  · rw [(joinRow_matches p q hrs).1,(joinRow_matches q p hrs.symm).2]
  · rw [(joinRow_matches p q hrs).2,(joinRow_matches q p hrs.symm).1]

def intGrow (S : List (Row ℤ)) : List (List (Row ℤ)) :=
  S.flatMap fun p => S.flatMap fun q =>
    ranks.flatMap fun r=>ranks.flatMap fun s=>
      if r<s then
        let z:=intJoin p q r s
        if z.2 ∈ (S.map scaleRow).map Prod.snd then [] else [z::S.map scaleRow]
      else []

theorem intGrow_lift_direct (k : ℤ) (hk : k≠0) (S : List (Row ℤ))
    (p q : Row ℤ) (hp : p∈S) (hq : q∈S) (r s : Fin 4) (hrs : r<s)
    (hn : (joinRow (decodeRow k p) (decodeRow k q) r s).2∉
      (S.map (decodeRow k)).map Prod.snd) :
    ∃ T∈intGrow S,T.map (decodeRow (6*k))=
      joinRow (decodeRow k p) (decodeRow k q) r s::S.map (decodeRow k) := by
  let z:=intJoin p q r s
  have hdec : decodeRow (6*k) z=joinRow (decodeRow k p) (decodeRow k q) r s :=
    decode_intJoin k hk p q (ne_of_lt hrs)
  have hnot : z.2∉(S.map scaleRow).map Prod.snd := by
    intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    obtain ⟨b,hb,hba⟩ := List.mem_map.mp ha
    apply hn
    refine List.mem_map.mpr ⟨decodeRow k b,List.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    rw [←hdec,←decodeRow_scale k hk b,hba]
    exact congrArg (fun v : ℤ=>(v:ℚ)/((6*k:ℤ):ℚ)) he
  refine ⟨z::S.map scaleRow,?_,?_⟩
  · unfold intGrow
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,
      List.mem_flatMap.mpr ⟨r,mem_ranks r,List.mem_flatMap.mpr
        ⟨s,mem_ranks s,by
          rw [if_pos hrs]
          change z::S.map scaleRow ∈ (if z.2 ∈ (S.map scaleRow).map Prod.snd then [] else [z::S.map scaleRow])
          rw [if_neg hnot]
          exact List.mem_cons_self⟩⟩⟩⟩
  · simp only [List.map_cons,List.map_map,hdec]
    congr 1
    exact List.map_congr_left (fun a _=>decodeRow_scale k hk a)

theorem intGrow_complete (k : ℤ) (hk : k≠0) (S : List (Row ℤ))
    (T : List (Row ℚ)) (hT : T∈grow (S.map (decodeRow k))) :
    ∃ V∈intGrow S,V.map (decodeRow (6*k))=T := by
  unfold grow at hT
  obtain ⟨p,hp,hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨q,hq,hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨r,_,hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨s,_,hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨pi,hpi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨qi,hqi,rfl⟩ := List.mem_map.mp hq
  by_cases he : r=s
  · simp [he] at hT
  simp only [if_neg he] at hT
  by_cases hn : (joinRow (decodeRow k pi) (decodeRow k qi) r s).2 ∈
      (S.map (decodeRow k)).map Prod.snd
  · simp only [if_pos hn,List.not_mem_nil] at hT
  have hT' : T=joinRow (decodeRow k pi) (decodeRow k qi) r s::S.map (decodeRow k) := by
    simpa only [if_neg hn,List.mem_singleton] using hT
  rw [hT']
  rcases lt_or_gt_of_ne he with hrs|hrs
  · exact intGrow_lift_direct k hk S pi qi hpi hqi r s hrs hn
  · rw [joinRow_swap _ _ he]
    apply intGrow_lift_direct k hk S qi pi hqi hpi s r hrs
    rw [joinRow_swap _ _ (Ne.symm he)]
    exact hn

def intSeed (t : Fin 4) : List (Row ℤ) := [(0,0),(-(t.val:ℤ),1)]
def intGen1 (t : Fin 4) := intGrow (intSeed t)
def intGen2 (t : Fin 4) := (intGen1 t).flatMap intGrow
def intGen3 (t : Fin 4) := (intGen2 t).flatMap intGrow

def intMarksList (S : List (Row ℤ)) : List (Fin 4 × ℤ) :=
  S.flatMap (fun p=>ranks.map (fun r=>(r,atRank p r)))

def checkIntRows (S : List (Row ℤ)) : Bool := decide (13≤(intMarksList S).dedup.length)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intGen1_length (t : Fin 4) : (intGen1 t).length=6 := by
  fin_cases t <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem int_third_packet (t : Fin 4) (j : Fin 6) :
    ((intGrow ((intGen1 t).getD j.val [])).flatMap intGrow).all checkIntRows = true := by
  fin_cases t <;> fin_cases j <;> decide +kernel

theorem int_gen3_bound (t : Fin 4) (S : List (Row ℤ)) (hS : S∈intGen3 t) :
    13≤(intMarksList S).dedup.length := by
  obtain ⟨S2,h2,hS2⟩ := List.mem_flatMap.mp hS
  obtain ⟨S1,h1,hS1⟩ := List.mem_flatMap.mp h2
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h1
  let j : Fin 6 := ⟨i.val,by simpa only [intGen1_length] using i.isLt⟩
  have he : (intGen1 t).getD j.val []=S1 := by
    change (intGen1 t).getD i.val []=S1
    rw [List.getD_eq_get (intGen1 t) [] i]
    exact hi
  have hb := int_third_packet t j
  rw [he] at hb
  have hmem : S∈(intGrow S1).flatMap intGrow := List.mem_flatMap.mpr ⟨S2,hS1,hS2⟩
  exact of_decide_eq_true (List.all_eq_true.mp hb S hmem)

theorem decode_mark_card (k : ℤ) (hk : k≠0) (S : List (Row ℤ)) :
    (rationalUnion (S.map (decodeRow k))).card=(intMarksList S).dedup.length := by
  classical
  let f (a : Fin 4 × ℤ) : Fin 4 × ℚ := (a.1,(a.2:ℚ)/(k:ℚ))
  have hf : Function.Injective f := by
    rintro ⟨r,a⟩ ⟨s,b⟩ h
    have he : r=s := congrArg Prod.fst h
    have h2 : (a:ℚ)/(k:ℚ)=(b:ℚ)/(k:ℚ) := congrArg Prod.snd h
    have hk' : (k:ℚ)≠0 := by exact_mod_cast hk
    have hh := mul_right_cancel₀ hk' ((div_eq_div_iff hk' hk').mp h2)
    exact Prod.ext he (by exact_mod_cast hh)
  have hlist : rationalMarksList (S.map (decodeRow k))=(intMarksList S).map f := by
    simp only [rationalMarksList,intMarksList,List.flatMap_map,List.map_flatMap]
    apply congrArg (fun g : Row ℤ → List (Fin 4 × ℚ)=>S.flatMap g)
    funext p
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,f,decodeRow_eval]
  have himg : ((intMarksList S).map f).toFinset=(intMarksList S).toFinset.image f := by
    ext x
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
  rw [←rationalMarksList_eq,hlist,himg,Finset.card_image_of_injective _ hf,List.card_toFinset]

theorem all_gen3_bound (t : Fin 4) : ∀ S∈gen3 t,13≤(rationalUnion S).card := by
  intro S hS
  obtain ⟨S2,h2,hS2⟩ := List.mem_flatMap.mp hS
  obtain ⟨S1,h1,hS1⟩ := List.mem_flatMap.mp h2
  have hseed : (intSeed t).map (decodeRow 1)=seed t := by
    simp [intSeed,seed,decodeRow]
  have h1' : S1∈grow ((intSeed t).map (decodeRow 1)) := by rwa [hseed]
  obtain ⟨V1,hV1,he1⟩ := intGrow_complete 1 (by decide) (intSeed t) S1 h1'
  have h2' : S2∈grow (V1.map (decodeRow 6)) := by
    rw [show V1.map (decodeRow 6)=S1 by exact he1]
    exact hS1
  obtain ⟨V2,hV2,he2⟩ := intGrow_complete 6 (by decide) V1 S2 h2'
  have h3' : S∈grow (V2.map (decodeRow 36)) := by
    rw [show V2.map (decodeRow 36)=S2 by exact he2]
    exact hS2
  obtain ⟨V3,hV3,he3⟩ := intGrow_complete 36 (by decide) V2 S h3'
  have hgen : V3∈intGen3 t := List.mem_flatMap.mpr
    ⟨V2,List.mem_flatMap.mpr ⟨V1,hV1,hV2⟩,hV3⟩
  rw [←he3,decode_mark_card _ (by decide)]
  exact int_gen3_bound t V3 hgen


/-- Sharp tagged mark bound for arbitrary real affine rows with five distinct slopes. -/
theorem five_four_tagged (P : Fin 5 → Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2)) :
    13≤(family P univ).card := five_four_tagged_of_table all_gen3_bound P hd

/-- Sharp real-window bound for five exactly four-hit progression rows. -/
theorem five_four_window (L R : ℝ) (P : Fin 5 → Row ℝ)
    (hd : Function.Injective (fun i=>(P i).2))
    (hpos : ∀ i,0<(P i).2)
    (hleft : ∀ i,L<(P i).1 ∧ (P i).1-(P i).2≤L)
    (hright : ∀ i,(P i).1+3*(P i).2<R ∧ R≤(P i).1+4*(P i).2) :
    13≤((family P univ).image Prod.snd).card :=
  five_four_window_of_table all_gen3_bound L R P hd hpos hleft hright

end F3RankClosure

#print axioms F3RankClosure.decodeRow_scale
#print axioms F3RankClosure.intJoin_matches
#print axioms F3RankClosure.decode_intJoin
#print axioms F3RankClosure.intGrow_complete
#print axioms F3RankClosure.intGen1_length
#print axioms F3RankClosure.int_third_packet
#print axioms F3RankClosure.int_gen3_bound
#print axioms F3RankClosure.decode_mark_card
#print axioms F3RankClosure.all_gen3_bound
#print axioms F3RankClosure.five_four_tagged
#print axioms F3RankClosure.five_four_window

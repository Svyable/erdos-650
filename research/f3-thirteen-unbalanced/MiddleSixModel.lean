import Regular
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

/-! Ranked reflection rows for genuine (3,6,3) cut geometries. Adapted
from the balanced model in PR #33 and its count adapter. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650Twelve.MiddleSixRank

abbrev Triple := Nat × Nat × Nat

def leftCount (A : List Triple) : Nat := (A.filter fun p => decide (p.1 < 3)).length
def rightCount (A : List Triple) : Nat := (A.filter fun p => decide (9 ≤ p.2.2)).length

def pick (g : Nat → Option Nat) (t : Nat) (L : List Nat) : List Triple :=
  L.filterMap fun i => (g i).map fun z => (i,t,z)

def genRow (t : Nat) : List Nat → Nat → List (List Triple)
  | [], _ => [[]]
  | i::L, cap =>
      genRow t L cap ++ ((List.range cap).filter fun z => decide (t<z ∧ (i<3 ∨ 9≤z))).flatMap
        (fun z => (genRow t L z).map (fun P => (i,t,z)::P))

theorem mem_pick {g : Nat → Option Nat} {t : Nat} {L : List Nat} {p : Triple} :
    p ∈ pick g t L ↔ p.1∈L ∧ p.2.1=t ∧ g p.1=some p.2.2 := by
  rcases p with ⟨i,j,z⟩
  unfold pick
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,h⟩
    cases he : g v with
    | none => simp [he] at h
    | some w =>
      simp [he] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨hv,rfl,he⟩
  · rintro ⟨hi,rfl,hz⟩
    exact ⟨i,hi,by simp [hz]⟩

theorem genRow_complete (g : Nat → Option Nat) (t : Nat) (L : List Nat) (cap : Nat)
    (hv : ∀ i∈L, ∀ z, g i=some z → t<z ∧ z<cap ∧ (i<3 ∨ 9≤z))
    (hp : L.Pairwise (fun i j => ∀ z w, g i=some z → g j=some w → w<z)) :
    pick g t L ∈ genRow t L cap := by
  induction L generalizing cap with
  | nil => simp [genRow,pick]
  | cons i L ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hp
    have hrest : ∀ j∈L, ∀ z, g j=some z → t<z ∧ z<cap ∧ (j<3 ∨ 9≤z) :=
      fun j hj => hv j (by simp [hj])
    cases he : g i with
    | none =>
      have hP : pick g t (i::L)=pick g t L := by simp [pick,he]
      rw [hP]
      apply List.mem_append.mpr
      exact Or.inl (ih cap hrest htail)
    | some z =>
      have hP : pick g t (i::L)=(i,t,z)::pick g t L := by simp [pick,he]
      rw [hP]
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_flatMap.mpr
      obtain ⟨hz,hcap,hs⟩ := hv i (by simp) z he
      refine ⟨z,List.mem_filter.mpr ⟨List.mem_range.mpr hcap,by simp [hz,hs]⟩,?_⟩
      apply List.mem_map.mpr
      refine ⟨pick g t L,ih z ?_ htail,rfl⟩
      intro j hj w hw
      obtain ⟨h1,_,h3⟩ := hrest j hj w hw
      exact ⟨h1,hhead j hj z w he hw,h3⟩


noncomputable def coord (A : Finset ℤ) (i : Nat) : ℤ :=
  if h : i<A.card then A.orderEmbOfFin rfl ⟨i,h⟩ else 0

theorem coord_strict (A : Finset ℤ) (i j : Nat) (hij : i<j) (hj : j<A.card) :
    coord A i<coord A j := by
  have hi : i<A.card := by omega
  rw [coord,dif_pos hi,coord,dif_pos hj]
  exact (A.orderEmbOfFin rfl).strictMono hij

theorem coord_mem (A : Finset ℤ) (i : Nat) (hi : i<A.card) : coord A i∈A := by
  rw [coord,dif_pos hi]
  exact Finset.orderEmbOfFin_mem _ _ _

theorem coord_surj (A : Finset ℤ) (a : ℤ) (ha : a∈A) :
    ∃ i, i<A.card ∧ coord A i=a := by
  let j : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨a,ha⟩
  refine ⟨j.val,j.isLt,?_⟩
  rw [coord,dif_pos j.isLt,← Finset.coe_orderIsoOfFin_apply]
  change ((A.orderIsoOfFin rfl) ((A.orderIsoOfFin rfl).symm ⟨a,ha⟩) : A).val=a
  rw [OrderIso.apply_symm_apply]

/-- A global rank coordinate for the actual (3,6,3) profile. -/
structure Coordinates (L M R : Finset ℤ) where
  x : Nat → ℤ
  strict : ∀ i j, i<j → j<12 → x i<x j
  left_mem : ∀ i, i<3 → x i∈L
  mid_mem : ∀ i, 3≤i → i<9 → x i∈M
  right_mem : ∀ i, 9≤i → i<12 → x i∈R
  left_surj : ∀ a∈L, ∃ i<3,x i=a
  mid_surj : ∀ a∈M, ∃ i,3≤i ∧ i<9 ∧ x i=a
  right_surj : ∀ a∈R, ∃ i,9≤i ∧ i<12 ∧ x i=a

noncomputable def coordinates {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card=3) (hM : M.card=6) (hR : R.card=3) :
    Coordinates L M R := by
  let x (i : Nat) := if i<3 then coord L i else if i<9 then coord M (i-3) else coord R (i-9)
  have hl : ∀ i, i<3 → x i∈L := by
    intro i hi
    simp only [x,if_pos hi]
    exact coord_mem _ _ (by omega)
  have hm : ∀ i, 3≤i → i<9 → x i∈M := by
    intro i hi hj
    simp only [x,if_neg (show ¬i<3 by omega),if_pos hj]
    exact coord_mem _ _ (by omega)
  have hr : ∀ i, 9≤i → i<12 → x i∈R := by
    intro i hi hj
    simp only [x,if_neg (show ¬i<3 by omega),if_neg (show ¬i<9 by omega)]
    exact coord_mem _ _ (by omega)
  refine ⟨x,?_,hl,hm,hr,?_,?_,?_⟩
  · intro i j hij hj
    by_cases hi : i<3
    · by_cases hj' : j<3
      · simp only [x,if_pos hi,if_pos hj']
        exact coord_strict _ _ _ hij (by omega)
      · by_cases hj'' : j<9
        · exact h.LM _ (hl _ hi) _ (hm _ (by omega) hj'')
        · have hmn : M.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨a,ha⟩ := hmn
          exact (h.LM _ (hl _ hi) a ha).trans (h.MR a ha _ (hr _ (by omega) hj))
    · by_cases hi' : i<9
      · by_cases hj' : j<9
        · simp only [x,if_neg hi,if_neg (show ¬j<3 by omega),if_pos hi',if_pos hj']
          exact coord_strict _ _ _ (by omega) (by omega)
        · exact h.MR _ (hm _ (by omega) hi') _ (hr _ (by omega) hj)
      · simp only [x,if_neg hi,if_neg hi',if_neg (show ¬j<3 by omega),if_neg (show ¬j<9 by omega)]
        exact coord_strict _ _ _ (by omega) (by omega)
  · intro a ha
    obtain ⟨i,hi,he⟩ := coord_surj L a ha
    refine ⟨i,by omega,?_⟩
    simp [x,show i<3 by omega,he]
  · intro a ha
    obtain ⟨i,hi,he⟩ := coord_surj M a ha
    refine ⟨i+3,by omega,by omega,?_⟩
    simp [x,show ¬i+3<3 by omega,show i+3<9 by omega,he]
  · intro a ha
    obtain ⟨i,hi,he⟩ := coord_surj R a ha
    refine ⟨i+9,by omega,by omega,?_⟩
    simp [x,show ¬i+9<3 by omega,show ¬i+9<9 by omega,he]

theorem coord_inj {L M R : Finset ℤ} (C : Coordinates L M R)
    {i j : Nat} (hi : i<12) (hj : j<12) (he : C.x i=C.x j) : i=j := by
  by_cases h : i<j
  · have hh := C.strict _ _ h hj
    omega
  · by_cases hh : j<i
    · have h' := C.strict _ _ hh hi
      omega
    · omega

theorem coord_lt {L M R : Finset ℤ} (C : Coordinates L M R)
    {i j : Nat} (hi : i<12) (_hj : j<12) (he : C.x i<C.x j) : i<j := by
  by_contra hn
  rcases Nat.lt_or_eq_of_le (show j≤i by omega) with h|h
  · have hh := C.strict _ _ h hi
    omega
  · rw [h] at he
    omega

theorem union_surj {L M R : Finset ℤ} (C : Coordinates L M R) (a : ℤ) (ha : a∈L∪M∪R) :
    ∃ i<12,C.x i=a := by
  rcases Finset.mem_union.mp ha with ha|ha
  · rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨i,hi,he⟩ := C.left_surj a ha
      exact ⟨i,by omega,he⟩
    · obtain ⟨i,hi,hj,he⟩ := C.mid_surj a ha
      exact ⟨i,by omega,he⟩
  · obtain ⟨i,hi,hj,he⟩ := C.right_surj a ha
    exact ⟨i,hj,he⟩

/-- An actual reflection triple must carry both outer edges when present.
A middle-middle-only triple is never included. -/
def Good (x : Nat → ℤ) (E F : Finset Edge) (i t z : Nat) : Prop :=
  i<t ∧ 3≤t ∧ t<9 ∧ t<z ∧ z<12 ∧ (i<3 ∨ 9≤z) ∧
  x i+x z=2*x t ∧ (i<3 → (x i,x t)∈E) ∧ (9≤z → (x t,x z)∈F)

theorem good_unique {L M R : Finset ℤ} (C : Coordinates L M R) (E F : Finset Edge)
    {i t z w : Nat} (hz : Good C.x E F i t z) (hw : Good C.x E F i t w) : z=w := by
  obtain ⟨_,_,_,_,hz12,_,hze,_,_⟩ := hz
  obtain ⟨_,_,_,_,hw12,_,hwe,_,_⟩ := hw
  exact coord_inj C hz12 hw12 (by omega)

noncomputable def chosen (x : Nat → ℤ) (E F : Finset Edge) (t i : Nat) : Option Nat :=
  open Classical in
  if h : ∃ z,Good x E F i t z then some (Classical.choose h) else none

theorem chosen_good {x : Nat → ℤ} {E F : Finset Edge} {t i z : Nat}
    (he : chosen x E F t i=some z) : Good x E F i t z := by
  classical
  unfold chosen at he
  split at he
  · rename_i h
    have hh := Classical.choose_spec h
    have hq := Option.some.inj he
    exact hq ▸ hh
  · contradiction

theorem chosen_of_good {L M R : Finset ℤ} (C : Coordinates L M R) (E F : Finset Edge)
    {t i z : Nat} (h : Good C.x E F i t z) : chosen C.x E F t i=some z := by
  classical
  unfold chosen
  have hex : ∃ w,Good C.x E F i t w := ⟨z,h⟩
  rw [dif_pos hex]
  exact congrArg some (good_unique C E F (Classical.choose_spec hex) h)

noncomputable def actualRow (x : Nat → ℤ) (E F : Finset Edge) (t : Nat) : List Triple :=
  pick (chosen x E F t) t (List.range t)

theorem row_good {x : Nat → ℤ} {E F : Finset Edge} {t : Nat} {p : Triple}
    (hp : p∈actualRow x E F t) :
    Good x E F p.1 p.2.1 p.2.2 ∧ p.2.1=t := by
  obtain ⟨_,hm,he⟩ := mem_pick.mp hp
  exact ⟨hm ▸ chosen_good he,hm⟩

theorem good_row {L M R : Finset ℤ} (C : Coordinates L M R) (E F : Finset Edge)
    {i t z : Nat} (h : Good C.x E F i t z) :
    (i,t,z)∈actualRow C.x E F t :=
  mem_pick.mpr ⟨List.mem_range.mpr h.1,rfl,chosen_of_good C E F h⟩

/-- For an actual first-cut edge its reflected point exists among the
twelve ranks, and the second-cut edge is retained when it crosses. -/
theorem left_has_triple {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (C : Coordinates L M R) {a b : ℤ} (he : (a,b)∈E) :
    ∃ i t z,Good C.x E F i t z ∧ i<3 ∧ C.x i=a ∧ C.x t=b := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (h.left_sub he)
  obtain ⟨i,hi,hix⟩ := C.left_surj a ha
  obtain ⟨t,ht,ht8,htx⟩ := C.mid_surj b hb
  obtain ⟨z,hz,hzx⟩ := union_surj C _ (h.succ a b he)
  have hab := h.LM a ha b hb
  have htz : t<z := coord_lt C (by omega) hz (by rw [htx,hzx]; omega)
  refine ⟨i,t,z,⟨by omega,ht,ht8,htz,hz,Or.inl hi,by rw [hix,htx,hzx]; omega,?_,?_⟩,hi,hix,htx⟩
  · intro _
    rwa [hix,htx]
  · intro hz8
    have hzr := C.right_mem z hz8 hz
    rw [hzx] at hzr
    rw [htx,hzx]
    exact h.forward a b he hzr

theorem right_has_triple {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (C : Coordinates L M R) {b c : ℤ} (he : (b,c)∈F) :
    ∃ i t z,Good C.x E F i t z ∧ 9≤z ∧ C.x t=b ∧ C.x z=c := by
  obtain ⟨hb,hc⟩ := Finset.mem_product.mp (h.right_sub he)
  obtain ⟨t,ht,ht8,htx⟩ := C.mid_surj b hb
  obtain ⟨z,hz8,hz,hzx⟩ := C.right_surj c hc
  obtain ⟨i,hi,hix⟩ := union_surj C _ (h.pred b c he)
  have hbc := h.MR b hb c hc
  have hit : i<t := coord_lt C hi (by omega) (by rw [hix,htx]; omega)
  refine ⟨i,t,z,⟨hit,ht,ht8,by omega,hz,Or.inr hz8,by rw [hix,htx,hzx]; omega,?_,?_⟩,hz8,htx,hzx⟩
  · intro hi4
    have hil := C.left_mem i hi4
    rw [hix] at hil
    rw [hix,htx]
    exact h.backward b c he hil
  · intro _
    rwa [htx,hzx]

theorem row_in_gen {L M R : Finset ℤ} (C : Coordinates L M R) (E F : Finset Edge)
    (t : Nat) :
    actualRow C.x E F t∈genRow t (List.range t) 12 := by
  apply genRow_complete
  · intro i hi z he
    have hg := chosen_good he
    exact ⟨hg.2.2.2.1,hg.2.2.2.2.1,hg.2.2.2.2.2.1⟩
  · apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j hi hj hij z w he hf
    obtain ⟨_,_,ht,_,hz,_,ha,_,_⟩ := chosen_good he
    obtain ⟨_,_,_,_,hw,_,hb,_,_⟩ := chosen_good hf
    have hlt := C.strict _ _ hij (by have := List.mem_range.mp hj; omega)
    apply coord_lt C hw hz
    omega



def Realizes (x : Nat → Int) (P : List Triple) : Prop :=
  (∀ p∈P, x p.1+x p.2.2=2*x p.2.1) ∧
  (∀ p∈P, ∀ q∈P, p.1<3 → q.1<3 →
    x p.2.1-x p.1=x q.2.1-x q.1 → (p.1,p.2.1)=(q.1,q.2.1)) ∧
  (∀ p∈P, ∀ q∈P, 9≤p.2.2 → 9≤q.2.2 →
    x p.2.2-x p.2.1=x q.2.2-x q.2.1 → (p.2.1,p.2.2)=(q.2.1,q.2.2))

private theorem row_nodup (x : Nat → ℤ) (E F : Finset Edge) (t : Nat) :
    (actualRow x E F t).Nodup := by
  unfold actualRow pick
  apply List.Nodup.filterMap _ List.nodup_range
  intro a b p ha hb
  have aux (i : Nat) (hi : p ∈ (chosen x E F t i).map (fun z => (i,t,z))) : p.1=i := by
    cases h : chosen x E F t i <;> simp_all
    exact (congrArg Prod.fst hi).symm
  exact (aux a ha).symm.trans (aux b hb)

private def centers : List Nat := [3,4,5,6,7,8]

noncomputable def allRows (x : Nat → ℤ) (E F : Finset Edge) : List Triple :=
  centers.flatMap (actualRow x E F)

private theorem allRows_nodup (x : Nat → ℤ) (E F : Finset Edge) :
    (allRows x E F).Nodup := by
  unfold allRows
  apply List.nodup_flatMap.mpr
  constructor
  · exact fun a _ => row_nodup x E F a
  · have hn : centers.Nodup := by decide
    apply hn.imp
    intro s t hst p hs ht
    exact hst ((row_good hs).2.symm.trans (row_good ht).2)

private theorem mem_centers {t : Nat} (ht : 3≤t) (hu : t<9) : t∈centers := by
  simp [centers]
  omega

private theorem all_good {x : Nat → ℤ} {E F : Finset Edge} {p : Triple}
    (hp : p∈allRows x E F) : Good x E F p.1 p.2.1 p.2.2 := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hp
  exact (row_good h).1

private theorem aux_count (A : List Triple) (hA : A.Nodup) (B : Finset Edge)
    (p : Triple→Bool) (f : Triple→Edge)
    (hB : (A.filter p).toFinset.image f=B)
    (hi : Set.InjOn f ↑((A.filter p).toFinset)) :
    (A.filter p).length=B.card := by
  rw [← List.toFinset_card_of_nodup (hA.filter p), ← hB, Finset.card_image_of_injOn hi]

theorem lengths {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (C : Coordinates L M R) :
    leftCount (allRows C.x E F)=E.card ∧ rightCount (allRows C.x E F)=F.card := by
  classical
  constructor
  · unfold leftCount
    apply aux_count _ (allRows_nodup C.x E F) E _ (fun p => (C.x p.1,C.x p.2.1))
    · ext e
      constructor
      · intro he
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hp,hl⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
        exact (all_good hp).2.2.2.2.2.2.2.1 (of_decide_eq_true hl)
      · rintro he
        obtain ⟨a,b⟩ := e
        obtain ⟨i,t,z,hg,hi,hix,htx⟩ := left_has_triple h C he
        refine Finset.mem_image.mpr ⟨(i,t,z),?_,by simp [hix,htx]⟩
        apply List.mem_toFinset.mpr
        apply List.mem_filter.mpr
        exact ⟨List.mem_flatMap.mpr ⟨t,mem_centers hg.2.1 hg.2.2.1,good_row C E F hg⟩,decide_eq_true hi⟩
    · intro u hu v hv hev
      simp only [SetLike.mem_coe, List.mem_toFinset, List.mem_filter] at hu hv
      have hu' := all_good hu.1
      have hv' := all_good hv.1
      have h1 := coord_inj C (i := u.1) (j := v.1) (by have := hu'.1; have := hu'.2.2.1; omega) (by have := hv'.1; have := hv'.2.2.1; omega) (congrArg Prod.fst hev)
      have h2 := coord_inj C (i := u.2.1) (j := v.2.1) (by have := hu'.2.2.1; omega) (by have := hv'.2.2.1; omega) (congrArg Prod.snd hev)
      have h3 := coord_inj C (i := u.2.2) (j := v.2.2) hu'.2.2.2.2.1 hv'.2.2.2.2.1 (by
        have ha := hu'.2.2.2.2.2.2.1
        have hb := hv'.2.2.2.2.2.2.1
        rw [h1,h2] at ha
        omega)
      exact Prod.ext h1 (Prod.ext h2 h3)
  · unfold rightCount
    apply aux_count _ (allRows_nodup C.x E F) F _ (fun p => (C.x p.2.1,C.x p.2.2))
    · ext e
      constructor
      · intro he
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hp,hl⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
        exact (all_good hp).2.2.2.2.2.2.2.2 (of_decide_eq_true hl)
      · rintro he
        obtain ⟨b,c⟩ := e
        obtain ⟨i,t,z,hg,hz,htx,hzx⟩ := right_has_triple h C he
        refine Finset.mem_image.mpr ⟨(i,t,z),?_,by simp [htx,hzx]⟩
        apply List.mem_toFinset.mpr
        apply List.mem_filter.mpr
        exact ⟨List.mem_flatMap.mpr ⟨t,mem_centers hg.2.1 hg.2.2.1,good_row C E F hg⟩,decide_eq_true hz⟩
    · intro u hu v hv hev
      simp only [SetLike.mem_coe, List.mem_toFinset, List.mem_filter] at hu hv
      have hu' := all_good hu.1
      have hv' := all_good hv.1
      have h2 := coord_inj C (i := u.2.1) (j := v.2.1) (by have := hu'.2.2.1; omega) (by have := hv'.2.2.1; omega) (congrArg Prod.fst hev)
      have h3 := coord_inj C (i := u.2.2) (j := v.2.2) hu'.2.2.2.2.1 hv'.2.2.2.2.1 (congrArg Prod.snd hev)
      have h1 := coord_inj C (i := u.1) (j := v.1) (by have := hu'.1; have := hu'.2.2.1; omega) (by have := hv'.1; have := hv'.2.2.1; omega) (by
        have ha := hu'.2.2.2.2.2.2.1
        have hb := hv'.2.2.2.2.2.2.1
        rw [h2,h3] at ha
        omega)
      exact Prod.ext h1 (Prod.ext h2 h3)

theorem realize_of_good {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (C : Coordinates L M R) (P : List Triple)
    (hp : ∀ p∈P, Good C.x E F p.1 p.2.1 p.2.2) : Realizes C.x P := by
  refine ⟨fun p hm => (hp p hm).2.2.2.2.2.2.1,?_,?_⟩
  · intro p hpm q hqm hpl hql hEq
    obtain ⟨hp1,_,hp8,_,_,_,_,hpe,_⟩ := hp p hpm
    obtain ⟨hq1,_,hq8,_,_,_,_,hqe,_⟩ := hp q hqm
    have he := h.gap_left _ (hpe hpl) _ (hqe hql) hEq
    exact Prod.ext
      (coord_inj C (by omega) (by omega) (congrArg Prod.fst he))
      (coord_inj C (by omega) (by omega) (congrArg Prod.snd he))
  · intro p hpm q hqm hpr hqr hEq
    obtain ⟨_,_,hp8,_,hp12,_,_,_,hpe⟩ := hp p hpm
    obtain ⟨_,_,hq8,_,hq12,_,_,_,hqe⟩ := hp q hqm
    have he := h.gap_right _ (hpe hpr) _ (hqe hqr) hEq
    exact Prod.ext
      (coord_inj C (by omega) (by omega) (congrArg Prod.fst he))
      (coord_inj C hp12 hq12 (congrArg Prod.snd he))


/-- The current genuine (3,6,3) cut geometry maps into an ordered rank realization
with both exact thirteen-edge counts. No finite enumeration premise is used. -/
theorem actual_middle_six_packet {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card=3) (hM : M.card=6) (hR : R.card=3)
    (hE : E.card=13) (hF : F.card=13) :
    ∃ x : Nat → ℤ, ∃ rows : Nat → List Triple,
      (∀ i j, i<j → j<12 → x i<x j) ∧
      (∀ t, rows t ∈ genRow t (List.range t) 12) ∧
      (∀ t p, p ∈ rows t → p.2.1=t) ∧
      leftCount ([3,4,5,6,7,8].flatMap rows)=13 ∧
      rightCount ([3,4,5,6,7,8].flatMap rows)=13 ∧
      Realizes x ([3,4,5,6,7,8].flatMap rows) ∧
      (∀ p ∈ [3,4,5,6,7,8].flatMap rows, ∀ q ∈ [3,4,5,6,7,8].flatMap rows,
        p.2.1<q.2.1 → p.1<q.1 ∨ p.2.2<q.2.2) := by
  let C := coordinates h hL hM hR
  let rows := actualRow C.x E F
  obtain ⟨hl,hr⟩ := lengths h C
  refine ⟨C.x,rows,C.strict,row_in_gen C E F,
    fun _ _ hm => (row_good hm).2, ?_, ?_, ?_, ?_⟩
  · simpa [allRows,centers,rows,hE] using hl
  · simpa [allRows,centers,rows,hF] using hr
  · exact realize_of_good h C _ (fun _ hp => all_good hp)
  · intro p hp q hq hmed
    by_contra hn
    push Not at hn
    obtain ⟨hp1,_,hp3,_,hp5,_,hp7,_,_⟩ := all_good hp
    obtain ⟨hq1,_,hq3,_,hq5,_,hq7,_,_⟩ := all_good hq
    have coord_le : ∀ i j : Nat, i≤j → j<12 → C.x i≤C.x j := by
      intro i j hij hj
      rcases Nat.lt_or_eq_of_le hij with hlt|rfl
      · exact (C.strict _ _ hlt hj).le
      · exact le_rfl
    have hlow := coord_le q.1 p.1 hn.1 (by omega)
    have hupp := coord_le q.2.2 p.2.2 hn.2 hp5
    have hmiddle := C.strict _ _ hmed (by omega)
    omega

#print axioms actual_middle_six_packet

#print axioms genRow_complete
#print axioms coordinates
#print axioms coord_strict
#print axioms coord_mem
#print axioms coord_surj
#print axioms coord_inj
#print axioms coord_lt
#print axioms union_surj
#print axioms good_unique
#print axioms chosen_good
#print axioms chosen_of_good
#print axioms row_good
#print axioms good_row
#print axioms left_has_triple
#print axioms right_has_triple
#print axioms row_in_gen
end Erdos650Twelve.MiddleSixRank

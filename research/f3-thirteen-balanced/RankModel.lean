import RankCertificate
import Regular
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650Twelve.BalancedRank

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

/-- A global rank coordinate, with the actual three disjoint strips. -/
structure Coordinates (L M R : Finset ℤ) where
  x : Nat → ℤ
  strict : ∀ i j, i<j → j<12 → x i<x j
  left_mem : ∀ i, i<4 → x i∈L
  mid_mem : ∀ i, 4≤i → i<8 → x i∈M
  right_mem : ∀ i, 8≤i → i<12 → x i∈R
  left_surj : ∀ a∈L, ∃ i<4,x i=a
  mid_surj : ∀ a∈M, ∃ i,4≤i ∧ i<8 ∧ x i=a
  right_surj : ∀ a∈R, ∃ i,8≤i ∧ i<12 ∧ x i=a

noncomputable def coordinates {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card=4) (hM : M.card=4) (hR : R.card=4) :
    Coordinates L M R := by
  let x (i : Nat) := if i<4 then coord L i else if i<8 then coord M (i-4) else coord R (i-8)
  have hl : ∀ i, i<4 → x i∈L := by
    intro i hi
    simp only [x,if_pos hi]
    exact coord_mem _ _ (by omega)
  have hm : ∀ i, 4≤i → i<8 → x i∈M := by
    intro i hi hj
    simp only [x,if_neg (show ¬i<4 by omega),if_pos hj]
    exact coord_mem _ _ (by omega)
  have hr : ∀ i, 8≤i → i<12 → x i∈R := by
    intro i hi hj
    simp only [x,if_neg (show ¬i<4 by omega),if_neg (show ¬i<8 by omega)]
    exact coord_mem _ _ (by omega)
  refine ⟨x,?_,hl,hm,hr,?_,?_,?_⟩
  · intro i j hij hj
    by_cases hi : i<4
    · by_cases hj' : j<4
      · simp only [x,if_pos hi,if_pos hj']
        exact coord_strict _ _ _ hij (by omega)
      · by_cases hj'' : j<8
        · exact h.LM _ (hl _ hi) _ (hm _ (by omega) hj'')
        · have hmn : M.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨a,ha⟩ := hmn
          exact (h.LM _ (hl _ hi) a ha).trans (h.MR a ha _ (hr _ (by omega) hj))
    · by_cases hi' : i<8
      · by_cases hj' : j<8
        · simp only [x,if_neg hi,if_neg (show ¬j<4 by omega),if_pos hi',if_pos hj']
          exact coord_strict _ _ _ (by omega) (by omega)
        · exact h.MR _ (hm _ (by omega) hi') _ (hr _ (by omega) hj)
      · simp only [x,if_neg hi,if_neg hi',if_neg (show ¬j<4 by omega),if_neg (show ¬j<8 by omega)]
        exact coord_strict _ _ _ (by omega) (by omega)
  · intro a ha
    obtain ⟨i,hi,he⟩ := coord_surj L a ha
    refine ⟨i,by omega,?_⟩
    simp [x,show i<4 by omega,he]
  · intro a ha
    obtain ⟨i,hi,he⟩ := coord_surj M a ha
    refine ⟨i+4,by omega,by omega,?_⟩
    simp [x,show ¬i+4<4 by omega,show i+4<8 by omega,he]
  · intro a ha
    obtain ⟨i,hi,he⟩ := coord_surj R a ha
    refine ⟨i+8,by omega,by omega,?_⟩
    simp [x,show ¬i+8<4 by omega,show ¬i+8<8 by omega,he]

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
  i<t ∧ 4≤t ∧ t<8 ∧ t<z ∧ z<12 ∧ (i<4 ∨ 8≤z) ∧
  x i+x z=2*x t ∧ (i<4 → (x i,x t)∈E) ∧ (8≤z → (x t,x z)∈F)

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
    ∃ i t z,Good C.x E F i t z ∧ i<4 ∧ C.x i=a ∧ C.x t=b := by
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
    ∃ i t z,Good C.x E F i t z ∧ 8≤z ∧ C.x t=b ∧ C.x z=c := by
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
end Erdos650Twelve.BalancedRank

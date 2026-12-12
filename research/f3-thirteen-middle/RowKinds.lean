import MiddleTransport
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Erdos650Middle
open Finset Erdos650Twelve
open scoped BigOperators

def NeutralRow (L R : Finset ℤ) (N y : ℤ) : Prop :=
  (∑ x∈L,x)+(∑ z∈R,z)=2*(L.card:ℤ)*y ∧
  (∀ x∈L,y-N≤x) ∧ ∀ z∈R,z≤y+N

def FirstRow (L R : Finset ℤ) (c N y : ℤ) : Prop :=
  (∑ x∈L,x)+(∑ z∈R,z)=(2*(L.card:ℤ)-1)*y+c ∧ 2*c-y∈L ∧ N≤2*(y-c)

def SecondRow (L R : Finset ℤ) (c N y : ℤ) : Prop :=
  (∑ x∈L,x)+(∑ z∈R,z)=(2*(L.card:ℤ)-1)*y+c+N ∧ 2*(c+N)-y∈R ∧ N≤2*(c+N-y)

private theorem cancel_pos {m x y : ℤ} (hm : 0<m) (he : m*x=m*y) : x=y := by
  have h : m*(x-y)=0 := by rw [mul_sub,he,sub_self]
  rcases mul_eq_zero.mp h with h|h <;> omega

/-- The three apparent row types cannot coexist: the neutral row's
distance limits exclude simultaneous extreme anchor rows. -/
theorem three_kinds_impossible {L R : Finset ℤ} {c N x y z : ℤ}
    (hl : 0<L.card) (hn : 0<N)
    (h0 : NeutralRow L R N x) (h1 : FirstRow L R c N y)
    (h2 : SecondRow L R c N z) : False := by
  have hleft := h0.2.1 _ h1.2.1
  have hright := h0.2.2 _ h2.2.1
  have hzy : y≤z := by omega
  have hpos : (0:ℤ)<(L.card:ℤ) := by exact_mod_cast hl
  have hcoef : 0<2*(L.card:ℤ)-1 := by omega
  have hm := mul_le_mul_of_nonneg_left hzy hcoef.le
  have hfirst := h1.1
  have hsecond := h2.1
  omega

/-- At most two clean rows, not three, under the actual geometric
bounds. This is a finite real-order obstruction, not a grid search. -/
theorem two_kind_capacity (L R M : Finset ℤ) (c N : ℤ)
    (hl : 0<L.card) (hn : 0<N)
    (h : ∀ y∈M,NeutralRow L R N y ∨ FirstRow L R c N y ∨ SecondRow L R c N y) :
    M.card≤2 := by
  classical
  let A := M.filter (NeutralRow L R N)
  let B := M.filter (FirstRow L R c N)
  let C := M.filter (SecondRow L R c N)
  have hA : A.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2.1
    have hy' := (Finset.mem_filter.mp hy).2.1
    have hpos : (0:ℤ)<(L.card:ℤ) := by exact_mod_cast hl
    exact cancel_pos (by omega : 0<2*(L.card:ℤ)) (by omega)
  have hcoef : 0<2*(L.card:ℤ)-1 := by
    have hh : (0:ℤ)<L.card := by exact_mod_cast hl
    omega
  have hB : B.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2.1
    have hy' := (Finset.mem_filter.mp hy).2.1
    exact cancel_pos hcoef (by omega)
  have hC : C.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2.1
    have hy' := (Finset.mem_filter.mp hy).2.1
    exact cancel_pos hcoef (by omega)
  have hs : M⊆A∪B∪C := by
    intro y hy
    rcases h y hy with hy'|hy'|hy'
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy,hy'⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy,hy'⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy,hy'⟩))
  have hsum := (Finset.card_le_card hs).trans (Finset.card_union_le (A∪B) C)
  have hab := Finset.card_union_le A B
  by_contra! hbad
  have ha : 0<A.card := by omega
  have hb : 0<B.card := by omega
  have hc : 0<C.card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ha
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hb
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hc
  exact three_kinds_impossible hl hn (Finset.mem_filter.mp hx).2
    (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2

private theorem large_gap {a c N : ℤ} (hbig : N≤2*a) :
    (pairAt c N a).2-(pairAt c N a).1=a+(if c%a=0 then a else 0) := by
  by_cases hz : c%a=0
  · simp [pairAt,slot,hz,not_lt_of_ge hbig]
    <;> ring
  · simp [pairAt,slot,hz]
    <;> ring

private theorem large_anchor_left {a c N : ℤ} (hbig : N≤2*a) (hz : c%a=0) :
    pairAt c N a=(c-a,c+a) := by simp [pairAt,slot,hz,not_lt_of_ge hbig]

private theorem sum_unique_or_zero (F : Finset ℤ) (P : ℤ → Prop)
    [DecidablePred P] (t : ℤ) (h : ∀ a∈F,P a → a=t) :
    ((∀ a∈F,¬P a) ∧ (∑ a∈F,if P a then a else 0)=0) ∨
      (t∈F ∧ P t ∧ (∑ a∈F,if P a then a else 0)=t) := by
  classical
  by_cases he : ∃ a∈F,P a
  · obtain ⟨a,ha,hp⟩ := he
    have hat := h a ha hp
    subst a
    have hs : F.filter P={t} := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨ha,hp⟩
        exact h a ha hp
      · rintro rfl
        exact ⟨ha,hp⟩
    refine Or.inr ⟨ha,hp,?_⟩
    rw [← Finset.sum_filter,hs,Finset.sum_singleton]
  · have hn : ∀ a∈F,¬P a := fun a ha hp => he ⟨a,ha,hp⟩
    exact Or.inl ⟨hn,Finset.sum_eq_zero (fun a ha => if_neg (hn a ha))⟩

/-- An actual middle row of two saturated products with no short
label satisfies one of the three typed row equations. -/
theorem clean_row_kind {T L M R : Finset ℤ} {c N y : ℤ}
    (ht : ∀ a∈T,0<a ∧ a<N)
    (hL : T.image (pairAt c N)=L ×ˢ M)
    (hR : T.image (pairAt (c+N) N)=M ×ˢ R)
    (hmid : ∀ a∈T,(pairAt c N a).2=(pairAt (c+N) N a).1)
    (hy : y∈M)
    (hbig : ∀ a∈T,(pairAt c N a).2=y → N≤2*a) :
    NeutralRow L R N y ∨ FirstRow L R c N y ∨ SecondRow L R c N y := by
  classical
  let F := T.filter fun a => (pairAt c N a).2=y
  let f : ℤ → ℤ := fun a => (pairAt c N a).1
  let g : ℤ → ℤ := fun a => (pairAt (c+N) N a).2
  have hf (a : ℤ) (ha : a∈F) : a∈T ∧ (pairAt c N a).2=y := Finset.mem_filter.mp ha
  have hf' (a : ℤ) (ha : a∈F) : (pairAt (c+N) N a).1=y :=
    (hmid a (hf a ha).1).symm.trans (hf a ha).2
  have hba (a : ℤ) (ha : a∈F) : N≤2*a := hbig a (hf a ha).1 (hf a ha).2
  have hfi : Set.InjOn f (↑F : Set ℤ) := by
    intro a ha b hb he
    exact pairAt_inj (ht _ (hf a ha).1) (ht _ (hf b hb).1)
      (Prod.ext he ((hf a ha).2.trans (hf b hb).2.symm))
  have hgi : Set.InjOn g (↑F : Set ℤ) := by
    intro a ha b hb he
    exact pairAt_inj (ht _ (hf a ha).1) (ht _ (hf b hb).1)
      (Prod.ext ((hf' a ha).trans (hf' b hb).symm) he)
  have hfiL : F.image f=L := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      have hm : pairAt c N a∈L ×ˢ M := by
        rw [← hL]
        exact Finset.mem_image.mpr ⟨a,(hf a ha).1,rfl⟩
      exact (Finset.mem_product.mp hm).1
    · intro hx
      have hm : (x,y)∈T.image (pairAt c N) := by rw [hL]; exact Finset.mem_product.mpr ⟨hx,hy⟩
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,congrArg Prod.snd he⟩,congrArg Prod.fst he⟩
  have hgiR : F.image g=R := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      have hm : pairAt (c+N) N a∈M ×ˢ R := by
        rw [← hR]
        exact Finset.mem_image.mpr ⟨a,(hf a ha).1,rfl⟩
      exact (Finset.mem_product.mp hm).2
    · intro hz
      have hm : (y,z)∈T.image (pairAt (c+N) N) := by rw [hR]; exact Finset.mem_product.mpr ⟨hy,hz⟩
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,(hmid a ha).trans (congrArg Prod.fst he)⟩,congrArg Prod.snd he⟩
  have hcard : F.card=L.card := by
    rw [← hfiL,Finset.card_image_of_injOn hfi]
  have hsumf : (∑ a∈F,f a)=(∑ x∈L,x) := by
    rw [← hfiL,Finset.sum_image hfi]
  have hsumg : (∑ a∈F,g a)=(∑ z∈R,z) := by
    rw [← hgiR,Finset.sum_image hgi]
  have h1 (a : ℤ) (ha : a∈F) (hz : c%a=0) : a=y-c := by
    have he := hf a ha
    rw [large_anchor_left (hba a ha) hz] at he
    omega
  have h2 (a : ℤ) (ha : a∈F) (hz : (c+N)%a=0) : a=c+N-y := by
    have he := hf' a ha
    rw [large_anchor_left (hba a ha) hz] at he
    omega
  have hsum : (∑ x∈L,x)+(∑ z∈R,z)=2*(L.card:ℤ)*y+
      (∑ a∈F,if (c+N)%a=0 then a else 0)-
      (∑ a∈F,if c%a=0 then a else 0) := by
    rw [← hsumf,← hsumg,← Finset.sum_add_distrib]
    calc
      _ = ∑ a∈F,(2*y+(if (c+N)%a=0 then a else 0)-(if c%a=0 then a else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hl := large_gap (c:=c) (hba a ha)
        have hr := large_gap (c:=c+N) (hba a ha)
        rw [(hf a ha).2] at hl
        rw [hf' a ha] at hr
        change (pairAt c N a).1+(pairAt (c+N) N a).2=_
        omega
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
        simp [hcard,nsmul_eq_mul]
        <;> ring
  have bound_neutral
      (hgap : ∀ a∈F,
        (pairAt c N a).2-(pairAt c N a).1≤N ∧
        (pairAt (c+N) N a).2-(pairAt (c+N) N a).1≤N)
      (he : (∑ x∈L,x)+(∑ z∈R,z)=2*(L.card:ℤ)*y) :
      NeutralRow L R N y := by
    refine ⟨he,?_,?_⟩
    · intro x hx
      rw [← hfiL] at hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      have hh := (hgap a ha).1
      rw [(hf a ha).2] at hh
      change y-N≤(pairAt c N a).1
      omega
    · intro z hz
      rw [← hgiR] at hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      have hh := (hgap a ha).2
      rw [hf' a ha] at hh
      change (pairAt (c+N) N a).2≤y+N
      omega
  rcases sum_unique_or_zero F (fun a => c%a=0) (y-c) h1 with ⟨hn1,hs1⟩|⟨ha1,hz1,hs1⟩
  · rcases sum_unique_or_zero F (fun a => (c+N)%a=0) (c+N-y) h2 with ⟨hn2,hs2⟩|⟨ha2,hz2,hs2⟩
    · left
      apply bound_neutral
      · intro a ha
        have hl := large_gap (c:=c) (hba a ha)
        have hr := large_gap (c:=c+N) (hba a ha)
        rw [if_neg (hn1 a ha),add_zero] at hl
        rw [if_neg (hn2 a ha),add_zero] at hr
        have hh := ht a (hf a ha).1
        omega
      · rw [hs1,hs2,add_zero,sub_zero] at hsum
        exact hsum
    · right; right
      refine ⟨?_,?_,hba _ ha2⟩
      · rw [hs1,hs2,sub_zero] at hsum
        calc
          _ = _ := hsum
          _ = _ := by ring
      · have he := large_anchor_left (hba _ ha2) hz2
        have hm : g (c+N-y)∈R := by rw [← hgiR]; exact Finset.mem_image.mpr ⟨_,ha2,rfl⟩
        change (pairAt (c+N) N (c+N-y)).2∈R at hm
        rw [he] at hm
        convert hm using 1 <;> ring
  · rcases sum_unique_or_zero F (fun a => (c+N)%a=0) (c+N-y) h2 with ⟨hn2,hs2⟩|⟨ha2,hz2,hs2⟩
    · right; left
      refine ⟨?_,?_,hba _ ha1⟩
      · rw [hs1,hs2,add_zero] at hsum
        calc
          _ = _ := hsum
          _ = _ := by ring
      · have he := large_anchor_left (hba _ ha1) hz1
        have hm : f (y-c)∈L := by rw [← hfiL]; exact Finset.mem_image.mpr ⟨_,ha1,rfl⟩
        change (pairAt c N (y-c)).1∈L at hm
        rw [he] at hm
        convert hm using 1 <;> ring
    · left
      have hb1 := hba _ ha1
      have hb2 := hba _ ha2
      have he : y-c=c+N-y := by omega
      apply bound_neutral
      · intro a ha
        have hl := large_gap (c:=c) (hba a ha)
        have hr := large_gap (c:=c+N) (hba a ha)
        have hlt := (ht a (hf a ha).1).2
        constructor
        · by_cases hz : c%a=0
          · rw [if_pos hz] at hl
            have hh := h1 a ha hz
            omega
          · rw [if_neg hz,add_zero] at hl
            omega
        · by_cases hz : (c+N)%a=0
          · rw [if_pos hz] at hr
            have hh := h2 a ha hz
            omega
          · rw [if_neg hz,add_zero] at hr
            omega
      · rw [hs1,hs2,← he] at hsum
        omega

/-- Count contaminated rows by the number of strictly short labels,
not the number of their possible multiples. -/
theorem saturated_middle_bound {T L M R : Finset ℤ} {c N : ℤ}
    (ht : ∀ a∈T,0<a ∧ a<N)
    (hL : T.image (pairAt c N)=L ×ˢ M)
    (hR : T.image (pairAt (c+N) N)=M ×ˢ R)
    (hc : L.card=R.card) (hl : 0<L.card) (hn : 0<N) :
    M.card≤2+(T.filter fun a => 2*a<N).card := by
  classical
  let B := (T.filter fun a => 2*a<N).image (fun a => (pairAt c N a).2)
  have hm := same_middle_of_saturation ht hL hR hc
  have hs : B⊆M := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    have he : pairAt c N a∈L ×ˢ M := by
      rw [← hL]
      exact Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,rfl⟩
    exact (Finset.mem_product.mp he).2
  have hclean : (M\B).card≤2 := by
    apply two_kind_capacity L R _ c N hl hn
    intro y hy
    obtain ⟨hyM,hyB⟩ := Finset.mem_sdiff.mp hy
    apply clean_row_kind ht hL hR hm hyM
    intro a ha he
    by_contra! hlt
    exact hyB (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hlt⟩,he⟩)
  have hcard := Finset.card_sdiff_add_card_eq_card hs
  have hB : B.card≤(T.filter fun a => 2*a<N).card := Finset.card_image_le
  omega

/-- The 2,6,2 aligned profile is impossible. The 3,4,3 profile must
contain at least two distinct short labels. -/
theorem aligned_thirteen_narrow {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hs : S.card=13) (hg : G.card≤12)
    (hmem : N∈S) (hd : N∣k) :
    (beforeCut G (k+N) N).card=3 ∧
    (afterCut G (k+N) N).card=4 ∧
    (afterCut G (k+2*N) N).card=3 ∧
    2≤(S.filter fun a => 2*a<N).card := by
  classical
  obtain ⟨hprof,hL,hR,_⟩ := aligned_thirteen_transport h hs hg hmem hd
  have hN := (h.labels N hmem).1
  have hshift : k+N+N=k+2*N := by ring
  have ht : ∀ a∈S.erase N,0<a ∧ a<N := by
    intro a ha
    have hh := h.labels a (Finset.mem_of_mem_erase ha)
    have hn := (Finset.mem_erase.mp ha).1
    omega
  have hcard : (beforeCut G (k+N) N).card=(afterCut G (k+2*N) N).card := by
    rcases hprof with h'|h' <;> omega
  have hl : 0<(beforeCut G (k+N) N).card := by rcases hprof with h'|h' <;> omega
  have hb := saturated_middle_bound ht hL (by rw [hshift]; exact hR) hcard hl hN
  have hs' : (S.erase N).filter (fun a => 2*a<N)⊆S.filter (fun a => 2*a<N) := by
    intro a ha
    obtain ⟨ha',hh⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha',hh⟩
  have hsmall := Finset.card_le_card hs'
  rcases hprof with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · have he := at_most_one_short h h1
    omega
  · exact ⟨h1,h2,h3,by omega⟩

/-- Sharpness in the saturated abstract slot model, not an actual
Hall-deficient integer window. Both clean middle marks are used. -/
theorem two_clean_fixture :
    let T : Finset ℤ := {4,6}
    let L : Finset ℤ := {0}
    let M : Finset ℤ := {4,6}
    let R : Finset ℤ := {12}
    T.image (pairAt 1 7)=L ×ˢ M ∧
    T.image (pairAt 8 7)=M ×ˢ R ∧
    (T.filter fun a => 2*a<7).card=0 ∧ M.card=2 := by decide

#print axioms two_clean_fixture
#print axioms three_kinds_impossible
#print axioms two_kind_capacity
#print axioms clean_row_kind
#print axioms saturated_middle_bound
#print axioms aligned_thirteen_narrow
end Erdos650Middle

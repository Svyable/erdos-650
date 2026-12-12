import Regular
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace Erdos650Thirteen
open Finset Erdos650Twelve

/-- Two deficient rows spend disjoint cells of the same missing-edge budget. -/
theorem two_row_capacity {L M : Finset ℤ} {E : Finset Edge} {u v : ℤ}
    (hsub : E ⊆ L ×ˢ M) (hu : u∈L) (hv : v∈L) (hne : u≠v) :
    E.card ≤ (L.card-2)*M.card + (row E u M).card + (row E v M).card := by
  classical
  let A := (L.erase u).erase v ×ˢ M
  let B := ({u} : Finset ℤ) ×ˢ row E u M
  let C := ({v} : Finset ℤ) ×ˢ row E v M
  have hcover : E ⊆ A ∪ B ∪ C := by
    rintro ⟨w,t⟩ he
    obtain ⟨hw,ht⟩ := Finset.mem_product.mp (hsub he)
    by_cases hwu : w=u
    · subst w
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨by simp,mem_row.mpr ⟨ht,he⟩⟩))
    · by_cases hwv : w=v
      · subst w
        exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨by simp,mem_row.mpr ⟨ht,he⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hwv,
            Finset.mem_erase.mpr ⟨hwu,hw⟩⟩,ht⟩))
  have hve : v∈L.erase u := Finset.mem_erase.mpr ⟨Ne.symm hne,hv⟩
  have hA : A.card = (L.card-2)*M.card := by
    simp only [A,Finset.card_product,Finset.card_erase_of_mem hve,
      Finset.card_erase_of_mem hu]
    rw [Nat.sub_sub]
  have hB : B.card=(row E u M).card := by simp [B]
  have hC : C.card=(row E v M).card := by simp [C]
  have hh := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hh' := Finset.card_union_le A B
  omega

/-- One missing-row budget, with equality implying every other cell is present. -/
theorem one_row_capacity {L M : Finset ℤ} {E : Finset Edge} {u : ℤ}
    (hsub : E ⊆ L ×ˢ M) (hu : u∈L) :
    E.card ≤ (L.card-1)*M.card + (row E u M).card ∧
    (E.card = (L.card-1)*M.card + (row E u M).card →
      L.erase u ×ˢ M ⊆ E) := by
  classical
  let A := L.erase u ×ˢ M
  let B := ({u} : Finset ℤ) ×ˢ row E u M
  have hcover : E ⊆ A ∪ B := by
    rintro ⟨w,t⟩ he
    obtain ⟨hw,ht⟩ := Finset.mem_product.mp (hsub he)
    by_cases hwu : w=u
    · subst w
      exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨by simp,mem_row.mpr ⟨ht,he⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hwu,hw⟩,ht⟩)
  have hA : A.card = (L.card-1)*M.card := by
    simp [A,Finset.card_erase_of_mem hu]
  have hB : B.card=(row E u M).card := by simp [B]
  have hh := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  refine ⟨by omega,?_⟩
  intro heq
  have he : E=A∪B := Finset.eq_of_subset_of_card_le hcover (by
    have hc := Finset.card_union_le A B
    omega)
  intro p hp
  rw [he]
  exact Finset.mem_union_left _ hp

/-- Near-saturation at the first middle point forces its right-edge
degree to be at most one when two reflected rows would overspend the
left deficit. No assertion about equality of numerical gaps is needed. -/
theorem low_degree_le_one {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) {t : ℤ}
    (ht : ∀ m∈M,t≤m)
    (hcost : (L.card-2)*M.card+2*R.card < E.card) :
    (row F t R).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro z hz w hw
  by_contra hne
  have he := (mem_row.mp hz).2
  have hf := (mem_row.mp hw).2
  have hLz := (low_predecessor h t ht he).1
  have hLw := (low_predecessor h t ht hf).1
  have hdiff : 2*t-z ≠ 2*t-w := by omega
  have h1 := low_row_card h t z ht he
  have h2 := low_row_card h t w ht hf
  have hc := two_row_capacity h.left_sub hLz hLw hdiff
  omega

/-- Thirteen edges on a 3x5 left grid and a 5x3 right grid cannot
coexist under the actual consecutive-multiple reflection geometry.
The first right row must carry both missing edges; then every
right column is too full to receive a last-middle left edge. -/
theorem balanced_353_impossible {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hl : L.card=3) (hm : M.card=5)
    (hr : R.card=3) (he : E.card=13) (hf : F.card=13) : False := by
  classical
  have hMn : M.Nonempty := Finset.card_pos.mp (by omega)
  let t := M.min' hMn
  let u := M.max' hMn
  have ht : t∈M := Finset.min'_mem _ _
  have hu : u∈M := Finset.max'_mem _ _
  have hmin : ∀ m∈M,t≤m := fun m hm' => Finset.min'_le _ _ hm'
  have hmax : ∀ m∈M,m≤u := fun m hm' => Finset.le_max' _ _ hm'
  have hd := low_degree_le_one h hmin (by rw [hl,hm,hr,he]; decide)
  have hc := one_row_capacity h.right_sub ht
  have hcost : (M.card-1)*R.card = 12 := by rw [hm,hr]
  have hrow : (row F t R).card=1 := by omega
  have hfull := hc.2 (by omega)
  have hcol : ∀ z∈R, 4≤(col F z M).card := by
    intro z hz
    have hsub : M.erase t ⊆ col F z M := by
      intro m hmem
      exact mem_col.mpr ⟨Finset.mem_of_mem_erase hmem,
        hfull (Finset.mem_product.mpr ⟨hmem,hz⟩)⟩
    have hc' := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ht] at hc'
    omega
  have hlast : ∃ w∈L,(w,u)∈E := by
    by_contra! hn
    have hsub : E ⊆ L ×ˢ M.erase u := by
      rintro ⟨w,v⟩ hp
      obtain ⟨hw,hv⟩ := Finset.mem_product.mp (h.left_sub hp)
      exact Finset.mem_product.mpr ⟨hw,Finset.mem_erase.mpr
        ⟨fun heq => hn w hw (heq ▸ hp),hv⟩⟩
    have hb := Finset.card_le_card hsub
    rw [Finset.card_product,Finset.card_erase_of_mem hu,hl,hm] at hb
    omega
  obtain ⟨w,_,hew⟩ := hlast
  have hR := (high_successor h u hmax hew).1
  have hlow := hcol _ hR
  have hhigh := high_col_card h u w hmax hew
  omega

/-- New actual-window obstruction, using the unchanged geometry adapter. -/
theorem regular_thirteen_not_353 {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=13)
    (hreg : ∀ a∈S,a<N ∨ ¬ N∣k) :
    ¬ ((Lcut G k N).card=3 ∧ (Mcut G k N).card=5 ∧ (Rcut G k N).card=3) := by
  rintro ⟨hl,hm,hr⟩
  exact balanced_353_impossible (actual_geometry h hN hreg) hl hm hr
    ((cut_card h hN hreg _ (Or.inl rfl)).trans hS)
    ((cut_card h hN hreg _ (Or.inr rfl)).trans hS)

/-- The remaining regular thirteen-label scalar profiles after
excluding the balanced eleven-neighbor shape. -/
theorem thirteen_profiles (l m r : ℕ) (hs : l+m+r≤12)
    (h₁ : 13≤l*m) (h₂ : 13≤m*r)
    (h₃ : 26≤(l-1)*m+m*(r-1)+m+1)
    (hbad : ¬ (l=3 ∧ m=5 ∧ r=3)) :
    (l=2 ∧ m=7 ∧ r=3) ∨ (l=3 ∧ m=7 ∧ r=2) ∨
    (l=3 ∧ m=5 ∧ r=4) ∨ (l=4 ∧ m=5 ∧ r=3) ∨
    (l=3 ∧ m=6 ∧ r=3) ∨ (l=4 ∧ m=4 ∧ r=4) := by
  have hm : m≤12 := by omega
  interval_cases m <;> omega

#print axioms two_row_capacity
#print axioms one_row_capacity
#print axioms low_degree_le_one
#print axioms balanced_353_impossible
#print axioms regular_thirteen_not_353
#print axioms thirteen_profiles

/-- Column version, obtained by swapping the actual pair coordinates. -/
theorem two_col_capacity {M R : Finset ℤ} {F : Finset Edge} {u v : ℤ}
    (hsub : F ⊆ M ×ˢ R) (hu : u∈R) (hv : v∈R) (hne : u≠v) :
    F.card ≤ (R.card-2)*M.card + (col F u M).card + (col F v M).card := by
  classical
  let E := F.image Prod.swap
  have hs : E ⊆ R ×ˢ M := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (hsub hq)
    exact Finset.mem_product.mpr ⟨h2,h1⟩
  have hc : E.card=F.card := Finset.card_image_of_injective _ (by
    intro p q he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  have hrow (z : ℤ) : row E z M = col F z M := by
    ext t
    rw [mem_row,mem_col]
    apply and_congr_right
    intro _
    constructor
    · intro ht
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp ht
      have h1 := congrArg Prod.snd he
      have h2 := congrArg Prod.fst he
      have hh : p=(t,z) := Prod.ext h1 h2
      rwa [← hh]
    · intro ht
      exact Finset.mem_image.mpr ⟨(t,z),ht,rfl⟩
  have hh := two_row_capacity hs hu hv hne
  rwa [hc,hrow,hrow] at hh

theorem one_col_capacity {L M : Finset ℤ} {E : Finset Edge} {u : ℤ}
    (hsub : E ⊆ L ×ˢ M) (hu : u∈M) :
    E.card ≤ (M.card-1)*L.card+(col E u L).card ∧
    (E.card=(M.card-1)*L.card+(col E u L).card →
      L ×ˢ M.erase u ⊆ E) := by
  classical
  let F := E.image Prod.swap
  have hs : F ⊆ M ×ˢ L := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (hsub hq)
    exact Finset.mem_product.mpr ⟨h2,h1⟩
  have hc : F.card=E.card := Finset.card_image_of_injective _ (by
    intro p q he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  have hrow : row F u L = col E u L := by
    ext t
    rw [mem_row,mem_col]
    apply and_congr_right
    intro _
    constructor
    · intro ht
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp ht
      have hh : p=(t,u) := Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
      rwa [← hh]
    · intro ht
      exact Finset.mem_image.mpr ⟨(t,u),ht,rfl⟩
  have hh := one_row_capacity hs hu
  rw [hc,hrow] at hh
  refine ⟨hh.1,?_⟩
  intro he p hp
  obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp
  have hx := hh.2 he (show p.swap ∈ M.erase u ×ˢ L from Finset.mem_product.mpr ⟨hp2,hp1⟩)
  obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hx
  have hqp : q=p := Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  simpa only [hqp] using hq

/-- Reflection from an arbitrary middle point limits the whole right
column by the left inventory plus the number of later middle points. -/
theorem prefix_col_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) {w t : ℤ}
    (he : (w,t)∈E) :
    (col F (2*t-w) M).card ≤ L.card + (M.filter (fun v => t<v)).card := by
  classical
  let z := 2*t-w
  let C := col F z M
  let A := C.filter (fun v => v≤t)
  let B := C.filter (fun v => t<v)
  obtain ⟨hw,ht⟩ := Finset.mem_product.mp (h.left_sub he)
  have hsub : A.image (fun v => 2*v-z) ⊆ L := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hvC,hvt⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvM,hvF⟩ := mem_col.mp hvC
    have hp := h.pred v z hvF
    have hle : 2*v-z≤w := by dsimp [z]; omega
    rcases Finset.mem_union.mp hp with hp|hp
    · rcases Finset.mem_union.mp hp with hp|hp
      · exact hp
      · have := h.LM w hw _ hp
        omega
    · have := h.MR t ht _ hp
      have := h.LM w hw t ht
      omega
  have hinj : Function.Injective (fun v : ℤ => 2*v-z) := by
    intro a b hh
    change 2*a-z=2*b-z at hh
    omega
  have hA := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hA
  have hB : B ⊆ M.filter (fun v => t<v) := by
    intro v hv
    obtain ⟨hvC,hvt⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(mem_col.mp hvC).1,hvt⟩
  have hb := Finset.card_le_card hB
  have hsplit : A.card+B.card=C.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s:=C) (fun v => v≤t)
    simpa only [A,B,not_le] using hpart
  change C.card ≤ _
  omega

/-- One earlier step of an actual left-cut edge must be present if
it lies strictly between another left point and the edge's first mark. -/
def LeftGapClosed (L : Finset ℤ) (E : Finset Edge) : Prop :=
  ∀ w t, (w,t)∈E → ∀ a∈L, a < 2*w-t → 2*w-t < w → 2*w-t∈L

def RightGapClosed (R : Finset ℤ) (F : Finset Edge) : Prop :=
  ∀ t z, (t,z)∈F → ∀ a∈R, z < 2*z-t → 2*z-t < a → 2*z-t∈R

/-- The two-point left strip forces a forbidden third multiple.
The arithmetic closure hypothesis is indispensable to this proof:
it supplies the earlier multiple between the two left points. -/
theorem geometry_thirteen_not_273 {L M R : Finset ℤ} {E F : Finset Edge}
    (hg : Geometry L M R E F) (hfill : LeftGapClosed L E)
    (hl : L.card=2) (hm : M.card=7) (hr : R.card=3)
    (he : E.card=13) (hf : F.card=13) : False := by
  classical
  have hMn : M.Nonempty := Finset.card_pos.mp (by omega)
  let u := M.max' hMn
  have hu : u∈M := Finset.max'_mem _ _
  have hmax : ∀ v∈M,v≤u := fun v hv => Finset.le_max' _ _ hv
  have hlast : (col E u L).card≤1 := by
    apply Finset.card_le_one.mpr
    intro w hw v hv
    by_contra hne
    have hwE := (mem_col.mp hw).2
    have hvE := (mem_col.mp hv).2
    have hz := (high_successor hg u hmax hwE).1
    have hz' := (high_successor hg u hmax hvE).1
    have hd : 2*u-w≠2*u-v := by omega
    have h1 := high_col_card hg u w hmax hwE
    have h2 := high_col_card hg u v hmax hvE
    have hh := two_col_capacity hg.right_sub hz hz' hd
    rw [hr,hm] at hh
    omega
  have hc := one_col_capacity hg.left_sub hu
  have hcost : (M.card-1)*L.card=12 := by rw [hm,hl]
  have hlastEq : (col E u L).card=1 := by omega
  have hfull := hc.2 (by omega)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0<(col E u L).card)
  have hwL := (mem_col.mp hw).1
  have hwu := (mem_col.mp hw).2
  let z := 2*u-w
  have hz : z∈R := (high_successor hg u hmax hwu).1
  have hsmall : (col F z M).card≤2 := by
    have hh := high_col_card hg u w hmax hwu
    change (col F (2*u-w) M).card≤2
    omega
  have hM' : (M.erase u).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hu,hm]; decide)
  let t := (M.erase u).max' hM'
  have ht' : t∈M.erase u := Finset.max'_mem _ _
  have ht : t∈M := Finset.mem_of_mem_erase ht'
  have htu : t<u := lt_of_le_of_ne (hmax t ht) (Finset.mem_erase.mp ht').1
  have habove (v : ℤ) (hv : v∈M) (hlt : t<v) : v=u := by
    by_contra hne
    have hv' : v∈M.erase u := Finset.mem_erase.mpr ⟨hne,hv⟩
    have hh : v≤t := Finset.le_max' _ _ hv'
    omega
  have haboveCard : (M.filter (fun v => t<v)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro v hv v' hv'
    obtain ⟨hv,hlt⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv',hlt'⟩ := Finset.mem_filter.mp hv'
    exact (habove v hv hlt).trans (habove v' hv' hlt').symm
  have hsuc (v : ℤ) (hv : v∈L) : 2*t-v=u ∨ 2*t-v=z := by
    have hvE : (v,t)∈E := hfull (Finset.mem_product.mpr ⟨hv,ht'⟩)
    have hvt := hg.LM v hv t ht
    have hp := hg.succ v t hvE
    rcases Finset.mem_union.mp hp with hp|hp
    · rcases Finset.mem_union.mp hp with hp|hp
      · have := hg.LM _ hp t ht
        omega
      · exact Or.inl (habove _ hp (by omega))
    · right
      by_contra hne
      have hc' := prefix_col_capacity hg hvE
      have hh := two_col_capacity hg.right_sub hp hz hne
      rw [hr,hm] at hh
      omega
  have hLnon : L.Nonempty := Finset.card_pos.mp (by omega)
  let a := L.min' hLnon
  let b := L.max' hLnon
  have ha : a∈L := Finset.min'_mem _ _
  have hb : b∈L := Finset.max'_mem _ _
  have hle : a≤b := Finset.min'_le _ _ hb
  have hab : a<b := by
    by_contra! hn
    have hs : L.card≤1 := Finset.card_le_one.mpr (by
      intro v hv v' hv'
      have h1 : a≤v := Finset.min'_le _ _ hv
      have h2 : v≤b := Finset.le_max' _ _ hv
      have h3 : a≤v' := Finset.min'_le _ _ hv'
      have h4 : v'≤b := Finset.le_max' _ _ hv'
      omega)
    omega
  have hL : L={a,b} := by
    apply (Finset.eq_of_subset_of_card_le (by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      exact hv.elim (· ▸ ha) (· ▸ hb)) (by simp [hl,ne_of_lt hab])).symm
  have hzgt := hg.MR u hu z hz
  have hsa := hsuc a ha
  have hsb := hsuc b hb
  have hza : 2*t-a=z := by omega
  have hub : 2*t-b=u := by omega
  have hwab : w=a ∨ w=b := by
    have hh := hwL
    rw [hL] at hh
    simpa using hh
  have hwb : w=b := by
    have hzz : z=2*u-w := rfl
    omega
  have hEbt : (b,t)∈E := hfull (Finset.mem_product.mpr ⟨hb,ht'⟩)
  have hgap : t-b=u-t := by omega
  have hmid : a<2*b-t ∧ 2*b-t<b := by
    have hzz : z=2*u-w := rfl
    omega
  have hcL := hfill b t hEbt a ha hmid.1 hmid.2
  rw [hL] at hcL
  simp only [Finset.mem_insert,Finset.mem_singleton] at hcL
  omega

theorem actual_left_closed {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) :
    LeftGapClosed (Lcut G k N) (cutEdges S G (k+N)) := by
  intro w t he a ha hlt hlt'
  obtain ⟨hw,_,hwcut,_,hs,hd⟩ := mem_cutEdges.mp he
  have haG := (Finset.mem_filter.mp ha).1
  have hlow := (h.interior a haG).1
  have hhigh := (h.interior w hw).2
  have hd' : t-w ∣ 2*w-t := by
    convert Int.dvd_sub hd (dvd_refl (t-w)) using 1; ring
  exact Finset.mem_filter.mpr
    ⟨h.multiples _ hs _ (by omega) (by omega) hd',by omega⟩

theorem actual_right_closed {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) :
    RightGapClosed (Rcut G k N) (cutEdges S G (k+2*N)) := by
  intro t z he a ha hlt hlt'
  obtain ⟨_,hz,_,hzcut,hs,hd⟩ := mem_cutEdges.mp he
  have haG := (Finset.mem_filter.mp ha).1
  have hlow := (h.interior z hz).1
  have hhigh := (h.interior a haG).2
  have hd' : z-t ∣ 2*z-t := by
    have hh := Int.dvd_add hd (dvd_refl (z-t))
    have hh' := Int.dvd_add hh (dvd_refl (z-t))
    convert hh' using 1; ring
  exact Finset.mem_filter.mpr
    ⟨h.multiples _ hs _ (by omega) (by omega) hd',by omega⟩

theorem regular_thirteen_not_273 {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=13)
    (hreg : ∀ a∈S,a<N ∨ ¬ N∣k) :
    ¬ ((Lcut G k N).card=2 ∧ (Mcut G k N).card=7 ∧ (Rcut G k N).card=3) := by
  rintro ⟨hl,hm,hr⟩
  exact geometry_thirteen_not_273 (actual_geometry h hN hreg)
    (actual_left_closed h) hl hm hr
    ((cut_card h hN hreg _ (Or.inl rfl)).trans hS)
    ((cut_card h hN hreg _ (Or.inr rfl)).trans hS)

#print axioms geometry_thirteen_not_273
#print axioms actual_left_closed
#print axioms actual_right_closed

#print axioms two_col_capacity
#print axioms one_col_capacity
#print axioms prefix_col_capacity
#print axioms regular_thirteen_not_273


/-- Reverse the ordered geometry without changing the convention for
the actual cut endpoints. The new sets are images, not new half-open cuts. -/
def reversePoints (A : Finset ℤ) : Finset ℤ := A.image (fun a => -a)
def reverseEdges (E : Finset Edge) : Finset Edge := E.image (fun e => (-e.2,-e.1))

theorem mem_reversePoints {A : Finset ℤ} {a : ℤ} :
    a∈reversePoints A ↔ -a∈A := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
    have hh : b= -a := by omega
    rwa [← hh]
  · intro h
    exact Finset.mem_image.mpr ⟨-a,h,by simp⟩

theorem mem_reverseEdges {E : Finset Edge} {a b : ℤ} :
    (a,b)∈reverseEdges E ↔ (-b,-a)∈E := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hh,he⟩ := Finset.mem_image.mp h
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change -y=a at h1
    change -x=b at h2
    have hxy : (x,y)=(-b,-a) := Prod.ext (by omega) (by omega)
    rwa [← hxy]
  · intro h
    exact Finset.mem_image.mpr ⟨(-b,-a),h,by simp⟩

theorem reversePoints_card (A : Finset ℤ) : (reversePoints A).card=A.card := by
  apply Finset.card_image_of_injective
  intro a b h
  change -a = -b at h
  omega

theorem reverseEdges_card (E : Finset Edge) : (reverseEdges E).card=E.card := by
  apply Finset.card_image_of_injective
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change -a.2 = -b.2 at h1
  change -a.1 = -b.1 at h2
  exact Prod.ext (by omega) (by omega)

theorem reverse_geometry {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) :
    Geometry (reversePoints R) (reversePoints M) (reversePoints L)
      (reverseEdges F) (reverseEdges E) := by
  classical
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w hw t ht
    have hh := h.MR (-t) (mem_reversePoints.mp ht) (-w) (mem_reversePoints.mp hw)
    omega
  · intro t ht z hz
    have hh := h.LM (-z) (mem_reversePoints.mp hz) (-t) (mem_reversePoints.mp ht)
    omega
  · rintro ⟨w,t⟩ he
    obtain ⟨ht,hw⟩ := Finset.mem_product.mp (h.right_sub (mem_reverseEdges.mp he))
    exact Finset.mem_product.mpr ⟨mem_reversePoints.mpr hw,mem_reversePoints.mpr ht⟩
  · rintro ⟨t,z⟩ he
    obtain ⟨hz,ht⟩ := Finset.mem_product.mp (h.left_sub (mem_reverseEdges.mp he))
    exact Finset.mem_product.mpr ⟨mem_reversePoints.mpr ht,mem_reversePoints.mpr hz⟩
  · intro w t he
    have hp := h.pred (-t) (-w) (mem_reverseEdges.mp he)
    have hneg : -(2*t-w)=2*(-t)-(-w) := by omega
    simp only [Finset.mem_union,mem_reversePoints,hneg] at *
    tauto
  · intro t z he
    have hp := h.succ (-z) (-t) (mem_reverseEdges.mp he)
    have hneg : -(2*t-z)=2*(-t)-(-z) := by omega
    simp only [Finset.mem_union,mem_reversePoints,hneg] at *
    tauto
  · intro w t he hz
    apply mem_reverseEdges.mpr
    have hneg : -(2*t-w)=2*(-t)-(-w) := by omega
    rw [hneg]
    apply h.backward _ _ (mem_reverseEdges.mp he)
    rwa [mem_reversePoints,hneg] at hz
  · intro t z he hw
    apply mem_reverseEdges.mpr
    have hneg : -(2*t-z)=2*(-t)-(-z) := by omega
    rw [hneg]
    apply h.forward _ _ (mem_reverseEdges.mp he)
    rwa [mem_reversePoints,hneg] at hw
  · rintro ⟨a,b⟩ he ⟨c,d⟩ hf hh
    have hgap : (-a)-(-b)=(-c)-(-d) := by dsimp at hh; omega
    have hg := h.gap_right (-b,-a) (mem_reverseEdges.mp he)
      (-d,-c) (mem_reverseEdges.mp hf) hgap
    have h1 := congrArg Prod.fst hg
    have h2 := congrArg Prod.snd hg
    exact Prod.ext (by dsimp at h2; omega) (by dsimp at h1; omega)
  · rintro ⟨a,b⟩ he ⟨c,d⟩ hf hh
    have hgap : (-a)-(-b)=(-c)-(-d) := by dsimp at hh; omega
    have hg := h.gap_left (-b,-a) (mem_reverseEdges.mp he)
      (-d,-c) (mem_reverseEdges.mp hf) hgap
    have h1 := congrArg Prod.fst hg
    have h2 := congrArg Prod.snd hg
    exact Prod.ext (by dsimp at h2; omega) (by dsimp at h1; omega)

theorem reverse_gap_closed {R : Finset ℤ} {F : Finset Edge}
    (h : RightGapClosed R F) : LeftGapClosed (reversePoints R) (reverseEdges F) := by
  intro w t he a ha hlt hlt'
  apply mem_reversePoints.mpr
  have hp := h (-t) (-w) (mem_reverseEdges.mp he) (-a)
    (mem_reversePoints.mp ha) (by omega) (by omega)
  convert hp using 1; ring

theorem regular_thirteen_not_372 {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=13)
    (hreg : ∀ a∈S,a<N ∨ ¬ N∣k) :
    ¬ ((Lcut G k N).card=3 ∧ (Mcut G k N).card=7 ∧ (Rcut G k N).card=2) := by
  rintro ⟨hl,hm,hr⟩
  apply geometry_thirteen_not_273 (reverse_geometry (actual_geometry h hN hreg))
    (reverse_gap_closed (actual_right_closed h))
  · rwa [reversePoints_card]
  · rwa [reversePoints_card]
  · rwa [reversePoints_card]
  · rw [reverseEdges_card]
    exact (cut_card h hN hreg _ (Or.inr rfl)).trans hS
  · rw [reverseEdges_card]
    exact (cut_card h hN hreg _ (Or.inl rfl)).trans hS

theorem actual_thirteen_profiles {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=13)
    (hreg : ∀ a∈S,a<N ∨ ¬ N∣k) (hG : G.card≤12) :
    let l := (Lcut G k N).card
    let m := (Mcut G k N).card
    let r := (Rcut G k N).card
    (l=3 ∧ m=5 ∧ r=4) ∨ (l=4 ∧ m=5 ∧ r=3) ∨
    (l=3 ∧ m=6 ∧ r=3) ∨ (l=4 ∧ m=4 ∧ r=4) := by
  classical
  dsimp only
  have hg := actual_geometry h hN hreg
  have he := (cut_card h hN hreg _ (Or.inl rfl)).trans hS
  have hf := (cut_card h hN hreg _ (Or.inr rfl)).trans hS
  have hsum := (cut_partition G k N hN).2.le.trans hG
  have h1 := Finset.card_le_card hg.left_sub
  have h2 := Finset.card_le_card hg.right_sub
  rw [he,Finset.card_product] at h1
  rw [hf,Finset.card_product] at h2
  have hLn : (Lcut G k N).Nonempty := Finset.card_pos.mp (by
    by_contra! hn
    simp [show (Lcut G k N).card=0 by omega] at h1)
  have hRn : (Rcut G k N).Nonempty := Finset.card_pos.mp (by
    by_contra! hn
    simp [show (Rcut G k N).card=0 by omega] at h2)
  have h3 := extreme_capacity hg hLn hRn
  rw [he,hf] at h3
  rcases thirteen_profiles _ _ _ hsum h1 h2 h3 (regular_thirteen_not_353 h hN hS hreg)
    with hp|hp|hp|hp|hp|hp
  · exact False.elim (regular_thirteen_not_273 h hN hS hreg hp)
  · exact False.elim (regular_thirteen_not_372 h hN hS hreg hp)
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr hp))

#print axioms reverse_geometry
#print axioms reverse_gap_closed
#print axioms regular_thirteen_not_372
#print axioms actual_thirteen_profiles


/-- A missing interior predecessor violates the explicit arithmetic
closure even though the edge is a perfectly legal pair of coordinates. -/
theorem gap_closure_falsifier :
    ¬ LeftGapClosed ({2,6} : Finset ℤ) ({(6,8)} : Finset Edge) := by
  intro h
  have hh := h 6 8 (by decide) 2 (by decide) (by decide) (by decide)
  exact (by decide : ¬ (2*6-8 : ℤ) ∈ ({2,6} : Finset ℤ)) hh

/-- Equality in a one-row capacity bound is attainable. -/
theorem one_row_sharp_control :
    let L : Finset ℤ := {1,2}
    let M : Finset ℤ := {4,5,6}
    let E : Finset Edge := {(1,4),(2,4),(2,5),(2,6)}
    E ⊆ L ×ˢ M ∧
      E.card=(L.card-1)*M.card+(row E 1 M).card ∧
      L.erase 1 ×ˢ M ⊆ E := by decide

#print axioms gap_closure_falsifier
#print axioms one_row_sharp_control

end Erdos650Thirteen

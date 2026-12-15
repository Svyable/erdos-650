import RankColors
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

/-! Transfer the kernel-checked rank patterns back to actual finite sets
of integer coordinates. No bound on the coordinate values is required. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace Erdos650RankColors
open Finset

noncomputable def coord (A : Finset Int) (i : Nat) : Int :=
  if h : i<A.card then A.orderEmbOfFin rfl ⟨i,h⟩ else 0

theorem coord_strict (A : Finset Int) (i j : Nat) (hij : i<j) (hj : j<A.card) :
    coord A i < coord A j := by
  have hi : i<A.card := by omega
  rw [coord, dite_eq_left hi, coord, dite_eq_left hj]
  exact (A.orderEmbOfFin rfl).strictMono hij

theorem coord_surj (A : Finset Int) (t : Int) (ht : t∈A) :
    ∃ i, i<A.card ∧ coord A i=t := by
  let j : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨t,ht⟩
  refine ⟨j.val,j.isLt,?_⟩
  rw [coord,dite_eq_left j.isLt,← Finset.coe_orderIsoOfFin_apply]
  change ((A.orderIsoOfFin rfl) ((A.orderIsoOfFin rfl).symm ⟨t,ht⟩) : A).val=t
  rw [OrderIso.apply_symm_apply]

theorem coord_inj (A : Finset Int) {i j : Nat} (hi : i<A.card) (hj : j<A.card)
    (he : coord A i=coord A j) : i=j := by
  by_cases h : i<j
  · exact False.elim ((Int.ne_of_lt (coord_strict A i j h hj)) he)
  · by_cases h' : j<i
    · exact False.elim ((Int.ne_of_lt (coord_strict A j i h' hi)) he.symm)
    · omega

noncomputable def color (A : Finset Int) (t : Int) : Nat :=
  if ht : t∈A then Classical.choose (coord_surj A t ht) else 0

theorem color_spec (A : Finset Int) (t : Int) (ht : t∈A) :
    color A t<A.card ∧ coord A (color A t)=t := by
  rw [color,dite_eq_left ht]
  exact Classical.choose_spec (coord_surj A t ht)

noncomputable def point (A B : Finset Int) (i : Nat) : Int × Int :=
  (coord A (i/B.card),coord B (i%B.card))

theorem point_inj (A B : Finset Int) (hB : 0<B.card)
    {i j : Nat} (hi : i<A.card*B.card) (hj : j<A.card*B.card)
    (he : point A B i=point A B j) : i=j := by
  have hr := coord_inj A ((Nat.div_lt_iff_lt_mul hB).mpr hi)
    ((Nat.div_lt_iff_lt_mul hB).mpr hj) (congrArg Prod.fst he)
  have hc := coord_inj B (Nat.mod_lt i hB) (Nat.mod_lt j hB) (congrArg Prod.snd he)
  calc
    i = i%B.card+B.card*(i/B.card) := (Nat.mod_add_div _ _).symm
    _ = j%B.card+B.card*(j/B.card) := by rw [hr,hc]
    _ = j := Nat.mod_add_div _ _

theorem point_surj (A B : Finset Int) (hB : 0<B.card)
    (p : Int × Int) (hp : p∈A ×ˢ B) :
    ∃ i, i<A.card*B.card ∧ point A B i=p := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  obtain ⟨r,hr,hre⟩ := coord_surj A p.1 ha
  obtain ⟨c,hc,hce⟩ := coord_surj B p.2 hb
  refine ⟨B.card*r+c,?_,?_⟩
  · have hh := Nat.mul_le_mul_left B.card (show r+1≤A.card by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm B.card A.card] at hh
    omega
  · unfold point
    rw [Nat.mul_add_div hB,Nat.div_eq_of_lt hc,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hc,hre,hce]

noncomputable def gridColor (A B D : Finset Int) (P : Finset (Int×Int)) (i : Nat) : Option Nat :=
  if point A B i∈P then some (color D ((point A B i).1+(point A B i).2)) else none

theorem gridColor_some {A B D : Finset Int} {P : Finset (Int×Int)} {i k : Nat}
    (h : gridColor A B D P i=some k) :
    point A B i∈P ∧ color D ((point A B i).1+(point A B i).2)=k := by
  unfold gridColor at h
  split at h
  · exact ⟨by assumption,Option.some.inj h⟩
  · contradiction

/-- Exactly nine actual cells become exactly nine encoded positions. -/
theorem pick_grid_length (A B D : Finset Int) (P : Finset (Int×Int))
    (hB : 0<B.card) (hsub : P⊆A ×ˢ B) :
    (pick (gridColor A B D P) (List.range (A.card*B.card))).length=P.card := by
  classical
  let I := (Finset.range (A.card*B.card)).filter (fun i => point A B i∈P)
  have himage : I.image (point A B)=P := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hi).2
    · intro hp
      obtain ⟨i,hi,he⟩ := point_surj A B hB p (hsub hp)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he ▸ hp⟩,he⟩
  have hinj : Set.InjOn (point A B) (I : Set Nat) := by
    intro i hi j hj he
    exact point_inj A B hB (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) he
  have hcard : I.card=P.card := (Finset.card_image_of_injOn hinj).symm.trans (congrArg Finset.card himage)
  let L := (List.range (A.card*B.card)).filter
    (fun i => ((gridColor A B D P i).map (fun k => (i,k))).isSome)
  have hL : L.toFinset=I := by
    ext i
    simp [L,I,gridColor,List.mem_range]
  unfold pick
  rw [List.length_filterMap_eq_countP,List.countP_eq_length_filter]
  change L.length=P.card
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),hL,hcard]

/-- The eight-cell capacity for the complete coordinate budget eleven. -/
theorem grid_eight_capacity (A B D : Finset Int) (P : Finset (Int×Int))
    (hc : A.card+B.card+D.card≤11)
    (hsub : P⊆A ×ˢ B)
    (hsum : ∀ p∈P, p.1+p.2∈D)
    (hdiff : Set.InjOn (fun p : Int×Int => p.1-p.2) (P : Set (Int×Int))) :
    P.card≤8 := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨Q,hQP,hQ⟩ := Finset.exists_subset_card_eq (show 9≤P.card by omega)
  let g := gridColor A B D Q
  have hAB : 9≤A.card*B.card := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_product] at h
    omega
  let f (p : Int×Int) := (p.1,p.1+p.2)
  let e (p : Int×Int) := (p.2,p.1+p.2)
  have hf : Function.Injective f := by
    intro p q h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [f] at h1 h2
    exact Prod.ext h1 (by omega)
  have he : Function.Injective e := by
    intro p q h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [e] at h1 h2
    exact Prod.ext (by omega) h1
  have hAD : 9≤A.card*D.card := by
    have hs : P.image f⊆A ×ˢ D := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).1,hsum p hp⟩
    have h := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hf,Finset.card_product] at h
    omega
  have hBD : 9≤B.card*D.card := by
    have hs : P.image e⊆B ×ˢ D := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).2,hsum p hp⟩
    have h := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ he,Finset.card_product] at h
    omega
  have hB : 0<B.card := by
    by_cases h : B.card=0
    · rw [h,Nat.mul_zero] at hAB
      omega
    · omega
  have hcases : patterns A.card B.card D.card=[] ∨
      (A.card=4 ∧ B.card=4 ∧ D.card=3) := by
    rcases dimension_cases hAB hAD hBD hc with h|h
    · exact Or.inl (empty_shape_patterns _ h)
    · exact Or.inr h
  have hlen := pick_grid_length A B D Q hB (hQP.trans hsub)
  rw [hQ] at hlen
  have hk : ∀ i, i<A.card*B.card → ∀ k, g i=some k → k<D.card := by
    intro i _ k h
    obtain ⟨hp,he⟩ := gridColor_some h
    rw [← he]
    exact (color_spec D _ (hsum _ (hQP hp))).1
  have hr : Realizes B.card (coord A) (coord B) (coord D)
      (pick g (List.range (A.card*B.card))).reverse := by
    constructor
    · intro u hu
      obtain ⟨_,hg⟩ := mem_pick.mp (List.mem_reverse.mp hu)
      obtain ⟨hp,he⟩ := gridColor_some hg
      have hz := (color_spec D _ (hsum _ (hQP hp))).2
      rw [he] at hz
      exact hz.symm
    · intro u hu v hv hne he
      obtain ⟨hui,hug⟩ := mem_pick.mp (List.mem_reverse.mp hu)
      obtain ⟨hvi,hvg⟩ := mem_pick.mp (List.mem_reverse.mp hv)
      have hp := (gridColor_some hug).1
      have hq := (gridColor_some hvg).1
      have heq : point A B u.1=point A B v.1 := hdiff (hQP hp) (hQP hq) he
      exact hne (point_inj A B hB (List.mem_range.mp hui) (List.mem_range.mp hvi) heq)
  exact ranked_nine_impossible A.card B.card D.card hB hcases g (coord A) (coord B) (coord D)
    (coord_strict A) (coord_strict B) (coord_strict D) hk hlen hr

/-- Three-term progressions with pairwise distinct gaps and an eleven
coordinate budget. The endpoint transform preserves the exact gap. -/
theorem ap_eleven_eight (L M R : Finset Int) (P : Finset (Int×Int))
    (ht : L.card+M.card+R.card≤11) (hsub : P⊆L ×ˢ M)
    (hap : ∀ p∈P, 2*p.2-p.1∈R)
    (hgap : Set.InjOn (fun p : Int×Int => p.2-p.1) (P : Set (Int×Int))) :
    P.card≤8 := by
  let f (p : Int×Int) := (p.1,2*p.2-p.1)
  let d (m : Int) := 2*m
  have hf : Function.Injective f := by
    intro p q he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [f] at h1 h2
    exact Prod.ext h1 (by omega)
  have hd : Function.Injective d := by
    intro a b he
    dsimp [d] at he
    omega
  have hcard := Finset.card_image_of_injective P hf
  have hD := Finset.card_image_of_injective M hd
  have hsub' : P.image f⊆L ×ˢ R := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).1,hap p hp⟩
  have hsum : ∀ q∈P.image f,q.1+q.2∈M.image d := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨p.2,(Finset.mem_product.mp (hsub hp)).2,by dsimp [f,d]; omega⟩
  have hdiff : Set.InjOn (fun p : Int×Int => p.1-p.2) (P.image f : Set (Int×Int)) := by
    intro q hq r hr he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hr
    have hpt : p=t := hgap hp ht' (by
      change p.2-p.1=t.2-t.1
      dsimp [f] at he
      omega)
    exact congrArg f hpt
  have h := grid_eight_capacity L R (M.image d) (P.image f) (by omega) hsub' hsum hdiff
  omega

/-- The changed demand at twelve labels: regular obstructions now need
at least 43 occupied pair slots, not 41. -/
theorem regular_twelve_gate {P t h : Nat}
    (hc : P+2*t+h=60) (ht : t≤8) (hh : h≤1) : 43≤P := by omega

/-- A sharp, genuinely realizable eight-cell grid (not a multiples
neighborhood). Its distinct differences are certified by image cardinality. -/
theorem sharp_grid_eight :
    ∃ A B D : Finset Int, ∃ P : Finset (Int×Int),
      A.card+B.card+D.card=11 ∧ P.card=8 ∧ P⊆A ×ˢ B ∧
      (∀ p∈P, p.1+p.2∈D) ∧
      Set.InjOn (fun p : Int×Int => p.1-p.2) (P : Set (Int×Int)) := by
  let A : Finset Int := {0,1,2}
  let B : Finset Int := {0,1,4,5}
  let D : Finset Int := {1,2,5,6}
  let P : Finset (Int×Int) :=
    {(0,1),(0,5),(1,0),(1,1),(1,4),(1,5),(2,0),(2,4)}
  refine ⟨A,B,D,P,by decide,by decide,by decide,by decide,?_⟩
  exact Finset.injOn_of_card_image_eq (by decide)

#print axioms coord_strict
#print axioms coord_surj
#print axioms coord_inj
#print axioms color_spec
#print axioms point_inj
#print axioms point_surj
#print axioms gridColor_some
#print axioms pick_grid_length
#print axioms grid_eight_capacity
#print axioms ap_eleven_eight
#print axioms regular_twelve_gate
#print axioms sharp_grid_eight
end Erdos650RankColors

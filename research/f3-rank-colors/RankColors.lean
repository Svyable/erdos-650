import Lean

/-! A reflected order-rank relaxation of restricted sum/difference grids.
The rank of each sum is a color; only monotonicity and crossed-cell
exclusion are used in the finite search. Arithmetic is restored afterward. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Erdos650RankColors
abbrev Cell := Nat × Nat -- row-major position, sum color

def row (C : Nat) (u : Cell) : Nat := u.1 / C
def col (C : Nat) (u : Cell) : Nat := u.1 % C

def rankOK (C : Nat) (u v : Cell) : Bool :=
  !(decide (row C u ≤ row C v ∧ col C u ≤ col C v)) || decide (u.2 < v.2)

def pick (g : Nat → Option Nat) (L : List Nat) : List Cell :=
  L.filterMap (fun i => (g i).map (fun k => (i,k)))

def gen (C K : Nat) : List Nat → Nat → List Cell → List (List Cell)
  | [], need, acc => if need=0 then [acc] else []
  | i::L, need, acc =>
    if need=0 then [acc]
    else if L.length+1 < need then []
    else gen C K L need acc ++
      ((List.range K).filter (fun k => acc.all (fun u => rankOK C u (i,k)))).flatMap
        (fun k => gen C K L (need-1) ((i,k)::acc))

theorem pick_length_le (g : Nat → Option Nat) (L : List Nat) : (pick g L).length ≤ L.length := by
  exact List.length_filterMap_le _ _

/-- Completeness of the enumerator for an actual rank function. The search
is an over-approximation, so no claim of arithmetic realization is needed. -/
theorem gen_complete (C K : Nat) (g : Nat → Option Nat) (L : List Nat)
    (acc : List Cell)
    (hk : ∀ i∈L, ∀ k, g i=some k → k<K)
    (ha : ∀ u∈acc, ∀ i∈L, ∀ k, g i=some k → rankOK C u (i,k)=true)
    (hp : L.Pairwise (fun i j => ∀ k l, g i=some k → g j=some l → rankOK C (i,k) (j,l)=true)) :
    (pick g L).reverse ++ acc ∈ gen C K L (pick g L).length acc := by
  induction L generalizing acc with
  | nil => simp [pick,gen]
  | cons i L ih =>
    have hpair := List.pairwise_cons.mp hp
    have htail : ∀ j∈L, ∀ k, g j=some k → k<K := fun j hj => hk j (by simp [hj])
    have hlen := pick_length_le g L
    by_cases hz : (pick g (i::L)).length=0
    · have he : pick g (i::L)=[] := List.length_eq_zero_iff.mp hz
      simp [gen,he]
    · cases he : g i with
      | none =>
        have he' : pick g (i::L)=pick g L := by simp [pick,he]
        rw [he'] at hz ⊢
        simp only [gen,hz,ite_false]
        have hn : ¬ L.length+1 < (pick g L).length := by omega
        simp only [hn,ite_false,List.mem_append]
        exact Or.inl (ih acc htail (fun u hu j hj => ha u hu j (by simp [hj])) hpair.2)
      | some k =>
        have he' : pick g (i::L)=(i,k)::pick g L := by simp [pick,he]
        rw [he']
        simp only [List.length_cons,gen,Nat.add_one_ne_zero,ite_false]
        have hn : ¬ L.length+1 < (pick g L).length+1 := by omega
        simp only [hn,ite_false,Nat.add_sub_cancel,List.reverse_cons,List.append_assoc,List.singleton_append,List.mem_append]
        apply Or.inr
        apply List.mem_flatMap.mpr
        refine ⟨k,?_,?_⟩
        · apply List.mem_filter.mpr
          exact ⟨List.mem_range.mpr (hk i (by simp) k he), List.all_eq_true.mpr
            (fun u hu => ha u hu i (by simp) k he)⟩
        · apply ih ((i,k)::acc) htail _ hpair.2
          intro u hu j hj l hl
          rcases List.mem_cons.mp hu with rfl|hu
          · exact hpair.1 j hj k l he hl
          · exact ha u hu j (by simp [hj]) l hl

def crossPos (C : Nat) (u v : Cell) : Nat := row C u*C+col C v

def hasPos (L : List Cell) (i : Nat) : Bool := L.any (fun u => u.1==i)

def crossOK (C : Nat) (L : List Cell) : Bool :=
  L.all (fun u => L.all (fun v =>
    !(decide (u.1≠v.1 ∧ u.2=v.2) && hasPos L (crossPos C u v) && hasPos L (crossPos C v u))))

def patterns (R C K : Nat) : List (List Cell) :=
  (gen C K (List.range (R*C)) 9 []).filter (crossOK C)

-- Reversed row-major order is the actual accumulator order.
def patternA : List Cell := [(13,2),(12,1),(10,2),(9,1),(7,2),(6,1),(4,0),(3,1),(1,0)]
def patternB : List Cell := [(14,2),(12,1),(11,2),(9,1),(8,0),(6,1),(5,0),(3,1),(2,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem patterns344 : patterns 3 4 4 = [] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem patterns434 : patterns 4 3 4 = [] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem patterns443 : patterns 4 4 3 = [patternB,patternA] ∨ patterns 4 4 3 = [patternA,patternB] := by decide +kernel

/-- All other dimension triples compatible with nine cells, three
injective pair projections, and total coordinate budget eleven. -/
def emptyShapes : List (Nat × Nat × Nat) :=
  [(3,3,3),(3,3,4),(3,4,3),(4,3,3),(3,3,5),(3,5,3),(5,3,3),(3,4,4),(4,3,4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem empty_shape_patterns :
    ∀ t ∈ emptyShapes, patterns t.1 t.2.1 t.2.2=[] := by
  intro t ht
  simp only [emptyShapes,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with h|h|h|h|h|h|h|h|h <;> subst t <;> decide +kernel

/-- Tiny independent dimension certificate. -/
theorem dimension_certificate :
    ∀ r c k : Fin 12, 9≤r.val*c.val → 9≤r.val*k.val →
      9≤c.val*k.val → r.val+c.val+k.val≤11 →
      (r.val,c.val,k.val)∈emptyShapes ∨
        (r.val=4 ∧ c.val=4 ∧ k.val=3) := by decide +kernel

theorem dimension_cases {R C K : Nat} (hRC : 9≤R*C) (hRK : 9≤R*K)
    (hCK : 9≤C*K) (ht : R+C+K≤11) :
    (R,C,K)∈emptyShapes ∨ (R=4 ∧ C=4 ∧ K=3) :=
  dimension_certificate ⟨R,by omega⟩ ⟨C,by omega⟩ ⟨K,by omega⟩ hRC hRK hCK ht

/-- Arithmetic realization of a rank-colored list. This is separate from
its finite order relaxation. -/
def Realizes (C : Nat) (x y z : Nat → Int) (L : List Cell) : Prop :=
  (∀ u∈L, x (row C u)+y (col C u)=z u.2) ∧
  (∀ u∈L, ∀ v∈L, u.1≠v.1 → x (row C u)-y (col C u)≠x (row C v)-y (col C v))

theorem patternA_impossible (x y z : Nat → Int) : ¬ Realizes 4 x y z patternA := by
  intro h
  have h1 := h.1 (1,0) (by decide)
  have h2 := h.1 (3,1) (by decide)
  have h3 := h.1 (4,0) (by decide)
  have h4 := h.1 (6,1) (by decide)
  have h5 := h.1 (7,2) (by decide)
  have h6 := h.1 (9,1) (by decide)
  have h7 := h.1 (10,2) (by decide)
  have h8 := h.1 (12,1) (by decide)
  have h9 := h.1 (13,2) (by decide)
  have hn := h.2 (1,0) (by decide) (6,1) (by decide) (by decide)
  simp [row,col] at h1 h2 h3 h4 h5 h6 h7 h8 h9 hn
  omega

theorem patternB_impossible (x y z : Nat → Int) : ¬ Realizes 4 x y z patternB := by
  intro h
  have h1 := h.1 (2,0) (by decide)
  have h2 := h.1 (3,1) (by decide)
  have h3 := h.1 (5,0) (by decide)
  have h4 := h.1 (6,1) (by decide)
  have h5 := h.1 (8,0) (by decide)
  have h6 := h.1 (9,1) (by decide)
  have h7 := h.1 (11,2) (by decide)
  have h8 := h.1 (12,1) (by decide)
  have h9 := h.1 (14,2) (by decide)
  have hn := h.2 (6,1) (by decide) (11,2) (by decide) (by decide)
  simp [row,col] at h1 h2 h3 h4 h5 h6 h7 h8 h9 hn
  omega

/-- Membership in an encoded list retains both its position and its color. -/
theorem mem_pick {g : Nat → Option Nat} {L : List Nat} {u : Cell} :
    u ∈ pick g L ↔ u.1∈L ∧ g u.1=some u.2 := by
  rcases u with ⟨i,k⟩
  unfold pick
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j,hj,h⟩
    cases he : g j with
    | none => simp [he] at h
    | some v =>
      simp [he] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨hj,he⟩
  · rintro ⟨hi,hk⟩
    exact ⟨i,hi,by simp [hk]⟩

theorem row_cross {C : Nat} (hC : 0<C) (u v : Cell) (k : Nat) :
    row C (crossPos C u v,k)=row C u := by
  change ((u.1/C)*C+v.1%C)/C=u.1/C
  rw [Nat.mul_comm (u.1/C) C, Nat.mul_add_div hC,
    Nat.div_eq_of_lt (Nat.mod_lt _ hC), Nat.add_zero]

theorem col_cross {C : Nat} (u v : Cell) (k : Nat) :
    col C (crossPos C u v,k)=col C v := by
  change ((u.1/C)*C+v.1%C)%C=v.1%C
  rw [Nat.mul_comm (u.1/C) C, Nat.mul_add_mod, Nat.mod_mod]

/-- Crossed-cell exclusion follows from the actual distinct-difference
hypothesis, not merely from the rank ordering. -/
theorem crossOK_of_realizes {C : Nat} (hC : 0<C) {x y z : Nat → Int} {L : List Cell}
    (hr : Realizes C x y z L) : crossOK C L=true := by
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  by_cases h : u.1≠v.1 ∧ u.2=v.2
  · by_cases h1 : hasPos L (crossPos C u v)=true
    · by_cases h2 : hasPos L (crossPos C v u)=true
      · exfalso
        obtain ⟨a,ha,hea⟩ := List.any_eq_true.mp h1
        obtain ⟨b,hb,heb⟩ := List.any_eq_true.mp h2
        have hapos : a.1=crossPos C u v := by simpa using hea
        have hbpos : b.1=crossPos C v u := by simpa using heb
        have hra : row C a=row C u := by
          rcases a with ⟨i,k⟩
          change i=crossPos C u v at hapos
          subst i
          exact row_cross hC u v k
        have hca : col C a=col C v := by
          rcases a with ⟨i,k⟩
          change i=crossPos C u v at hapos
          subst i
          exact col_cross u v k
        have hrb : row C b=row C v := by
          rcases b with ⟨i,k⟩
          change i=crossPos C v u at hbpos
          subst i
          exact row_cross hC v u k
        have hcb : col C b=col C u := by
          rcases b with ⟨i,k⟩
          change i=crossPos C v u at hbpos
          subst i
          exact col_cross v u k
        have hab : a.1≠b.1 := by
          intro he
          have hr' : row C a=row C b := by unfold row; rw [he]
          have hc' : col C a=col C b := by unfold col; rw [he]
          have hru : u.1/C=v.1/C := by simpa [row,hra,hrb] using hra.symm.trans (hr'.trans hrb)
          have hcu : u.1%C=v.1%C := by simpa [col,hca,hcb] using hcb.symm.trans (hc'.symm.trans hca)
          exact h.1 (by
            calc
              u.1 = u.1%C+C*(u.1/C) := (Nat.mod_add_div _ _).symm
              _ = v.1%C+C*(v.1/C) := by rw [hru,hcu]
              _ = v.1 := Nat.mod_add_div _ _)
        have hsu := hr.1 u hu
        have hsv := hr.1 v hv
        rw [h.2] at hsu
        apply hr.2 a ha b hb hab
        rw [hra,hca,hrb,hcb]
        omega
      · have hh : hasPos L (crossPos C v u)=false := by cases he : hasPos L (crossPos C v u) <;> simp_all
        simp [h,h1,hh]
    · have hh : hasPos L (crossPos C u v)=false := by cases he : hasPos L (crossPos C u v) <;> simp_all
      simp [h,hh]
  · simp [h]

/-- A nine-cell realization in the three possible saturated dimensions
is impossible. Only the coordinate order and distinct differences are
used to justify the finite enumeration; the last two cases are exact
integer linear identities. -/
theorem ranked_nine_impossible (R C K : Nat)
    (hC : 0<C)
    (hc : patterns R C K=[] ∨ (R=4 ∧ C=4 ∧ K=3))
    (g : Nat → Option Nat) (x y z : Nat → Int)
    (hx : ∀ i j, i<j → j<R → x i<x j)
    (hy : ∀ i j, i<j → j<C → y i<y j)
    (hz : ∀ i j, i<j → j<K → z i<z j)
    (hk : ∀ i, i<R*C → ∀ k, g i=some k → k<K)
    (hlen : (pick g (List.range (R*C))).length=9)
    (hr : Realizes C x y z (pick g (List.range (R*C))).reverse) : False := by
  have hmem (i k : Nat) (hi : i<R*C) (he : g i=some k) :
      (i,k)∈(pick g (List.range (R*C))).reverse := by
    exact List.mem_reverse.mpr (mem_pick.mpr ⟨List.mem_range.mpr hi,he⟩)
  have hpair : (List.range (R*C)).Pairwise
      (fun i j => ∀ k l, g i=some k → g j=some l → rankOK C (i,k) (j,l)=true) := by
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j hi hj hij k l hki hlj
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have hRi : i/C<R := (Nat.div_lt_iff_lt_mul hC).mpr hi'
    have hRj : j/C<R := (Nat.div_lt_iff_lt_mul hC).mpr hj'
    have hCi := Nat.mod_lt i hC
    have hCj := Nat.mod_lt j hC
    have hki' := hk i hi' k hki
    have hlj' := hk j hj' l hlj
    by_cases h : i/C≤j/C ∧ i%C≤j%C
    · have hne : i/C<j/C ∨ i%C<j%C := by
        by_cases hq : i/C<j/C
        · exact Or.inl hq
        · apply Or.inr
          apply Classical.byContradiction
          intro hn
          have hq' : i/C=j/C := by omega
          have hr' : i%C=j%C := by omega
          have he : i=j := by
            calc
              i = i%C+C*(i/C) := (Nat.mod_add_div _ _).symm
              _ = j%C+C*(j/C) := by rw [hq',hr']
              _ = j := Nat.mod_add_div _ _
          omega
      have hxl : x (i/C)≤x (j/C) := by
        rcases Nat.lt_or_eq_of_le h.1 with hh|hh
        · exact Int.le_of_lt (hx _ _ hh hRj)
        · simp [hh]
      have hyl : y (i%C)≤y (j%C) := by
        rcases Nat.lt_or_eq_of_le h.2 with hh|hh
        · exact Int.le_of_lt (hy _ _ hh hCj)
        · simp [hh]
      have hlt : x (i/C)+y (i%C)<x (j/C)+y (j%C) := by
        rcases hne with hq|hq
        · have hh := hx _ _ hq hRj
          omega
        · have hh := hy _ _ hq hCj
          omega
      have hsi := hr.1 _ (hmem i k hi' hki)
      have hsj := hr.1 _ (hmem j l hj' hlj)
      change x (i/C)+y (i%C)=z k at hsi
      change x (j/C)+y (j%C)=z l at hsj
      have hkl : k<l := by
        apply Classical.byContradiction
        intro hn
        rcases Nat.lt_or_eq_of_le (by omega : l≤k) with hh|hh
        · have ht := hz _ _ hh hki'
          omega
        · rw [hh] at hsj
          omega
      simp [rankOK,row,col,hkl]
    · simp [rankOK,row,col,h]
  have he := gen_complete C K g (List.range (R*C)) []
    (fun i hi => hk i (List.mem_range.mp hi)) (by simp) hpair
  rw [hlen,List.append_nil] at he
  have hpatterns : (pick g (List.range (R*C))).reverse∈patterns R C K := by
    apply List.mem_filter.mpr
    exact ⟨he,crossOK_of_realizes hC hr⟩
  rcases hc with h|h
  · rw [h] at hpatterns
    simp at hpatterns
  · obtain ⟨rfl,rfl,rfl⟩ := h
    have hh : (pick g (List.range (4*4))).reverse=patternA ∨
        (pick g (List.range (4*4))).reverse=patternB := by
      rcases patterns443 with h|h
      · rw [h] at hpatterns
        simp at hpatterns
        exact hpatterns.symm
      · rw [h] at hpatterns
        simpa using hpatterns
    rcases hh with h|h
    · rw [h] at hr
      exact patternA_impossible x y z hr
    · rw [h] at hr
      exact patternB_impossible x y z hr

#print axioms empty_shape_patterns
#print axioms dimension_certificate
#print axioms dimension_cases
#print axioms mem_pick
#print axioms row_cross
#print axioms col_cross
#print axioms crossOK_of_realizes
#print axioms ranked_nine_impossible

#print axioms gen_complete
#print axioms patterns344
#print axioms patterns434
#print axioms patterns443
#print axioms patternA_impossible
#print axioms patternB_impossible
end Erdos650RankColors

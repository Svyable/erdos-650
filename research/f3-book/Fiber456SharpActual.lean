import F3Book.Fiber456SharpGrid

namespace F3Book.Sharp456
open Finset

def rowIndex (c : ℕ) : Fin 4 := ⟨c/6%4,by omega⟩
def colIndex (c : ℕ) : Fin 6 := ⟨c%6,by omega⟩

def gaps (a : Fin 4 → ℤ) (b : Fin 6 → ℤ) : Row :=
  ![a 1-a 0,a 2-a 1,a 3-a 2,b 1-b 0,b 2-b 1,b 3-b 2,b 4-b 3,b 5-b 4]

theorem gaps_pos {a : Fin 4 → ℤ} {b : Fin 6 → ℤ} (ha : StrictMono a) (hb : StrictMono b) :
    ∀ i, 0 < gaps a b i := by
  have a1 : a 0<a 1 := ha (by decide)
  have a2 : a 1<a 2 := ha (by decide)
  have a3 : a 2<a 3 := ha (by decide)
  have b1 : b 0<b 1 := hb (by decide)
  have b2 : b 1<b 2 := hb (by decide)
  have b3 : b 2<b 3 := hb (by decide)
  have b4 : b 3<b 4 := hb (by decide)
  have b5 : b 4<b 5 := hb (by decide)
  intro i
  fin_cases i <;> norm_num [gaps] <;> omega

set_option maxHeartbeats 1000000 in
theorem ev_sumRow (a : Fin 4 → ℤ) (b : Fin 6 → ℤ) (c : ℕ) (hc : c<24) :
    ev (gaps a b) (sumRow c) = a (rowIndex c)+b (colIndex c)-a 0-b 0 := by
  interval_cases c
  · change ev (gaps a b) (sumRow 0) = a 0+b 0-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 1) = a 0+b 1-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 2) = a 0+b 2-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 3) = a 0+b 3-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 4) = a 0+b 4-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 5) = a 0+b 5-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 6) = a 1+b 0-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 7) = a 1+b 1-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 8) = a 1+b 2-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 9) = a 1+b 3-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 10) = a 1+b 4-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 11) = a 1+b 5-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 12) = a 2+b 0-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 13) = a 2+b 1-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 14) = a 2+b 2-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 15) = a 2+b 3-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 16) = a 2+b 4-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 17) = a 2+b 5-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 18) = a 3+b 0-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 19) = a 3+b 1-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 20) = a 3+b 2-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 21) = a 3+b 3-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 22) = a 3+b 4-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (sumRow 23) = a 3+b 5-a 0-b 0
    norm_num [ev,sumRow,gaps,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1000000 in
theorem ev_diffRow (a : Fin 4 → ℤ) (b : Fin 6 → ℤ) (c : ℕ) (hc : c<24) :
    ev (gaps a b) (diffRow c) = b (colIndex c)-a (rowIndex c)-b 0+a 0 := by
  interval_cases c
  · change ev (gaps a b) (diffRow 0) = b 0-a 0-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 1) = b 1-a 0-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 2) = b 2-a 0-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 3) = b 3-a 0-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 4) = b 4-a 0-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 5) = b 5-a 0-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 6) = b 0-a 1-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 7) = b 1-a 1-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 8) = b 2-a 1-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 9) = b 3-a 1-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 10) = b 4-a 1-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 11) = b 5-a 1-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 12) = b 0-a 2-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 13) = b 1-a 2-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 14) = b 2-a 2-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 15) = b 3-a 2-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 16) = b 4-a 2-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 17) = b 5-a 2-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 18) = b 0-a 3-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 19) = b 1-a 3-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 20) = b 2-a 3-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 21) = b 3-a 3-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 22) = b 4-a 3-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring
  · change ev (gaps a b) (diffRow 23) = b 5-a 3-b 0+a 0
    norm_num [ev,diffRow,gaps,Fin.sum_univ_succ] <;> ring

theorem rowIndex_val {c : ℕ} (hc : c<24) : (rowIndex c).val = c/6 := by
  exact Nat.mod_eq_of_lt (show c/6<4 by omega)

/-- The abstract (4,5,6) upper endpoint, once the finite root check is closed. -/
theorem fiber_456_at_most13_of_closed (closed : search 5 0 [] 0 = false)
    {L R T : Finset ℕ} {E : Finset (ℕ×ℕ)}
    (hE : E ⊆ L ×ˢ R) (sep : ∀ a∈L, ∀ r∈R, a<r)
    (inj : ∀ e∈E, ∀ e'∈E, e.2-e.1=e'.2-e'.1 → e=e')
    (sums : ∀ e∈E, e.1+e.2∈T)
    (hl : L.card=4) (hm : T.card=5) (hr : R.card=6) : E.card ≤ 13 := by
  let a := L.orderEmbOfFin hl
  let b := R.orderEmbOfFin hr
  let ai : Fin 4 → ℤ := fun i => a i
  let bi : Fin 6 → ℤ := fun i => b i
  have am : StrictMono ai := fun i j h => by
    change (a i : ℤ) < (a j : ℤ)
    exact_mod_cast a.strictMono h
  have bm : StrictMono bi := fun i j h => by
    change (b i : ℤ) < (b j : ℤ)
    exact_mod_cast b.strictMono h
  let g := gaps ai bi
  let decode := fun c : ℕ => (a (rowIndex c),b (colIndex c))
  let F := (range 24).filter fun c => decode c ∈ E
  have bnd : ∀ c∈F, c<24 := fun c hc => mem_range.mp (mem_filter.mp hc).1
  have memE : ∀ c∈F, decode c∈E := fun c hc => (mem_filter.mp hc).2
  have ainj : Set.InjOn decode (range 24) := by
    intro c hc d hd he
    have hc' := mem_range.mp (mem_coe.mp hc)
    have hd' := mem_range.mp (mem_coe.mp hd)
    have he' : a (rowIndex c)=a (rowIndex d) ∧ b (colIndex c)=b (colIndex d) :=
      Prod.mk.inj he
    have er := congrArg Fin.val (a.injective he'.1)
    have ec := congrArg Fin.val (b.injective he'.2)
    rw [rowIndex_val hc',rowIndex_val hd'] at er
    change c%6=d%6 at ec
    omega
  have img : F.image decode=E := by
    ext e
    constructor
    · intro he
      obtain ⟨c,hc,rfl⟩ := mem_image.mp he
      exact memE c hc
    · intro he
      obtain ⟨ha,hb⟩ := mem_product.mp (hE he)
      have ha' : e.1∈Set.range a := by
        rw [show Set.range a = (L : Set ℕ) from L.range_orderEmbOfFin hl]
        exact ha
      have hb' : e.2∈Set.range b := by
        rw [show Set.range b = (R : Set ℕ) from R.range_orderEmbOfFin hr]
        exact hb
      obtain ⟨i,hi⟩ := ha'
      obtain ⟨j,hj⟩ := hb'
      let c := 6*i.val+j.val
      have hc : c<24 := by dsimp [c]; omega
      have hri : rowIndex c=i := by
        apply Fin.ext
        rw [rowIndex_val hc]
        dsimp [c]
        omega
      have hcj : colIndex c=j := by
        apply Fin.ext
        change c%6=j.val
        dsimp [c]
        omega
      have de : decode c=e := by
        change (a (rowIndex c),b (colIndex c))=e
        rw [hri,hcj]
        exact Prod.ext hi hj
      exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_range.mpr hc,by rw [de]; exact he⟩,de⟩
  have Fcard : F.card=E.card := by
    have hInj : Set.InjOn decode F := fun _ hc _ hd he =>
      ainj (mem_coe.mpr (mem_filter.mp (mem_coe.mp hc)).1)
        (mem_coe.mpr (mem_filter.mp (mem_coe.mp hd)).1) he
    rw [←img,card_image_of_injOn hInj]
  have evalS : ∀ c∈F, ev g (sumRow c) =
      ((decode c).1 : ℤ)+((decode c).2 : ℤ)-ai 0-bi 0 := by
    intro c hc
    exact ev_sumRow ai bi c (bnd c hc)
  have evalD : ∀ c∈F, ev g (diffRow c) =
      ((decode c).2 : ℤ)-((decode c).1 : ℤ)-bi 0+ai 0 := by
    intro c hc
    exact ev_diffRow ai bi c (bnd c hc)
  have hAn : ∀ c∈F, ∀ d∈F, c<d → ev g (sumRow c)=ev g (sumRow d) →
      c/6<d/6 ∧ d%6<c%6 := by
    intro c hc d hd hlt he
    rw [evalS c hc,evalS d hd] at he
    change ai (rowIndex c)+bi (colIndex c)-ai 0-bi 0 =
      ai (rowIndex d)+bi (colIndex d)-ai 0-bi 0 at he
    have cr := rowIndex_val (bnd c hc)
    have dr := rowIndex_val (bnd d hd)
    have cl : c/6≤d/6 := by omega
    have rowlt : c/6<d/6 := by
      by_contra hh
      have eq : rowIndex c=rowIndex d := Fin.ext (cr.trans ((show c/6=d/6 by omega).trans dr.symm))
      have collt : colIndex c<colIndex d := by
        change c%6<d%6
        omega
      have hb' := bm collt
      rw [eq] at he
      omega
    refine ⟨rowlt,?_⟩
    by_contra hh
    have ar : rowIndex c<rowIndex d := by
      change (rowIndex c).val<(rowIndex d).val
      rw [cr,dr]
      exact rowlt
    have br : colIndex c≤colIndex d := by
      change c%6≤d%6
      omega
    have aa := am ar
    have bb := bm.monotone br
    omega
  have hDi : ∀ c∈F, ∀ d∈F, ev g (diffRow c)=ev g (diffRow d) → c=d := by
    intro c hc d hd he
    rw [evalD c hc,evalD d hd] at he
    obtain ⟨lc,rc⟩ := mem_product.mp (hE (memE c hc))
    obtain ⟨ld,rd⟩ := mem_product.mp (hE (memE d hd))
    have csep := sep _ lc _ rc
    have dsep := sep _ ld _ rd
    have ed : (decode c).2-(decode c).1 = (decode d).2-(decode d).1 := by omega
    exact ainj (mem_coe.mpr (mem_range.mpr (bnd c hc)))
      (mem_coe.mpr (mem_range.mpr (bnd d hd))) (inj _ (memE c hc) _ (memE d hd) ed)
  let V := F.image fun c => ev g (sumRow c)
  let shift : ℤ → ℤ := fun z => z+ai 0+bi 0
  have shinj : Function.Injective shift := by
    intro z w h
    change z+ai 0+bi 0 = w+ai 0+bi 0 at h
    omega
  have sub : V.image shift ⊆ T.image (fun z : ℕ => (z:ℤ)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨(decode c).1+(decode c).2,sums _ (memE c hc),?_⟩
    rw [evalS c hc]
    dsimp [shift]
    omega
  have hvc := card_le_card sub
  rw [card_image_of_injective _ shinj] at hvc
  have hT : (T.image fun z : ℕ => (z:ℤ)).card ≤ T.card := card_image_le
  have h5 : V.card≤5 := by omega
  have cap := grid_456_upper closed (gaps_pos am bm) bnd hAn hDi h5
  omega

#print axioms fiber_456_at_most13_of_closed
end F3Book.Sharp456

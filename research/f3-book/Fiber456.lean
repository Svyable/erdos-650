import F3Book.FiberGraph
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A saturated (4,5,6) single-middle inventory forces three full translates.
Two extremal monotone paths through the sum grid force common-step progressions,
too few distinct differences for fifteen selected cells. -/
open Finset
namespace F3Book

private theorem monoSix (a b c d e f : ℕ) (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < e) (h5 : e < f) : StrictMono (![a,b,c,d,e,f] : Fin 6 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;> norm_num <;> omega

/-- Three full translates of four left marks into six right marks leave at most
nine distinct differences, provided the outer pools are separated. -/
theorem full_translate_456 {L R D : Finset ℕ}
    (hl : L.card = 4) (hr : R.card = 6) (hd : D.card = 3)
    (trans : ∀ a ∈ L, ∀ d ∈ D, a + d ∈ R)
    (sep : ∀ a ∈ L, ∀ r ∈ R, a < r) :
    ((L ×ˢ R).image fun e => e.2 - e.1).card ≤ 9 := by
  let a := L.orderEmbOfFin hl
  let d := D.orderEmbOfFin hd
  have ha : ∀ i, a i ∈ L := fun i => L.orderEmbOfFin_mem hl i
  have hD : ∀ i, d i ∈ D := fun i => D.orderEmbOfFin_mem hd i
  have a01 : a 0 < a 1 := a.strictMono (by decide)
  have a12 : a 1 < a 2 := a.strictMono (by decide)
  have a23 : a 2 < a 3 := a.strictMono (by decide)
  have d01 : d 0 < d 1 := d.strictMono (by decide)
  have d12 : d 1 < d 2 := d.strictMono (by decide)
  let p : Fin 6 → ℕ := ![a 0+d 0,a 1+d 0,a 2+d 0,a 3+d 0,a 3+d 1,a 3+d 2]
  let q : Fin 6 → ℕ := ![a 0+d 0,a 0+d 1,a 0+d 2,a 1+d 2,a 2+d 2,a 3+d 2]
  have hp : ∀ i, p i ∈ R := by
    intro i
    fin_cases i <;> exact trans _ (ha _) _ (hD _)
  have hq : ∀ i, q i ∈ R := by
    intro i
    fin_cases i <;> exact trans _ (ha _) _ (hD _)
  have pm : StrictMono p := monoSix _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have qm : StrictMono q := monoSix _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have pe : p = R.orderEmbOfFin hr := R.orderEmbOfFin_unique hr hp pm
  have qe : q = R.orderEmbOfFin hr := R.orderEmbOfFin_unique hr hq qm
  have he := pe.trans qe.symm
  have e1 : a 1+d 0 = a 0+d 1 := congrFun he (1 : Fin 6)
  have e2 : a 2+d 0 = a 0+d 2 := congrFun he (2 : Fin 6)
  have e3 : a 3+d 0 = a 1+d 2 := congrFun he (3 : Fin 6)
  have e4 : a 3+d 1 = a 2+d 2 := congrFun he (4 : Fin 6)
  let h := d 1-d 0
  have A1 : a 1 = a 0+h := by dsimp [h]; omega
  have A2 : a 2 = a 0+2*h := by dsimp [h]; omega
  have A3 : a 3 = a 0+3*h := by dsimp [h]; omega
  have D1 : d 1 = d 0+h := by dsimp [h]; omega
  have D2 : d 2 = d 0+2*h := by dsimp [h]; omega
  have base : 3*h ≤ d 0 := by
    have hh := sep _ (ha 3) _ (hp 0)
    change a 3 < a 0+d 0 at hh
    omega
  have haform : ∀ i : Fin 4, a i = a 0+i.val*h := by
    intro i
    fin_cases i
    · change a 0 = a 0+0*h
      omega
    · change a 1 = a 0+1*h
      omega
    · exact A2
    · exact A3
  have hpform : ∀ j : Fin 6, p j = a 0+d 0+j.val*h := by
    intro j
    fin_cases j
    · change a 0+d 0 = a 0+d 0+0*h
      omega
    · change a 1+d 0 = a 0+d 0+1*h
      omega
    · change a 2+d 0 = a 0+d 0+2*h
      omega
    · change a 3+d 0 = a 0+d 0+3*h
      omega
    · change a 3+d 1 = a 0+d 0+4*h
      omega
    · change a 3+d 2 = a 0+d 0+5*h
      omega
  let f : ℕ → ℕ := fun i => d 0-3*h+i*h
  have sub : ((L ×ˢ R).image fun e => e.2-e.1) ⊆ (range 9).image f := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have hx' : x ∈ Set.range a := by
      rw [show Set.range a = (L : Set ℕ) from L.range_orderEmbOfFin hl]
      exact hx
    have hy' : y ∈ Set.range (R.orderEmbOfFin hr) := by
      rw [R.range_orderEmbOfFin hr]
      exact hy
    obtain ⟨i,rfl⟩ := hx'
    obtain ⟨j,hy'⟩ := hy'
    rw [←pe] at hy'
    subst y
    refine mem_image.mpr ⟨j.val+3-i.val,mem_range.mpr (by omega),?_⟩
    rw [haform i,hpform j]
    have idx : j.val+3-i.val+i.val = j.val+3 := by omega
    have mulEq := congrArg (fun k : ℕ => k*h) idx
    rw [Nat.add_mul, Nat.add_mul] at mulEq
    change d 0-3*h+(j.val+3-i.val)*h =
      a 0+d 0+j.val*h-(a 0+i.val*h)
    omega
  calc
    _ ≤ ((range 9).image f).card := card_le_card sub
    _ ≤ (range 9).card := card_image_le
    _ = 9 := card_range 9

private theorem charge_456 (n s c : ℕ) (hn : n ≤ 4) (hs : s ≤ 1) (hsn : s ≤ n)
    (hc : 2*c+n ≤ n*n) (hc5 : c ≤ 5) :
    3*c+5*s ≤ 5*n ∧ (3*c+5*s = 5*n → c = if n = 4 then 5 else 0) := by
  interval_cases n <;> interval_cases s <;> norm_num at * <;> omega

/-- The fifteen-cell (4,5,6) inventory is impossible. No phase hypothesis. -/
theorem fiber_456_fifteen {L R T : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (hE : E ⊆ L ×ˢ R) (sep : ∀ a ∈ L, ∀ r ∈ R, a < r)
    (inj : ∀ e ∈ E, ∀ e' ∈ E, e.2-e.1 = e'.2-e'.1 → e = e')
    (sums : ∀ e ∈ E, e.1+e.2 ∈ T)
    (hl : L.card = 4) (hr : R.card = 6) (ht : T.card = 5)
    (he : E.card = 15) : False := by
  let I := (L ×ˢ R).image fun p => p.2-p.1
  let n := fun δ => (fiberRows L R δ).card
  let s := fun δ => (E.filter fun e => e.2-e.1 = δ).card
  let c := fun δ => (fiberEdges L R E δ).card
  have per : ∀ δ ∈ I, 3*c δ+5*s δ ≤ 5*n δ ∧
      (3*c δ+5*s δ = 5*n δ → c δ = if n δ = 4 then 5 else 0) := by
    intro δ _
    have n4 : n δ ≤ 4 := by
      have hh := (fiber_rows_le (L := L) (R := R) (δ := δ)).1
      simpa [n,hl] using hh
    have ss : s δ ≤ 1 ∧ s δ ≤ n δ := fiber_single hE sep inj
    have ce : 2*c δ+n δ ≤ n δ*n δ := fiber_edges_le (L := L) (R := R) (E := E)
    have c5 : c δ ≤ 5 := by
      by_contra hn
      have hn4 : n δ = 4 := by
        generalize n δ = k at n4 ce ⊢
        interval_cases k <;> norm_num at * <;> omega
      have eq : 2*c δ+n δ = n δ*n δ := by rw [hn4] at ce ⊢; omega
      have hh := fiber_inner (L := L) (R := R) sums (δ := δ)
      have h0 := fiber_complete_inner inj eq
      rw [h0,ht,add_zero] at hh
      exact hn hh
    exact charge_456 _ _ _ n4 ss.1 ss.2 ce c5
  have sc : ∑ δ ∈ I, s δ = 15 := by
    have hh := fiber_cells_sum hE
    simpa [he,I,s] using hh.symm
  have sn : ∑ δ ∈ I, n δ ≤ 24 := by
    have hh := fiber_rows_sum (L := L) (R := R)
    simpa [I,n,hl,hr] using hh
  have lo := fiber_collisions sums 3
  have hi := fiber_pairs_le hE sep
  have loC : 15 ≤ ∑ δ ∈ I,c δ := by
    change ((E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ p.1.1+p.1.2 = p.2.1+p.2.2).card ≤
      2*∑ δ ∈ I,c δ at hi
    rw [he,ht] at lo
    omega
  have tot := Finset.sum_le_sum (fun δ hδ => (per δ hδ).1)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sc,← Finset.mul_sum] at tot
  have C15 : ∑ δ ∈ I,c δ = 15 := by omega
  have eqPer : ∀ δ ∈ I, 3*c δ+5*s δ = 5*n δ := by
    intro δ hδ
    by_contra hn
    have lt := Finset.sum_lt_sum (fun z hz => (per z hz).1)
      ⟨δ,hδ,lt_of_le_of_ne (per δ hδ).1 hn⟩
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sc,
      ← Finset.mul_sum,C15] at lt
    omega
  let D := I.filter fun δ => n δ = 4
  have hC : (∑ δ ∈ I,c δ) = ∑ δ ∈ I,if n δ = 4 then 5 else 0 :=
    Finset.sum_congr rfl fun δ hz => (per δ hz).2 (eqPer δ hz)
  rw [← Finset.sum_filter] at hC
  have D3 : D.card = 3 := by
    change (∑ δ ∈ I,c δ) = ∑ _δ ∈ D, (5:ℕ) at hC
    rw [C15] at hC
    simp at hC
    omega
  have hTrans : ∀ a ∈ L, ∀ δ ∈ D, a+δ ∈ R := by
    intro a ha δ hδ
    have cn : (fiberRows L R δ).card = L.card := by
      have hn := (mem_filter.mp hδ).2
      rw [hl]
      exact hn
    have eq := eq_of_subset_of_card_le (filter_subset (fun a => a+δ ∈ R) L)
      (by rw [← cn]; exact le_rfl)
    have hh : a ∈ fiberRows L R δ := by
      change a ∈ L.filter (fun a => a+δ ∈ R)
      rw [eq]
      exact ha
    exact (mem_filter.mp hh).2
  have cap := full_translate_456 hl hr D3 hTrans sep
  have sub : E.image (fun e => e.2-e.1) ⊆ I := Finset.image_subset_image hE
  have einj : Set.InjOn (fun e : ℕ×ℕ => e.2-e.1) E := fun _ hx _ hy h => inj _ hx _ hy h
  have cr := Finset.card_image_of_injOn einj
  have cl := card_le_card sub
  change I.card ≤ 9 at cap
  omega

/-- Actual open-window consumer: fifteen center-single rows cannot occupy a
(4,5,6) band inventory, regardless of further mixed rows. -/
theorem window_456_fifteen {x : ℝ} {N : ℕ} {S M U : Finset ℕ}
    (W : Window x N S M) (b : ℕ → ℕ) (sub : U ⊆ S)
    (single : ∀ d ∈ U, CenterSingle x N d (b d))
    (hl : (leftBand x N M).card = 4)
    (hm : (midBand x N M).card = 5)
    (hr : (rightBand x N M).card = 6)
    (he : U.card = 15) : False := by
  have tri := fun d (hd : d ∈ U) => window_center_triple W (sub hd) (single d hd)
  have injf : Set.InjOn (fun d => (b d-d,b d+d)) U := by
    intro d1 hd1 d2 hd2 e
    have h1 := (tri d1 (mem_coe.mp hd1)).1
    have h2 := (tri d2 (mem_coe.mp hd2)).1
    simp only [Prod.mk.injEq] at e
    omega
  have midcard : ((midBand x N M).image fun z => 2*z).card = 5 := by
    rw [card_image_of_injective _ (show Function.Injective (fun z : ℕ => 2*z) by
      intro a b h
      dsimp only at h
      omega),hm]
  apply fiber_456_fifteen (L := leftBand x N M) (R := rightBand x N M)
      (T := (midBand x N M).image fun z => 2*z)
      (E := U.image fun d => (b d-d,b d+d))
  · intro e hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(tri d hd).2.1,(tri d hd).2.2.2⟩
  · intro a ha c hc
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hc).2
    have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : (a : ℝ) < c := by linarith
    exact Nat.cast_lt.mp this
  · intro e hz e' hz' h
    obtain ⟨d1,hd1,rfl⟩ := mem_image.mp hz
    obtain ⟨d2,hd2,rfl⟩ := mem_image.mp hz'
    have h1 := (tri d1 hd1).1
    have h2 := (tri d2 hd2).1
    dsimp only at h
    rw [show d1 = d2 by omega]
  · intro e hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    have hb := (tri d hd).1
    exact mem_image.mpr ⟨b d,(tri d hd).2.2.1,by dsimp only; omega⟩
  · exact hl
  · exact hr
  · exact midcard
  · rw [card_image_of_injOn injf,he]

#print axioms F3Book.full_translate_456
#print axioms F3Book.fiber_456_fifteen
#print axioms F3Book.window_456_fifteen
end F3Book

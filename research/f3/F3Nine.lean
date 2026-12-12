/-
# Erdős #650 at length `3N`: `f₃(m) = m` for `m ≤ 9`

End-to-end Lean assembly (see `research/f3/README.md`): selected-pair
capacity from multiples counts, pair distinctness across the strict
threshold `N < 2a`, good AP triples placed one point per third, the
eight-point/five-triple cap, `neighborhood_ge`, and the Hall wrapper
transported from `⌊x⌋` to real `x ≥ 1` for the open interval `(x, x+3N)`.

Main theorems: `Erdos650.f3_eq_of_le_nine`, `Erdos650.f3_nine`.
Standalone against Lean v4.35.0-rc2 / Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55` (not the repo v4.28.0 Lake
build); replayed by `.github/workflows/f3-nine.yml`.
Novelty unaudited; `f₃(10)` not settled here.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos650

open Finset
open scoped BigOperators

/-- A complete rectangular sumset with a nontrivial first coordinate
cannot fit into a set of the same size as its second coordinate. -/
theorem rectangle_impossible (A B C : Finset ℤ)
    (ha : 2 ≤ A.card) (hb : B.Nonempty) (hc : C.card ≤ B.card)
    (h : ∀ a ∈ A, ∀ b ∈ B, a+b ∈ C) : False := by
  have han : A.Nonempty := Finset.card_pos.mp (by omega)
  let lo := A.min' han
  let hi := A.max' han
  have hlo : lo ∈ A := Finset.min'_mem _ _
  have hhi : hi ∈ A := Finset.max'_mem _ _
  have hlt : lo < hi := by
    have hle : lo ≤ hi := Finset.min'_le _ _ hhi
    by_contra! hn
    have he : lo = hi := le_antisymm hle hn
    have hs : A.card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha' b hb'
      have h1 := Finset.min'_le A a ha'
      have h2 := Finset.le_max' A a ha'
      have h3 := Finset.min'_le A b hb'
      have h4 := Finset.le_max' A b hb'
      change lo ≤ a at h1
      change a ≤ hi at h2
      change lo ≤ b at h3
      change b ≤ hi at h4
      omega)
    omega
  have him (a : ℤ) (ha' : a ∈ A) :
      B.image (fun b => a+b) = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hz
      exact h a ha' b hb'
    · rw [Finset.card_image_of_injective _ (by
          intro b b' hbb
          change a+b = a+b' at hbb
          omega)]
      exact hc
  let m := B.max' hb
  have hm : m ∈ B := Finset.max'_mem _ _
  have hC := h hi hhi m hm
  rw [← him lo hlo] at hC
  obtain ⟨b,hb',he⟩ := Finset.mem_image.mp hC
  have hbmax : b ≤ m := Finset.le_max' _ _ hb'
  change lo+b = hi+m at he
  omega

theorem affine_rectangle_impossible (A B C : Finset ℤ)
    (a b c : ℤ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : 2 ≤ A.card) (hb : B.Nonempty) (hc : C.card ≤ B.card)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ C, a*x+b*y=c*z) : False := by
  apply rectangle_impossible (A.image (a*·)) (B.image (b*·)) (C.image (c*·))
  · rwa [Finset.card_image_of_injective _ (by
      intro x y he
      exact Int.eq_of_mul_eq_mul_left ha0 he)]
  · obtain ⟨y,hy⟩ := hb
    exact ⟨b*y,Finset.mem_image_of_mem _ hy⟩
  · have hB : (B.image (b*·)).card = B.card := Finset.card_image_of_injective _ (by
      intro x y he
      exact Int.eq_of_mul_eq_mul_left hb0 he)
    rw [hB]
    exact Finset.card_image_le.trans hc
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z,hz,he⟩ := h u hu v hv
    exact Finset.mem_image.mpr ⟨z,hz,he.symm⟩

/-- Any two coordinates of an arithmetic progression determine the third.
Three finite coordinate sets of total size 8 cannot contain 6 distinct
arithmetic progressions crossing all three. -/
theorem eight_points_five_triples (L M R : Finset ℤ)
    (T : Finset (ℤ × ℤ × ℤ))
    (hsize : L.card + M.card + R.card = 8)
    (hT : ∀ t ∈ T, t.1 ∈ L ∧ t.2.1 ∈ M ∧ t.2.2 ∈ R ∧
      t.1 + t.2.2 = 2*t.2.1) : T.card ≤ 5 := by
  by_contra! h
  let f (t : ℤ × ℤ × ℤ) := (t.1,t.2.1)
  let g (t : ℤ × ℤ × ℤ) := (t.2.1,t.2.2)
  let k (t : ℤ × ℤ × ℤ) := (t.1,t.2.2)
  have hf : Set.InjOn f ↑T := by
    intro t ht u hu he
    have ht' := (hT t ht).2.2.2
    have hu' := (hT u hu).2.2.2
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change t.1 = u.1 at h1
    change t.2.1 = u.2.1 at h2
    have h3 : t.2.2 = u.2.2 := by omega
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hg : Set.InjOn g ↑T := by
    intro t ht u hu he
    have ht' := (hT t ht).2.2.2
    have hu' := (hT u hu).2.2.2
    have h2 := congrArg Prod.fst he
    have h3 := congrArg Prod.snd he
    change t.2.1 = u.2.1 at h2
    change t.2.2 = u.2.2 at h3
    have h1 : t.1 = u.1 := by omega
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hk : Set.InjOn k ↑T := by
    intro t ht u hu he
    have ht' := (hT t ht).2.2.2
    have hu' := (hT u hu).2.2.2
    have h1 := congrArg Prod.fst he
    have h3 := congrArg Prod.snd he
    change t.1 = u.1 at h1
    change t.2.2 = u.2.2 at h3
    have h2 : t.2.1 = u.2.1 := by omega
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hfs : T.image f ⊆ L ×ˢ M := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨(hT t ht).1,(hT t ht).2.1⟩
  have hgs : T.image g ⊆ M ×ˢ R := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨(hT t ht).2.1,(hT t ht).2.2.1⟩
  have hks : T.image k ⊆ L ×ˢ R := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨(hT t ht).1,(hT t ht).2.2.1⟩
  have hfc := Finset.card_le_card hfs
  have hgc := Finset.card_le_card hgs
  have hkc := Finset.card_le_card hks
  rw [Finset.card_image_of_injOn hf,Finset.card_product] at hfc
  rw [Finset.card_image_of_injOn hg,Finset.card_product] at hgc
  rw [Finset.card_image_of_injOn hk,Finset.card_product] at hkc
  have hcases :
      (L.card=2 ∧ M.card=3 ∧ R.card=3) ∨
      (L.card=3 ∧ M.card=2 ∧ R.card=3) ∨
      (L.card=3 ∧ M.card=3 ∧ R.card=2) := by
    let l := L.card
    let m := M.card
    let r := R.card
    change l+m+r=8 at hsize
    change T.card ≤ l*m at hfc
    change T.card ≤ m*r at hgc
    change T.card ≤ l*r at hkc
    have htwo (a b c : Nat) (hs : a+b+c=8)
        (hab : 6 ≤ a*b) (hac : 6 ≤ a*c) : 2 ≤ a := by
      by_contra! hh
      have he : a = 0 ∨ a = 1 := by omega
      rcases he with rfl | rfl <;> simp_all; omega
    have hl := htwo l m r hsize (by omega) (by omega)
    have hm := htwo m l r (by omega) (by rw [Nat.mul_comm]; omega) (by omega)
    have hr := htwo r l m (by omega) (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega)
    have hnotfour (a b c : Nat) (hs : a+b+c=8)
        (hb : 2 ≤ b) (hc : 2 ≤ c) (hbc : 6 ≤ b*c) : a ≤ 3 := by
      by_contra! hh
      have hb' : b=2 := by omega
      have hc' : c=2 := by omega
      simp [hb',hc'] at hbc
    have hl' := hnotfour l m r hsize hm hr (by omega)
    have hm' := hnotfour m l r (by omega) hl hr (by omega)
    have hr' := hnotfour r l m (by omega) hl hm (by omega)
    change (l=2 ∧ m=3 ∧ r=3) ∨ (l=3 ∧ m=2 ∧ r=3) ∨ (l=3 ∧ m=3 ∧ r=2)
    omega
  rcases hcases with hcase | hcase | hcase
  · have heq : T.image f = L ×ˢ M := Finset.eq_of_subset_of_card_le hfs (by
      rw [Finset.card_product,Finset.card_image_of_injOn hf,hcase.1,hcase.2.1]
      omega)
    apply affine_rectangle_impossible L M R (-1) 2 1 (by decide) (by decide)
      (by omega) (Finset.card_pos.mp (by omega)) (by omega)
    intro x hx y hy
    have hm : (x,y) ∈ L ×ˢ M := Finset.mem_product.mpr ⟨hx,hy⟩
    rw [← heq] at hm
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hm
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change t.1 = x at h1
    change t.2.1 = y at h2
    refine ⟨t.2.2,(hT t ht).2.2.1,?_⟩
    have hh := (hT t ht).2.2.2
    omega
  · have heq : T.image f = L ×ˢ M := Finset.eq_of_subset_of_card_le hfs (by
      rw [Finset.card_product,Finset.card_image_of_injOn hf,hcase.1,hcase.2.1]
      omega)
    apply affine_rectangle_impossible M L R 2 (-1) 1 (by decide) (by decide)
      (by omega) (Finset.card_pos.mp (by omega)) (by omega)
    intro y hy x hx
    have hm : (x,y) ∈ L ×ˢ M := Finset.mem_product.mpr ⟨hx,hy⟩
    rw [← heq] at hm
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hm
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change t.1 = x at h1
    change t.2.1 = y at h2
    refine ⟨t.2.2,(hT t ht).2.2.1,?_⟩
    have hh := (hT t ht).2.2.2
    omega
  · have heq : T.image g = M ×ˢ R := Finset.eq_of_subset_of_card_le hgs (by
      rw [Finset.card_product,Finset.card_image_of_injOn hg,hcase.2.1,hcase.2.2]
      omega)
    apply affine_rectangle_impossible R M L (-1) 2 1 (by decide) (by decide)
      (by omega) (Finset.card_pos.mp (by omega)) (by omega)
    intro z hz y hy
    have hm : (y,z) ∈ M ×ˢ R := Finset.mem_product.mpr ⟨hy,hz⟩
    rw [← heq] at hm
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hm
    have h2 := congrArg Prod.fst he
    have h3 := congrArg Prod.snd he
    change t.2.1 = y at h2
    change t.2.2 = z at h3
    refine ⟨t.1,(hT t ht).1,?_⟩
    have hh := (hT t ht).2.2.2
    omega

#print axioms rectangle_impossible
#print axioms affine_rectangle_impossible
#print axioms eight_points_five_triples
end Erdos650


namespace Erdos650
open Finset
open scoped BigOperators

def first (x a : ℤ) : ℤ := a*(x/a+1)

def Good (N x a : ℤ) : Prop :=
  a < N ∧ N < 2*a ∧ x+3*N ≤ first x a+3*a

instance (N x a : ℤ) : Decidable (Good N x a) := by
  unfold Good
  infer_instance

def slots (N x a : ℤ) : Finset (ℤ × ℤ) :=
  if a=N then {(0,1)}
  else if 2*a<N then {(0,1),(1,1),(2,1),(3,1),(4,1)}
  else if 2*a=N then {(0,1),(1,1),(2,1),(3,1)}
  else if Good N x a then {(0,1),(1,1),(0,2)}
  else {(0,1),(1,1),(0,2),(2,1),(1,2)}

def low (x a : ℤ) (i : ℤ × ℤ) : ℤ := first x a+i.1*a
def high (x a : ℤ) (i : ℤ × ℤ) : ℤ := low x a i+i.2*a

theorem first_bounds (x a : ℤ) (ha : 0<a) :
    x < first x a ∧ first x a ≤ x+a := by
  unfold first
  rw [mul_add,mul_one]
  have h := Int.mul_ediv_add_emod x a
  have h0 := Int.emod_nonneg x (by omega : a ≠ 0)
  have h1 := Int.emod_lt_of_pos x ha
  omega

theorem first_dvd (x a : ℤ) : a ∣ first x a := ⟨_,rfl⟩

theorem slot_width {N x a : ℤ} {i : ℤ × ℤ} (hi : i∈slots N x a)
    (_ha : 0<a) (_haN : a≤N) :
    (i.2=1 ∨ i.2=2) ∧ (i.2=2 → N<2*a) := by
  unfold slots at hi
  split at hi
  · simp_all
  · split at hi
    · simp at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp
    · split at hi
      · simp at hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp
      · split at hi
        · simp at hi
          rcases hi with rfl | rfl | rfl <;> simp; omega
        · simp at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem slot_bounds {N x a : ℤ} {i : ℤ × ℤ} (hi : i∈slots N x a)
    (ha : 0<a) (haN : a≤N) :
    x < low x a i ∧ low x a i < high x a i ∧ high x a i < x+3*N := by
  obtain ⟨hlo,hhi⟩ := first_bounds x a ha
  unfold slots at hi
  unfold high low
  split at hi
  · simp at hi
    subst i
    simp
    omega
  · split at hi
    · simp at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · split at hi
      · simp at hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp <;> omega
      · split at hi
        · simp at hi
          rcases hi with rfl | rfl | rfl <;> simp <;> omega
        · have hng : first x a+3*a < x+3*N := by
            unfold Good at *
            omega
          simp at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem slot_dvd (x a : ℤ) (i : ℤ × ℤ) :
    a ∣ low x a i ∧ a ∣ high x a i := by
  unfold low high
  constructor
  · exact Int.dvd_add (first_dvd _ _) (Int.dvd_mul_left _ _)
  · exact Int.dvd_add (Int.dvd_add (first_dvd _ _) (Int.dvd_mul_left _ _)) (Int.dvd_mul_left _ _)

theorem ordered_pair_injective {N x a b : ℤ} {i j : ℤ × ℤ}
    (ha : 0<a) (haN : a≤N) (hb : 0<b) (hbN : b≤N)
    (hi : i∈slots N x a) (hj : j∈slots N x b)
    (hl : low x a i=low x b j) (hh : high x a i=high x b j) :
    a=b ∧ i=j := by
  obtain ⟨hiw,hi2⟩ := slot_width hi ha haN
  obtain ⟨hjw,hj2⟩ := slot_width hj hb hbN
  have he : i.2*a=j.2*b := by unfold high at hh; omega
  have hab : a=b := by
    rcases hiw with hiw | hiw <;> rcases hjw with hjw | hjw <;>
      simp [hiw,hjw] at he <;> omega
  subst b
  have hw : i.2=j.2 := by
    have h' : a*i.2=a*j.2 := by simpa [mul_comm] using he
    exact Int.eq_of_mul_eq_mul_left (by omega) h'
  have hf : i.1=j.1 := by
    have h' : a*i.1=a*j.1 := by
      unfold low at hl
      calc
        a*i.1 = i.1*a := mul_comm _ _
        _ = j.1*a := by omega
        _ = a*j.1 := mul_comm _ _
    exact Int.eq_of_mul_eq_mul_left (by omega) h'
  exact ⟨rfl,Prod.ext hf hw⟩

theorem slot_cost {N x a : ℤ} (ha : 0<a) (_haN : a≤N) :
    (slots N x a).card +
      2*(if Good N x a then 1 else 0) +
      4*(if a=N then 1 else 0) +
      (if 2*a=N then 1 else 0) = 5 := by
  by_cases hN : a=N
  · have hng : ¬Good N x a := by unfold Good; omega
    have hhalf : 2*a≠N := by omega
    simp only [slots,ite_eq_left hN,ite_eq_right hng,ite_eq_right hhalf]
    decide
  · by_cases hlt : 2*a<N
    · have hng : ¬Good N x a := by unfold Good; omega
      have hhalf : 2*a≠N := by omega
      simp only [slots,ite_eq_right hN,ite_eq_left hlt,ite_eq_right hng,ite_eq_right hhalf]
      decide
    · by_cases hhalf : 2*a=N
      · have hng : ¬Good N x a := by unfold Good; omega
        simp only [slots,ite_eq_right hN,ite_eq_right hlt,ite_eq_left hhalf,ite_eq_right hng]
        decide
      · by_cases hg : Good N x a
        · simp only [slots,ite_eq_right hN,ite_eq_right hlt,ite_eq_right hhalf,ite_eq_left hg]
          decide
        · simp only [slots,ite_eq_right hN,ite_eq_right hlt,ite_eq_right hhalf,ite_eq_right hg]
          decide

theorem slot_base {N x a : ℤ} (_ha : 0<a) (_haN : a≤N) :
    3 ≤ (slots N x a).card+2*(if a=N then 1 else 0) := by
  unfold slots
  split
  · simp_all
  · split
    · simp_all
    · split
      · simp_all
      · split <;> simp_all

theorem filter_card_insert (S : Finset ℤ) (a : ℤ)
    (p : ℤ → Prop) [DecidablePred p] (ha : a∉S) :
    ((insert a S).filter p).card = (S.filter p).card+(if p a then 1 else 0) := by
  have hn : a ∉ S.filter p := fun h => ha (Finset.mem_filter.mp h).1
  by_cases h : p a
  · rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem hn,ite_eq_left h]
  · rw [Finset.filter_insert,ite_eq_right h,ite_eq_right h,Nat.add_zero]

theorem sum_cost (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) :
    (∑ a∈S,(slots N x a).card) +
       2*(S.filter (Good N x)).card +
       4*(S.filter (·=N)).card +
       (S.filter (fun a=>2*a=N)).card = 5*S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hS a (Finset.mem_insert_self _ _)
    have h' := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    have hc := slot_cost (x:=x) h.1 h.2
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    rw [filter_card_insert S a (Good N x) ha,
      filter_card_insert S a (·=N) ha,
      filter_card_insert S a (fun a=>2*a=N) ha]
    omega

theorem sum_base (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) :
    3*S.card ≤ (∑ a∈S,(slots N x a).card)+2*(S.filter (·=N)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hS a (Finset.mem_insert_self _ _)
    have h' := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    have hc := slot_base (x:=x) h.1 h.2
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    rw [filter_card_insert S a (·=N) ha]
    omega

/-- Integer interval neighborhood, represented by its actual members. -/
def neighbors (N x : ℤ) (S : Finset ℤ) : Finset ℤ :=
  (Finset.Ioo x (x+3*N)).filter (fun b => ∃ a∈S, a∣b)

theorem selected_pair_capacity (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) :
    2*(∑ a∈S,(slots N x a).card) ≤
      (neighbors N x S).card*((neighbors N x S).card-1) := by
  let G := neighbors N x S
  let A := (S.sigma (slots N x)) ×ˢ (Finset.univ : Finset Bool)
  let f (v : (Σ a : ℤ, ℤ × ℤ) × Bool) : ℤ × ℤ :=
    if v.2 then (high x v.1.1 v.1.2,low x v.1.1 v.1.2)
    else (low x v.1.1 v.1.2,high x v.1.1 v.1.2)
  have hmaps : Set.MapsTo f ↑A ↑G.offDiag := by
    intro v hv
    have hv' : v ∈ A := hv
    have h := Finset.mem_sigma.mp (Finset.mem_product.mp hv').1
    have ha := hS _ h.1
    obtain ⟨hlo,hlh,hhi⟩ := slot_bounds h.2 ha.1 ha.2
    have hd := slot_dvd x v.1.1 v.1.2
    have hL : low x v.1.1 v.1.2 ∈ G :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo,by omega⟩,v.1.1,h.1,hd.1⟩
    have hH : high x v.1.1 v.1.2 ∈ G :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,hhi⟩,v.1.1,h.1,hd.2⟩
    change f v ∈ G.offDiag
    rw [Finset.mem_offDiag]
    unfold f
    split <;> simp_all <;> omega
  have hinj : Set.InjOn f ↑A := by
    rintro ⟨⟨a,i⟩,u⟩ hv ⟨⟨b,j⟩,v⟩ hw he
    have hv' : (⟨a,i⟩,u) ∈ A := hv
    have hw' : (⟨b,j⟩,v) ∈ A := hw
    obtain ⟨ha,hi⟩ := Finset.mem_sigma.mp (Finset.mem_product.mp hv').1
    obtain ⟨hb,hj⟩ := Finset.mem_sigma.mp (Finset.mem_product.mp hw').1
    change a ∈ S at ha
    change b ∈ S at hb
    change i ∈ slots N x a at hi
    change j ∈ slots N x b at hj
    have hpa := hS a ha
    have hpb := hS b hb
    have hia := (slot_bounds hi hpa.1 hpa.2).2.1
    have hjb := (slot_bounds hj hpb.1 hpb.2).2.1
    cases u <;> cases v <;> simp [f] at he ⊢
    · exact ordered_pair_injective hpa.1 hpa.2 hpb.1 hpb.2 hi hj he.1 he.2
    · omega
    · omega
    · exact ordered_pair_injective hpa.1 hpa.2 hpb.1 hpb.2 hi hj he.2 he.1
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  change A.card ≤ G.offDiag.card at hc
  rw [Finset.offDiag_card] at hc
  unfold A at hc
  rw [Finset.card_product,Finset.card_sigma] at hc
  simp only [Fintype.card_bool, Finset.card_univ] at hc
  rw [Nat.mul_sub, Nat.mul_one]
  change _ ≤ G.card*G.card-G.card
  omega

theorem good_triples (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hg : (neighbors N x S).card=8) :
    (S.filter (Good N x)).card ≤ 5 := by
  let G := neighbors N x S
  let L := G.filter (·≤x+N)
  let M := (G.filter (fun b=>x+N<b)).filter (·≤x+2*N)
  let R := (G.filter (fun b=>x+N<b)).filter (fun b=>¬b≤x+2*N)
  let f (a : ℤ) := (first x a, first x a+a, first x a+2*a)
  let T := (S.filter (Good N x)).image f
  have hsize : L.card+M.card+R.card=8 := by
    have h1 := Finset.card_filter_add_card_filter_not (s:=G) (·≤x+N)
    have h2 := Finset.card_filter_add_card_filter_not (s:=G.filter (fun b=>x+N<b)) (·≤x+2*N)
    have h3 : (G.filter (fun b=>¬ b≤x+N)) = G.filter (fun b=>x+N<b) := by
      ext b; simp [not_le]
    rw [h3] at h1
    change L.card+_ = G.card at h1
    change M.card+R.card=_ at h2
    change G.card=8 at hg
    omega
  have hT : ∀ t∈T,t.1∈L ∧ t.2.1∈M ∧ t.2.2∈R ∧ t.1+t.2.2=2*t.2.1 := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨haS,haG⟩ := Finset.mem_filter.mp ha
    have h := hS a haS
    obtain ⟨hlo,hhi⟩ := first_bounds x a h.1
    unfold Good at haG
    have h0 : first x a ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hlo,by omega⟩,a,haS,first_dvd _ _⟩
    have h1 : first x a+a ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,a,haS,Int.dvd_add (first_dvd _ _) (Int.dvd_refl _)⟩
    have h2 : first x a+2*a ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,a,haS,Int.dvd_add (first_dvd _ _) (Int.dvd_mul_left _ _)⟩
    unfold f L M R
    simp only [Finset.mem_filter]
    exact ⟨⟨h0,by omega⟩,⟨⟨h1,by omega⟩,by omega⟩,⟨⟨h2,by omega⟩,by omega⟩,by omega⟩
  have hcard : T.card = (S.filter (Good N x)).card := Finset.card_image_of_injective _ (by
    intro a b he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg (fun t : ℤ×ℤ×ℤ => t.2.1) he
    change first x a=first x b at h1
    change first x a+a=first x b+b at h2
    omega)
  rw [← hcard]
  exact eight_points_five_triples L M R T hsize hT

theorem neighborhood_ge (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hs : S.card≤9) :
    S.card ≤ (neighbors N x S).card := by
  let g := (neighbors N x S).card
  let s := S.card
  let P := ∑ a∈S,(slots N x a).card
  have hcap : 2*P≤g*(g-1) := selected_pair_capacity S N x hS
  have hbase : 3*s≤P+2*(S.filter (·=N)).card := sum_base S N x hS
  have hn : (S.filter (·=N)).card≤1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega)
  have hh : (S.filter (fun a=>2*a=N)).card≤1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega)
  by_contra! hbad
  change g<s at hbad
  change s≤9 at hs
  have hg8 : g≤8 := by omega
  have hgcases : g=0∨g=1∨g=2∨g=3∨g=4∨g=5∨g=6∨g=7∨g=8 := by omega
  rcases hgcases with hg0|hg0|hg0|hg0|hg0|hg0|hg0|hg0|hg0
  all_goals try {rw [hg0] at hcap; omega}
  have hs9 : s=9 := by omega
  have hgood := good_triples S N x hS hg0
  have hsum := sum_cost S N x hS
  change P+2*(S.filter (Good N x)).card+4*(S.filter (·=N)).card+
    (S.filter (fun a=>2*a=N)).card=5*s at hsum
  rw [hg0] at hcap
  omega

#print axioms selected_pair_capacity
#print axioms good_triples
#print axioms neighborhood_ge
end Erdos650
namespace Erdos650

noncomputable def f3 (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card=m →
    ∀ x : ℝ, 1≤x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ))) ∧
      (∀ i, a i ∣ b i)}

/-- Perfect matching for every `m ≤ 9`: the Hall condition is exactly
`neighborhood_ge` applied to every subset (whose cardinality is `≤ m ≤ 9`),
transported from the integer interval `(⌊x⌋, ⌊x⌋ + 3N)` to `(x, x + 3N)`. -/
theorem matching_of_card_le_nine (m N : ℕ) (hm : m ≤ 9) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card=m)
    (x : ℝ) (hx : 1≤x) :
    ∃ a b : Fin m → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ))) ∧
      (∀ i, a i ∣ b i) := by
  classical
  let e : ↥A ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hcard])
  let a : Fin m → ℕ := fun i => (e.symm i).val
  have ha : Function.Injective a := fun i j h =>
    e.symm.injective (Subtype.ext h)
  have ham : ∀ i, a i∈A := fun i => (e.symm i).property
  let z : ℤ := ⌊x⌋
  let t (i : Fin m) : Finset ℤ :=
    (Finset.Ioo z (z+3*(N:ℤ))).filter (fun b => (a i:ℤ) ∣ b)
  have hhall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
    intro s
    let S := s.image (fun i => (a i:ℤ))
    have hc : S.card=s.card := Finset.card_image_of_injective _ (by
      intro i j hij
      exact ha (Int.ofNat.inj hij))
    have hS : ∀ v∈S, 0<v ∧ v≤(N:ℤ) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      have hh := Finset.mem_Icc.mp (hA (ham i))
      exact ⟨by exact_mod_cast (show 0<a i by omega),by exact_mod_cast hh.2⟩
    have hcardS : S.card≤9 := by
      rw [hc]
      exact le_trans (by simpa using Finset.card_le_univ s) hm
    have heq : neighbors (N:ℤ) z S = s.biUnion t := by
      ext b
      simp only [neighbors,Finset.mem_filter,Finset.mem_biUnion]
      constructor
      · rintro ⟨hb,v,hv,hd⟩
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        exact ⟨i,hi,Finset.mem_filter.mpr ⟨hb,hd⟩⟩
      · rintro ⟨i,hi,hb⟩
        obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hb
        exact ⟨hb,(a i:ℤ),Finset.mem_image_of_mem _ hi,hd⟩
    have hh := neighborhood_ge S (N:ℤ) z hS hcardS
    rwa [hc,heq] at hh
  obtain ⟨g,hg,hgt⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hz : (1:ℤ)≤z := Int.le_floor.mpr (by exact_mod_cast hx)
  have hinfo (i : Fin m) := Finset.mem_filter.mp (hgt i)
  have hnonneg (i : Fin m) : 0≤g i := by
    have h := (Finset.mem_Ioo.mp (hinfo i).1).1
    omega
  let b (i : Fin m) := (g i).toNat
  have hbcast (i : Fin m) : (b i:ℤ)=g i := Int.toNat_of_nonneg (hnonneg i)
  refine ⟨a,b,ha,?_,ham,?_,?_⟩
  · intro i j h
    apply hg
    rw [← hbcast i,← hbcast j,h]
  · intro i
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioo.mp (hinfo i).1
    have hfloor : (z:ℝ)≤x := Int.floor_le x
    have hfloor' : x < (z:ℝ)+1 := Int.lt_floor_add_one x
    have hl : (z:ℝ)+1≤(g i:ℝ) := by
      exact_mod_cast (show z+1≤g i by omega)
    have hu : (g i:ℝ)<(z:ℝ)+3*(N:ℝ) := by exact_mod_cast hhi
    have hbr : (b i:ℝ)=(g i:ℝ) := by exact_mod_cast hbcast i
    exact ⟨by rw [hbr]; exact hfloor'.trans_le hl,
      by rw [hbr]; exact hu.trans_le (add_le_add_left hfloor _)⟩
  · intro i
    apply Int.natCast_dvd_natCast.mp
    rw [hbcast i]
    exact (hinfo i).2

theorem nine_matching (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card=9)
    (x : ℝ) (hx : 1≤x) :
    ∃ a b : Fin 9 → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ))) ∧
      (∀ i, a i ∣ b i) :=
  matching_of_card_le_nine 9 N (by decide) A hA hcard x hx

/-- End-to-end assembly: `f₃(m) = m` for every `m ≤ 9`, for the open
interval `(x, x + 3N)`, `x ≥ 1`, `A ⊆ {1, …, N}`, `|A| = m`. -/
theorem f3_eq_of_le_nine (m : ℕ) (hm : m ≤ 9) : f3 m = m := by
  let S : Set ℕ := {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card=m →
    ∀ x : ℝ, 1≤x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ))) ∧
      (∀ i, a i ∣ b i)}
  have h9 : m∈S := fun N A hA hcard x hx =>
    matching_of_card_le_nine m N hm A hA hcard x hx
  have hb : ∀ r∈S,r≤m := by
    intro r hr
    obtain ⟨a,b,ha,hbi,ham,hbm,hd⟩ :=
      hr m (Finset.Icc 1 m) (fun _ h=>h) (by simp) 1 (by simp)
    have hh : (Finset.univ.image a) ⊆ Finset.Icc 1 m := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact ham i
    have h := Finset.card_le_card hh
    rw [Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_fin] at h
    refine h.trans_eq ?_
    simp
  change sSup S = m
  exact le_antisymm (csSup_le ⟨m,h9⟩ hb) (le_csSup ⟨m,hb⟩ h9)

theorem f3_nine : f3 9 = 9 := f3_eq_of_le_nine 9 (by decide)

#print axioms matching_of_card_le_nine
#print axioms nine_matching
#print axioms f3_eq_of_le_nine
#print axioms f3_nine
end Erdos650

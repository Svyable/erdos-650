import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace Erdos650.Three
open Finset
open scoped BigOperators

def start (t a : ℕ) : ℕ := t + (a - t % a)

theorem start_bounds (t a : ℕ) (ha : 0 < a) :
    t < start t a ∧ start t a ≤ t+a ∧ a ∣ start t a := by
  have hm := Nat.mod_lt t ha
  have he := Nat.mod_add_div t a
  refine ⟨by unfold start; omega, by unfold start; omega, ?_⟩
  refine ⟨t/a+1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  unfold start
  omega

def Good (N t a : ℕ) : Prop :=
  N < 2*a ∧ a < N ∧ t+3*N ≤ start t a+3*a

instance (N t a : ℕ) : Decidable (Good N t a) := by
  unfold Good
  infer_instance

def count (N t a : ℕ) : ℕ :=
  if a = N then 1 else if 2*a < N then 5 else if 2*a = N then 4
  else if Good N t a then 3 else 5

def pair (N t a j : ℕ) : ℕ × ℕ :=
  let b := start t a
  if 2*a ≤ N then (b+j*a,b+(j+1)*a)
  else if j=0 then (b,b+a)
  else if j=1 then (b+a,b+2*a)
  else if j=2 then (b,b+2*a)
  else if j=3 then (b+2*a,b+3*a)
  else (b+a,b+3*a)

def nbr (N t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun a => (Finset.Ioo t (t+3*N)).filter (fun b => a ∣ b)

theorem mem_nbr {N t : ℕ} {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : t < b) (hb' : b < t+3*N) (hd : a ∣ b) :
    b ∈ nbr N t S := by
  exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩

theorem count_le (N t a : ℕ) : count N t a ≤ 5 := by
  unfold count
  split_ifs <;> omega

theorem pair_valid {N t a j : ℕ} (ha : 0 < a) (haN : a ≤ N)
    (hj : j < count N t a) :
    let p := pair N t a j
    t < p.1 ∧ p.1 < p.2 ∧ p.2 < t+3*N ∧ a ∣ p.1 ∧ a ∣ p.2 := by
  obtain ⟨hb,hbN,hd⟩ := start_bounds t a ha
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
    have := count_le N t a
    omega
  have hadd (k : ℕ) : a ∣ start t a+k*a :=
    Nat.dvd_add hd (Nat.dvd_mul_left a k)
  have h1 : a ∣ start t a+a := Nat.dvd_add hd (dvd_refl a)
  have h2 := hadd 2
  have h3 := hadd 3
  have h4 := hadd 4
  have h5 := hadd 5
  rcases hcases with rfl|rfl|rfl|rfl|rfl <;>
    simp [pair, count, Good] at hj ⊢ <;>
    split_ifs at hj ⊢ <;> simp_all <;>
    (repeat' apply And.intro) <;> first | trivial | assumption | omega

theorem pair_gap {N t a j : ℕ} (ha : 0 < a) (haN : a ≤ N)
    (hj : j < count N t a) :
    let p := pair N t a j
    (p.2 - p.1 = a ∧ p.2 - p.1 ≤ N) ∨
      (p.2 - p.1 = 2*a ∧ N < p.2 - p.1) := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
    have := count_le N t a
    omega
  by_cases hh : 2*a ≤ N <;>
    rcases hcases with rfl|rfl|rfl|rfl|rfl <;>
    simp [pair, hh] <;> omega

theorem pair_index_inj {N t a i j : ℕ} (ha : 0 < a)
    (hi : i < count N t a) (hj : j < count N t a)
    (he : pair N t a i = pair N t a j) : i = j := by
  have hi5 : i < 5 := lt_of_lt_of_le hi (count_le N t a)
  have hj5 : j < 5 := lt_of_lt_of_le hj (count_le N t a)
  by_cases hh : 2*a ≤ N <;>
    interval_cases i <;> interval_cases j <;>
    simp [pair, hh, Prod.mk.injEq] at he <;> omega

theorem pair_inj {N t a c i j : ℕ} (ha : 0 < a) (hc : 0 < c)
    (haN : a ≤ N) (hcN : c ≤ N)
    (hi : i < count N t a) (hj : j < count N t c)
    (he : pair N t a i = pair N t c j) : a = c ∧ i = j := by
  have hga := pair_gap ha haN hi
  have hgc := pair_gap hc hcN hj
  rw [he] at hga
  have hac : a = c := by rcases hga with h|h <;> rcases hgc with h'|h' <;> omega
  subst c
  exact ⟨rfl,pair_index_inj ha hi hj he⟩

theorem sum_count_bound (N t : ℕ) (S : Finset ℕ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) :
    (∑ a ∈ S, count N t a) ≤ (nbr N t S).card.choose 2 := by
  classical
  let D := S.sigma (fun a => Finset.range (count N t a))
  let T := nbr N t S
  let P := (T ×ˢ T).filter (fun p => p.1 < p.2)
  have hi : D.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun z : Sigma (fun _ : ℕ => ℕ) => pair N t z.1 z.2)
    · intro z hz
      obtain ⟨ha,hj⟩ := Finset.mem_sigma.mp hz
      have h := hS z.1 ha
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := pair_valid h.1 h.2 (Finset.mem_range.mp hj)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_nbr ha h₁ (lt_trans h₂ h₃) h₄,
        mem_nbr ha (lt_trans h₁ h₂) h₃ h₅⟩,h₂⟩
    · intro x hx y hy he
      obtain ⟨hxa,hxi⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hya,hyi⟩ := Finset.mem_sigma.mp hy
      obtain ⟨h₁,h₂⟩ := pair_inj (hS _ hxa).1 (hS _ hya).1
        (hS _ hxa).2 (hS _ hya).2 (Finset.mem_range.mp hxi) (Finset.mem_range.mp hyi) he
      cases x; cases y; simp_all
  simpa [D,P,T,Finset.card_sigma,Finset.card_product_filter_lt] using hi

def ngood (N t : ℕ) (S : Finset ℕ) := (S.filter (Good N t)).card
def nhalf (N : ℕ) (S : Finset ℕ) := (S.filter (fun a => 2*a=N)).card
def nlast (N : ℕ) (S : Finset ℕ) := (S.filter (fun a => a=N)).card

theorem nhalf_le (N : ℕ) (S : Finset ℕ) : nhalf N S ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have h₁ := (Finset.mem_filter.mp ha).2
  have h₂ := (Finset.mem_filter.mp hb).2
  omega

theorem nlast_le (N : ℕ) (S : Finset ℕ) : nlast N S ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have h₁ := (Finset.mem_filter.mp ha).2
  have h₂ := (Finset.mem_filter.mp hb).2
  omega

theorem sum_count_lower (N t : ℕ) (S : Finset ℕ) :
    3*S.card ≤ (∑ a ∈ S, count N t a)+2*nlast N S := by
  have h : (∑ _a ∈ S, (3:ℕ)) ≤
      ∑ a ∈ S, (count N t a + if a=N then 2 else 0) := by
    apply Finset.sum_le_sum
    intro a _
    unfold count
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl),
    ← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl)] at h
  unfold nlast
  omega

theorem six_good (N t : ℕ) (S : Finset ℕ) (hs : S.card=9)
    (hc : (∑ a ∈ S, count N t a) ≤ 28)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) : 6 ≤ ngood N t S := by
  have h : (∑ _a ∈ S, (5:ℕ)) ≤
      ∑ a ∈ S, (count N t a + (if Good N t a then 2 else 0) +
        (if 2*a=N then 1 else 0) + (if a=N then 4 else 0)) := by
    apply Finset.sum_le_sum
    intro a ha
    have hpos := (hS a ha).1
    have hle := (hS a ha).2
    unfold count
    by_cases hg : Good N t a <;> simp [hg] <;>
      split_ifs <;> omega
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_const_nat (fun _ _ => rfl),
    ← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl),
    ← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl),
    ← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl)] at h
  change S.card*5 ≤ (∑ a ∈ S, count N t a) +
    ngood N t S*2 + nhalf N S*1 + nlast N S*4 at h
  have h₁ := nhalf_le N S
  have h₂ := nlast_le N S
  omega

theorem small_hall_arith {s g : ℕ} (hs : s ≤ 9)
    (h : 3*s ≤ g.choose 2 + 2) (hlt : g<s) : s=9 ∧ g=8 := by
  have hg : g ≤ 8 := by omega
  interval_cases g <;> norm_num [Nat.choose] at h <;> omega

/-- Six triples occupying thirds of total size at most eight force a
2,3,3 split. -/
theorem thirds_sizes {l m r : ℕ} (h : l+m+r ≤ 8)
    (hlm : 6 ≤ l*m) (hmr : 6 ≤ m*r) (hlr : 6 ≤ l*r) :
    (l=2 ∧ m=3 ∧ r=3) ∨ (l=3 ∧ m=2 ∧ r=3) ∨ (l=3 ∧ m=3 ∧ r=2) := by
  have hl : l ≤ 8 := by omega
  have hm : m ≤ 8 := by omega
  interval_cases l <;> interval_cases m <;> norm_num at * <;> omega

/-- Four distinct elements cannot fit in a set of cardinal at most three. -/
theorem four_le_card {W : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (hab : a<b) (hbc : b<c) (hcd : c<d) : 4 ≤ W.card := by
  have hs : ({a,b,c,d} : Finset ℕ) ⊆ W := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> assumption
  have hcard : ({a,b,c,d} : Finset ℕ).card = 4 := by
    simp [show a≠b by omega,show a≠c by omega,show a≠d by omega,
      show b≠c by omega,show b≠d by omega,show c≠d by omega]
  rw [← hcard]
  exact Finset.card_le_card hs

theorem collapse23 (X Y W : Finset ℕ) (hx : X.card=2) (hy : Y.card=3)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∃ w ∈ W, x+w=2*y) : 4 ≤ W.card := by
  let x := X.orderEmbOfFin hx
  let y := Y.orderEmbOfFin hy
  have hx01 : x 0 < x 1 := x.strictMono (by decide)
  have hy01 : y 0 < y 1 := y.strictMono (by decide)
  have hy12 : y 1 < y 2 := y.strictMono (by decide)
  have mx (i : Fin 2) : x i ∈ X := X.orderEmbOfFin_mem hx i
  have my (i : Fin 3) : y i ∈ Y := Y.orderEmbOfFin_mem hy i
  obtain ⟨a,ha,hea⟩ := h (x 1) (mx 1) (y 0) (my 0)
  obtain ⟨b,hb,heb⟩ := h (x 1) (mx 1) (y 1) (my 1)
  obtain ⟨c,hc,hec⟩ := h (x 1) (mx 1) (y 2) (my 2)
  obtain ⟨d,hd,hed⟩ := h (x 0) (mx 0) (y 2) (my 2)
  exact four_le_card ha hb hc hd (by omega) (by omega) (by omega)

theorem collapse32 (X Y W : Finset ℕ) (hx : X.card=3) (hy : Y.card=2)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∃ w ∈ W, x+w=2*y) : 4 ≤ W.card := by
  let x := X.orderEmbOfFin hx
  let y := Y.orderEmbOfFin hy
  have hx01 : x 0 < x 1 := x.strictMono (by decide)
  have hx12 : x 1 < x 2 := x.strictMono (by decide)
  have hy01 : y 0 < y 1 := y.strictMono (by decide)
  have mx (i : Fin 3) : x i ∈ X := X.orderEmbOfFin_mem hx i
  have my (i : Fin 2) : y i ∈ Y := Y.orderEmbOfFin_mem hy i
  obtain ⟨a,ha,hea⟩ := h (x 2) (mx 2) (y 0) (my 0)
  obtain ⟨b,hb,heb⟩ := h (x 1) (mx 1) (y 0) (my 0)
  obtain ⟨c,hc,hec⟩ := h (x 0) (mx 0) (y 0) (my 0)
  obtain ⟨d,hd,hed⟩ := h (x 0) (mx 0) (y 1) (my 1)
  exact four_le_card ha hb hc hd (by omega) (by omega) (by omega)

theorem good_triple {N t a : ℕ} {S : Finset ℕ}
    (ha : a ∈ S) (hpos : 0<a) (hg : Good N t a) :
    let b := start t a
    b ∈ nbr N t S ∧ b ≤ t+N ∧
    b+a ∈ nbr N t S ∧ t+N < b+a ∧ b+a ≤ t+2*N ∧
    b+2*a ∈ nbr N t S ∧ t+2*N < b+2*a := by
  obtain ⟨hb,hbN,hd⟩ := start_bounds t a hpos
  obtain ⟨hlarge,hlt,hend⟩ := hg
  have h1 : a ∣ start t a+a := Nat.dvd_add hd (dvd_refl a)
  have h2 : a ∣ start t a+2*a := Nat.dvd_add hd (Nat.dvd_mul_left a 2)
  exact ⟨mem_nbr ha hb (by omega) hd,by omega,
    mem_nbr ha (by omega) (by omega) h1,by omega,by omega,
    mem_nbr ha (by omega) (by omega) h2,by omega⟩

theorem neighborhood (N t : ℕ) (S : Finset ℕ)
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) (hs : S.card≤9) :
    S.card ≤ (nbr N t S).card := by
  classical
  by_contra! hf
  let T := nbr N t S
  have hcu := sum_count_bound N t S hS
  have hcl := sum_count_lower N t S
  have hn := nlast_le N S
  have hpair : 3*S.card ≤ T.card.choose 2+2 := by
    dsimp [T]
    omega
  obtain ⟨hs9,hT8⟩ := small_hall_arith hs hpair hf
  have hcu28 : (∑ a ∈ S, count N t a) ≤ 28 := by
    change (∑ a ∈ S, count N t a) ≤ T.card.choose 2 at hcu
    rw [hT8] at hcu
    norm_num [Nat.choose] at hcu
    exact hcu
  let G := S.filter (Good N t)
  have hG6 : 6≤G.card := six_good N t S hs9 hcu28 hS
  let L := T.filter (fun b => b≤t+N)
  let M := (T.filter (fun b => ¬b≤t+N)).filter (fun b => b≤t+2*N)
  let R := (T.filter (fun b => ¬b≤t+N)).filter (fun b => ¬b≤t+2*N)
  have hpartition : L.card+M.card+R.card≤8 := by
    have h₁ := Finset.card_filter_add_card_filter_not (s:=T) (fun b => b≤t+N)
    have h₂ := Finset.card_filter_add_card_filter_not
      (s:=T.filter (fun b => ¬b≤t+N)) (fun b => b≤t+2*N)
    change L.card+_ = T.card at h₁
    change M.card+R.card = _ at h₂
    omega
  let x (a : ℕ) := start t a
  let y (a : ℕ) := start t a+a
  let z (a : ℕ) := start t a+2*a
  have hm (a : ℕ) (ha : a∈G) : x a∈L ∧ y a∈M ∧ z a∈R := by
    obtain ⟨haS,hg⟩ := Finset.mem_filter.mp ha
    obtain ⟨hx,hxl,hy,hyl,hyu,hz,hzl⟩ := good_triple haS (hS a haS).1 hg
    dsimp [x,y,z]
    refine ⟨Finset.mem_filter.mpr ⟨hx,hxl⟩,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy,by omega⟩,hyu⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,by omega⟩,by omega⟩
  let pLM (a : ℕ) := (x a,y a)
  let pMR (a : ℕ) := (y a,z a)
  let pLR (a : ℕ) := (x a,z a)
  have iLM : Function.Injective pLM := by
    intro a b he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [pLM,x,y] at h₁ h₂
    omega
  have iMR : Function.Injective pMR := by
    intro a b he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [pMR,y,z] at h₁ h₂
    omega
  have iLR : Function.Injective pLR := by
    intro a b he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [pLR,x,z] at h₁ h₂
    omega
  have sLM : G.image pLM ⊆ L ×ˢ M := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(hm a ha).1,(hm a ha).2.1⟩
  have sMR : G.image pMR ⊆ M ×ˢ R := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(hm a ha).2.1,(hm a ha).2.2⟩
  have sLR : G.image pLR ⊆ L ×ˢ R := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(hm a ha).1,(hm a ha).2.2⟩
  have cLM := Finset.card_le_card sLM
  have cMR := Finset.card_le_card sMR
  have cLR := Finset.card_le_card sLR
  rw [Finset.card_image_of_injective _ iLM, Finset.card_product] at cLM
  rw [Finset.card_image_of_injective _ iMR, Finset.card_product] at cMR
  rw [Finset.card_image_of_injective _ iLR, Finset.card_product] at cLR
  have hcases := thirds_sizes hpartition (hG6.trans cLM) (hG6.trans cMR) (hG6.trans cLR)
  have fillLM (h : L.card*M.card=6) :
      ∀ u∈L, ∀ v∈M, ∃ w∈R, u+w=2*v := by
    have he : G.image pLM = L ×ˢ M := by
      apply Finset.eq_of_subset_of_card_le sLM
      rw [Finset.card_product,h,Finset.card_image_of_injective _ iLM]
      exact hG6
    intro u hu v hv
    have hp : (u,v)∈G.image pLM := by rw [he]; exact Finset.mem_product.mpr ⟨hu,hv⟩
    obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp hp
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    dsimp [pLM,x,y] at h₁ h₂
    exact ⟨z a,(hm a ha).2.2,by dsimp [z]; omega⟩
  have fillMR (h : M.card*R.card=6) :
      ∀ u∈R, ∀ v∈M, ∃ w∈L, u+w=2*v := by
    have he : G.image pMR = M ×ˢ R := by
      apply Finset.eq_of_subset_of_card_le sMR
      rw [Finset.card_product,h,Finset.card_image_of_injective _ iMR]
      exact hG6
    intro u hu v hv
    have hp : (v,u)∈G.image pMR := by rw [he]; exact Finset.mem_product.mpr ⟨hv,hu⟩
    obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp hp
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    dsimp [pMR,y,z] at h₁ h₂
    exact ⟨x a,(hm a ha).1,by dsimp [x]; omega⟩
  rcases hcases with ⟨hl,hm',hr⟩|⟨hl,hm',hr⟩|⟨hl,hm',hr⟩
  · have h := collapse23 L M R hl hm' (fillLM (by rw [hl,hm']))
    omega
  · have h := collapse32 L M R hl hm' (fillLM (by rw [hl,hm']))
    omega
  · have h := collapse23 R M L hr hm' (fillMR (by rw [hm',hr]))
    omega

theorem perfect_nine_nat (N t : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card=9) :
    ∃ b : A → ℕ, Function.Injective b ∧
      ∀ a, t < b a ∧ b a < t+3*N ∧ (a:ℕ) ∣ b a := by
  classical
  let F (a : A) := (Finset.Ioo t (t+3*N)).filter (fun b => (a:ℕ)∣b)
  have hall : ∀ S : Finset A, S.card ≤ (S.biUnion F).card := by
    intro S
    let S' := S.image Subtype.val
    have he : S'.card=S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hle : S.card≤9 := by
      simpa [hcard] using Finset.card_le_univ S
    have hn := neighborhood N t S' (by
      intro a ha
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
      have hc := Finset.mem_Icc.mp (hA c.property)
      omega) (by omega)
    have hs : nbr N t S' = S.biUnion F := by
      ext b
      simp [nbr,S',F,Finset.mem_biUnion,Finset.mem_image]
    rwa [he,hs] at hn
  obtain ⟨b,hi,hb⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective F).mp hall
  exact ⟨b,hi,fun a => by simpa [F,Finset.mem_filter,Finset.mem_Ioo,and_assoc] using hb a⟩

noncomputable def f3 (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m →
    ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
      (∀ i, a i ∣ b i)}

theorem f3_nine : f3 9 = 9 := by
  classical
  have h9 : 9 ∈ {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = 9 →
    ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
      (∀ i, a i ∣ b i)} := by
    intro N A hA hc x hx
    let t := ⌊x⌋₊
    obtain ⟨b,hbi,hb⟩ := perfect_nine_nat N t A hA hc
    let e : Fin 9 ≃ A := Fintype.equivOfCardEq (by simp [hc])
    refine ⟨fun i => (e i).val,fun i => b (e i),
      Subtype.val_injective.comp e.injective,hbi.comp e.injective,
      fun i => (e i).property,?_,fun i => (hb (e i)).2.2⟩
    intro i
    obtain ⟨hl,hu,_⟩ := hb (e i)
    have ht : (t:ℝ)≤x := Nat.floor_le (by linarith : 0≤x)
    have ht' : x<(t:ℝ)+1 := Nat.lt_floor_add_one x
    have h₁ : (t:ℝ)+1≤(b (e i):ℝ) := by
      exact_mod_cast (show t+1≤b (e i) by omega)
    have h₂ : (b (e i):ℝ)<(t:ℝ)+3*(N:ℝ) := by exact_mod_cast hu
    exact ⟨by linarith,by linarith⟩
  have hup : ∀ r ∈ {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = 9 →
    ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
      (∀ i, a i ∣ b i)}, r≤9 := by
    intro r hr
    obtain ⟨a,b,hai,hbi,ha,hb,hd⟩ := hr 9 (Finset.Icc 1 9) (by rfl) (by decide) 1 (by norm_num)
    have hh := Fintype.card_le_of_injective
      (fun i : Fin r => (⟨a i,ha i⟩ : (Finset.Icc 1 9 : Finset ℕ)))
      (by intro i j hij; apply hai; exact congrArg Subtype.val hij)
    simpa using hh
  unfold f3
  exact le_antisymm (csSup_le ⟨9,h9⟩ hup) (le_csSup ⟨9,hup⟩ h9)

end Erdos650.Three

#print axioms Erdos650.Three.start_bounds
#print axioms Erdos650.Three.pair_valid
#print axioms Erdos650.Three.pair_gap
#print axioms Erdos650.Three.pair_inj
#print axioms Erdos650.Three.sum_count_bound
#print axioms Erdos650.Three.sum_count_lower
#print axioms Erdos650.Three.six_good
#print axioms Erdos650.Three.small_hall_arith
#print axioms Erdos650.Three.thirds_sizes
#print axioms Erdos650.Three.collapse23
#print axioms Erdos650.Three.collapse32
#print axioms Erdos650.Three.neighborhood
#print axioms Erdos650.Three.perfect_nine_nat
#print axioms Erdos650.Three.f3_nine

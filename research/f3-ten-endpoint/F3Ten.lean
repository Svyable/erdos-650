import Mathlib
import Endpoint
import DistinctGap
import F3Nine

/-!
Endpoint exclusion closes the ten-divisor case of the open 3N
variant. The generalized slot model counts a nonaligned divisor N
as a three-multiple block. Only its aligned two-multiple case is
exceptional. All statements below are unconditional.

Slot construction adapted from the author's Svyable/erdos-650 PR #6,
c3e1f752948524ed6524a8307f64b01cedb9a0c5. The final theorem uses
Erdos650Three.f3 from main's research/f3-triangles/F3Nine.lean.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Erdos650TenEndpoint
open Finset
open scoped BigOperators

def first (x a : ℤ) : ℤ := a*(x/a+1)

def Exceptional (N x a : ℤ) : Prop :=
  a = N ∧ first x a = x + N

instance (N x a : ℤ) : Decidable (Exceptional N x a) := by
  unfold Exceptional
  infer_instance

def Good (N x a : ℤ) : Prop :=
  ¬ Exceptional N x a ∧ N < 2*a ∧ x+3*N ≤ first x a+3*a

instance (N x a : ℤ) : Decidable (Good N x a) := by
  unfold Good
  infer_instance

def slots (N x a : ℤ) : Finset (ℤ × ℤ) :=
  if Exceptional N x a then {(0,1)}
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
  unfold Exceptional at *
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
            unfold Good Exceptional at *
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
      4*(if Exceptional N x a then 1 else 0) +
      (if 2*a=N then 1 else 0) = 5 := by
  by_cases hN : Exceptional N x a
  · have hng : ¬Good N x a := by unfold Good; tauto
    have hhalf : 2*a≠N := by unfold Exceptional at hN; omega
    simp only [slots,ite_eq_left hN,ite_eq_right hng,ite_eq_right hhalf]
    decide
  · by_cases hlt : 2*a<N
    · have hng : ¬Good N x a := by unfold Good Exceptional; omega
      have hhalf : 2*a≠N := by omega
      simp only [slots,ite_eq_right hN,ite_eq_left hlt,ite_eq_right hng,ite_eq_right hhalf]
      decide
    · by_cases hhalf : 2*a=N
      · have hng : ¬Good N x a := by unfold Good Exceptional; omega
        simp only [slots,ite_eq_right hN,ite_eq_right hlt,ite_eq_left hhalf,ite_eq_right hng]
        decide
      · by_cases hg : Good N x a
        · simp only [slots,ite_eq_right hN,ite_eq_right hlt,ite_eq_right hhalf,ite_eq_left hg]
          decide
        · simp only [slots,ite_eq_right hN,ite_eq_right hlt,ite_eq_right hhalf,ite_eq_right hg]
          decide

theorem slot_base {N x a : ℤ} (_ha : 0<a) (_haN : a≤N) :
    3 ≤ (slots N x a).card+2*(if Exceptional N x a then 1 else 0) := by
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
       4*(S.filter (Exceptional N x)).card +
       (S.filter (fun a=>2*a=N)).card = 5*S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hS a (Finset.mem_insert_self _ _)
    have h' := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    have hc := slot_cost (x:=x) h.1 h.2
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    rw [filter_card_insert S a (Good N x) ha,
      filter_card_insert S a (Exceptional N x) ha,
      filter_card_insert S a (fun a=>2*a=N) ha]
    omega

theorem sum_base (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) :
    3*S.card ≤ (∑ a∈S,(slots N x a).card)+2*(S.filter (Exceptional N x)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hS a (Finset.mem_insert_self _ _)
    have h' := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    have hc := slot_base (x:=x) h.1 h.2
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    rw [filter_card_insert S a (Exceptional N x) ha]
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


/-- Remove the two internal third boundaries. Good blocks never use them. -/
def interiorNeighbors (N x : ℤ) (S : Finset ℤ) : Finset ℤ :=
  ((neighbors N x S).erase (x+N)).erase (x+2*N)

theorem good_model (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) :
    ∃ L M R : Finset ℤ, ∃ P : Finset (ℤ × ℤ),
      L.card+M.card+R.card = (interiorNeighbors N x S).card ∧
      P.card = (S.filter (Good N x)).card ∧
      P ⊆ L ×ˢ M ∧
      (∀ p∈P, 2*p.2-p.1∈R) ∧
      Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ)) := by
  classical
  let G := neighbors N x S
  let H := interiorNeighbors N x S
  let L := H.filter (·≤x+N)
  let M := (H.filter (fun b=>x+N<b)).filter (·≤x+2*N)
  let R := (H.filter (fun b=>x+N<b)).filter (fun b=>¬b≤x+2*N)
  let f (a : ℤ) : ℤ × ℤ := (first x a,first x a+a)
  let P := (S.filter (Good N x)).image f
  have hsize : L.card+M.card+R.card=H.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s:=H) (·≤x+N)
    have h2 := Finset.card_filter_add_card_filter_not
      (s:=H.filter (fun b=>x+N<b)) (·≤x+2*N)
    have h3 : (H.filter (fun b=>¬ b≤x+N)) = H.filter (fun b=>x+N<b) := by
      ext b
      simp [not_le]
    rw [h3] at h1
    change L.card+_ = H.card at h1
    change M.card+R.card=_ at h2
    omega
  have hf : Function.Injective f := by
    intro a b he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change first x a=first x b at h1
    change first x a+a=first x b+b at h2
    omega
  have hcoords (a : ℤ) (ha : a∈S.filter (Good N x)) :
      first x a∈L ∧ first x a+a∈M ∧ first x a+2*a∈R := by
    obtain ⟨haS,haG⟩ := Finset.mem_filter.mp ha
    have h := hS a haS
    have hfirst := first_bounds x a h.1
    have hthird := Erdos650Endpoint.strict_thirds h.1 h.2 hfirst haG.1 haG.2.2
    have h0 : first x a ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hfirst.1,by omega⟩,a,haS,first_dvd _ _⟩
    have h1 : first x a+a ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,a,haS,
        Int.dvd_add (first_dvd _ _) (Int.dvd_refl _)⟩
    have h2 : first x a+2*a ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,a,haS,
        Int.dvd_add (first_dvd _ _) (Int.dvd_mul_left _ _)⟩
    have i0 : first x a∈H := Finset.mem_erase.mpr
      ⟨by omega,Finset.mem_erase.mpr ⟨by omega,h0⟩⟩
    have i1 : first x a+a∈H := Finset.mem_erase.mpr
      ⟨by omega,Finset.mem_erase.mpr ⟨by omega,h1⟩⟩
    have i2 : first x a+2*a∈H := Finset.mem_erase.mpr
      ⟨by omega,Finset.mem_erase.mpr ⟨by omega,h2⟩⟩
    exact ⟨Finset.mem_filter.mpr ⟨i0,by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨i1,by omega⟩,by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨i2,by omega⟩,by omega⟩⟩
  refine ⟨L,M,R,P,hsize,Finset.card_image_of_injective _ hf,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(hcoords a ha).1,(hcoords a ha).2.1⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    have h := (hcoords a ha).2.2
    change 2*(first x a+a)-first x a∈R
    convert h using 1; ring
  · intro p hp q hq he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    change (first x a+a)-first x a=(first x b+b)-first x b at he
    have hab : a=b := by omega
    exact congrArg f hab

theorem good_count_le_six (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hg : (neighbors N x S).card≤9) :
    (S.filter (Good N x)).card≤6 := by
  obtain ⟨L,M,R,P,hs,hcard,hsub,hAP,hgap⟩ := good_model S N x hS
  have hle : (interiorNeighbors N x S).card≤(neighbors N x S).card :=
    (Finset.card_erase_le).trans Finset.card_erase_le
  rw [← hcard]
  exact Erdos650.distinct_gap_nine_points L M R (by omega) P hsub hAP hgap

theorem exceptional_anchors (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N)
    (he : 0<(S.filter (Exceptional N x)).card) :
    x+N∈neighbors N x S ∧ x+2*N∈neighbors N x S ∧ 0<N := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp he
  obtain ⟨haS,haE⟩ := Finset.mem_filter.mp ha
  obtain ⟨haN,hfirst⟩ := haE
  subst a
  have hN := (hS N haS).1
  have hd : N ∣ x+N := hfirst ▸ first_dvd x N
  exact ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,N,haS,hd⟩,
    Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,N,haS,
        by convert Int.dvd_add hd (Int.dvd_refl N) using 1; ring⟩,hN⟩

theorem exceptional_good_count_le_four (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hg : (neighbors N x S).card≤9)
    (he : 0<(S.filter (Exceptional N x)).card) :
    (S.filter (Good N x)).card≤4 := by
  obtain ⟨hy,hz,hN⟩ := exceptional_anchors S N x hS he
  have hz' : x+2*N∈(neighbors N x S).erase (x+N) :=
    Finset.mem_erase.mpr ⟨by omega,hz⟩
  have hsize : (interiorNeighbors N x S).card≤7 := by
    unfold interiorNeighbors
    rw [Finset.card_erase_of_mem hz',Finset.card_erase_of_mem hy]
    omega
  obtain ⟨L,M,R,P,hs,hcard,hsub,hAP,hgap⟩ := good_model S N x hS
  rw [← hcard]
  exact Erdos650Endpoint.seven_points_four_triples L M R P (by omega) hsub hAP

/-- Every set of at most ten divisors satisfies the exact neighborhood
inequality in an open integer interval of length 3N. -/
theorem neighborhood_ge (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hs : S.card≤10) :
    S.card≤(neighbors N x S).card := by
  let g := (neighbors N x S).card
  let s := S.card
  let P := ∑ a∈S,(slots N x a).card
  have hcap : 2*P≤g*(g-1) := selected_pair_capacity S N x hS
  have hbase : 3*s≤P+2*(S.filter (Exceptional N x)).card := sum_base S N x hS
  have hn : (S.filter (Exceptional N x)).card≤1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2.1
    have h2 := (Finset.mem_filter.mp hb).2.1
    omega)
  have hh : (S.filter (fun a=>2*a=N)).card≤1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega)
  by_contra! hbad
  change g<s at hbad
  change s≤10 at hs
  have hg9 : g≤9 := by omega
  have hsum := sum_cost S N x hS
  change P+2*(S.filter (Good N x)).card+
    4*(S.filter (Exceptional N x)).card+
    (S.filter (fun a=>2*a=N)).card=5*s at hsum
  by_cases he : (S.filter (Exceptional N x)).card=0
  · have ht := good_count_le_six S N x hS hg9
    interval_cases g <;> omega
  · have ht := exceptional_good_count_le_four S N x hS hg9 (by omega)
    interval_cases g <;> omega
theorem matching_of_card_le_ten (m N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card=m) (hm : m≤10)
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
    have hcardS : S.card≤10 := by
      rw [hc]
      have hh := Finset.card_le_univ s
      simp only [Fintype.card_fin] at hh
      omega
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


/-- Unconditional closure on the f3 definition already on main. -/
theorem f3_eq_of_le_ten (m : ℕ) (hm : m≤10) :
    Erdos650Three.f3 m=m := by
  apply le_antisymm (Erdos650Three.f3_le m)
  unfold Erdos650Three.f3
  apply le_csSup ⟨m,fun r hr => Erdos650Three.good_le hr⟩
  intro N A hA hcard x hx
  exact matching_of_card_le_ten m N A hA hcard hm x hx

theorem f3_ten : Erdos650Three.f3 10=10 :=
  f3_eq_of_le_ten 10 (by decide)

#print axioms selected_pair_capacity
#print axioms sum_cost
#print axioms good_model
#print axioms good_count_le_six
#print axioms exceptional_anchors
#print axioms exceptional_good_count_le_four
#print axioms neighborhood_ge
#print axioms matching_of_card_le_ten
#print axioms f3_eq_of_le_ten
#print axioms f3_ten
end Erdos650TenEndpoint

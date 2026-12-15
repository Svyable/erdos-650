import WindowGlue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650PureThree

def sumKey (p : Cell) : ℤ := p.1+p.2
def diffKey (p : Cell) : ℤ := p.2-p.1
def fiber (E : Finset Cell) (f : Cell → ℤ) (d : ℤ) :=
  E.filter (fun p => f p=d)
def offPairs (E : Finset Cell) :=
  (E ×ˢ E).filter (fun p => p.1≠p.2)
def collisions (E : Finset Cell) (f : Cell → ℤ) :=
  (E ×ˢ E).filter (fun p => p.1≠p.2 ∧ f p.1=f p.2)

theorem offPairs_card (E : Finset Cell) :
    (offPairs E).card=E.card*(E.card-1) := by
  classical
  have heq : (E ×ˢ E).filter (fun p => p.1=p.2)=E.image (fun p => (p,p)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_image.mpr ⟨p.1,(Finset.mem_product.mp hp).1,Prod.ext rfl h⟩
    · intro hp
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hp
      rw [← he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hu⟩,rfl⟩
  have h := Finset.card_filter_add_card_filter_not (s := E ×ˢ E) (fun p => p.1=p.2)
  rw [heq,Finset.card_image_of_injective _ (fun _ _ hp => congrArg Prod.fst hp),
    Finset.card_product] at h
  change E.card+(offPairs E).card=E.card*E.card at h
  by_cases hz : E.card=0
  · simp [hz] at h ⊢
    exact h
  have hmul : E.card*(E.card-1)+E.card=E.card*E.card := by
    calc
      E.card*(E.card-1)+E.card = E.card*((E.card-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = E.card*E.card := by rw [Nat.sub_add_cancel (show 1≤E.card by omega)]
  omega

theorem fiber_total (E : Finset Cell) (f : Cell → ℤ) (I : Finset ℤ)
    (hI : ∀ p∈E,f p∈I) :
    E.card=∑ d∈I,(fiber E f d).card := by
  exact Finset.card_eq_sum_card_fiberwise (show Set.MapsTo f (↑E : Set Cell) (↑I : Set ℤ) from hI)

theorem collisions_total (E : Finset Cell) (f : Cell → ℤ) (I : Finset ℤ)
    (hI : ∀ p∈E,f p∈I) :
    (collisions E f).card=∑ d∈I,(fiber E f d).card*((fiber E f d).card-1) := by
  have hm : Set.MapsTo (fun p : Cell×Cell => f p.1)
      (↑(collisions E f) : Set (Cell×Cell)) (↑I : Set ℤ) := by
    intro p hp
    change p∈collisions E f at hp
    exact hI _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro d _
  have heq : (collisions E f).filter (fun p => f p.1=d)=offPairs (fiber E f d) := by
    ext p
    simp only [collisions,offPairs,fiber,Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hp,hq⟩,hne,he⟩,hd⟩
      exact ⟨⟨⟨hp,hd⟩,⟨hq,he.symm.trans hd⟩⟩,hne⟩
    · rintro ⟨⟨⟨hp,hd⟩,⟨hq,hd'⟩⟩,hne⟩
      exact ⟨⟨⟨hp,hq⟩,hne,hd.trans hd'.symm⟩,hd⟩
  rw [heq,offPairs_card]

def crossCells (p : Cell × Cell) : Cell × Cell :=
  ((p.1.1,p.2.2),(p.2.1,p.1.2))

theorem cross_inj : Function.Injective crossCells := by
  intro p q he
  have hinv (x : Cell×Cell) : crossCells (crossCells x)=x := by
    rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
    rfl
  simpa only [hinv] using congrArg crossCells he

theorem cross_count {E : Finset Cell} {L R : Finset ℤ}
    (hE : E⊆L×ˢR) :
    (collisions E sumKey).card≤(collisions (L×ˢR) diffKey).card := by
  apply Finset.card_le_card_of_injOn crossCells
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hp
    obtain ⟨hp,hne,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hE hp)
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp (hE hq)
    change a+b=c+d at hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hd⟩,Finset.mem_product.mpr ⟨hc,hb⟩⟩,?_,?_⟩
    · intro he
      change (a,d)=(c,b) at he
      have h₁ : a=c := congrArg Prod.fst he
      have h₂ : d=b := congrArg Prod.snd he
      apply hne
      change (a,b)=(c,d)
      exact Prod.ext h₁ h₂.symm
    · change d-a=b-c
      omega
  · exact cross_inj.injOn

theorem diff_fiber_le {L R : Finset ℤ} (d : ℤ) :
    (fiber (L×ˢR) diffKey d).card≤min L.card R.card := by
  apply le_min
  · apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      change p.2-p.1=d at hp'
      change q.2-q.1=d at hq'
      exact Prod.ext he (by omega)
  · apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      change p.2-p.1=d at hp'
      change q.2-q.1=d at hq'
      exact Prod.ext (by omega) he

theorem selected_fiber_le_one {E : Finset Cell}
    (hinj : Set.InjOn diffKey (↑E : Set Cell)) (d : ℤ) :
    (fiber E diffKey d).card≤1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
  exact hinj hp hq (hp'.trans hq'.symm)

/-- Each distinct-difference fiber consumes at least its size minus one
holes; its ordered collision count is at most its size times that cost. -/
theorem fiber_charge {n e k : ℕ} (he : e≤1) (hen : e≤n) (hn : n≤k) :
    n*(n-1)+k*e≤k*n := by
  have hh : n-1≤n-e := by omega
  have hm := Nat.mul_le_mul hn hh
  have heq : k*(n-e)+k*e=k*n := by rw [← Nat.mul_add, Nat.sub_add_cancel hen]
  omega

/-- The cross-collision bound is uniform in all coordinate magnitudes. -/
theorem collision_upper {E : Finset Cell} {L R : Finset ℤ}
    (hE : E⊆L×ˢR) (hinj : Set.InjOn diffKey (↑E : Set Cell)) :
    (collisions E sumKey).card≤min L.card R.card*(L.card*R.card-E.card) := by
  classical
  let G := L×ˢR
  let I := G.image diffKey
  let k := min L.card R.card
  have hG : ∀ p∈G,diffKey p∈I := fun p hp => Finset.mem_image_of_mem _ hp
  have hEI : ∀ p∈E,diffKey p∈I := fun p hp => hG p (hE hp)
  have hcG := fiber_total G diffKey I hG
  have hcE := fiber_total E diffKey I hEI
  have hcC := collisions_total G diffKey I hG
  have hper (d : ℤ) (_hd : d∈I) :
      (fiber G diffKey d).card*((fiber G diffKey d).card-1)+
        k*(fiber E diffKey d).card≤k*(fiber G diffKey d).card := by
    have hsub : fiber E diffKey d⊆fiber G diffKey d := by
      intro p hp
      obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hE hp,hd⟩
    exact fiber_charge (selected_fiber_le_one hinj d) (Finset.card_le_card hsub)
      (diff_fiber_le (L:=L) (R:=R) d)
  have hs := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← hcC,← hcE,← hcG] at hs
  have hcard : E.card≤G.card := Finset.card_le_card hE
  have heq : k*(G.card-E.card)+k*E.card=k*G.card := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hcard]
  have hcross := cross_count hE
  change (collisions E sumKey).card≤(collisions G diffKey).card at hcross
  have hcap : (collisions E sumKey).card≤k*(G.card-E.card) := by omega
  simpa only [G,k,Finset.card_product] using hcap

theorem convex_nat (t n : ℕ) :
    2*t*n≤n*(n-1)+t*(t+1) := by
  by_cases hn0 : n=0
  · simp [hn0]
  have hn : 1≤n := by omega
  have hh : (2:ℤ)*(t:ℤ)*(n:ℤ) ≤ (n:ℤ)*((n:ℤ)-1)+(t:ℤ)*((t:ℤ)+1) := by
    by_cases ht : (n:ℤ)≤(t:ℤ)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤(t:ℤ)-n+1 by omega)]
    · have h' : 0≤(n:ℤ)-t-1 := by omega
      nlinarith [mul_nonneg (show 0≤(n:ℤ)-t by omega) h']
  have hcast : ((2*t*n:ℕ):ℤ)≤((n*(n-1)+t*(t+1):ℕ):ℤ) := by
    push_cast [Nat.cast_sub hn]
    exact hh
  exact_mod_cast hcast

/-- Main uniform collision-sieve inequality, with no finite profile or
numerical coordinate restriction. -/
theorem collision_sieve {E : Finset Cell} {L T R : Finset ℤ}
    (hE : E⊆L×ˢR) (hinj : Set.InjOn diffKey (↑E : Set Cell))
    (hT : ∀ p∈E,sumKey p∈T) (t : ℕ) :
    2*t*E.card≤min L.card R.card*(L.card*R.card-E.card)+T.card*(t*(t+1)) := by
  have htotal := fiber_total E sumKey T hT
  have hcoll := collisions_total E sumKey T hT
  calc
    2*t*E.card = ∑ d∈T, 2*t*(fiber E sumKey d).card := by
      rw [htotal, Finset.mul_sum]
    _ ≤ ∑ d∈T, ((fiber E sumKey d).card*((fiber E sumKey d).card-1)+t*(t+1)) :=
      Finset.sum_le_sum (fun d _ => convex_nat t (fiber E sumKey d).card)
    _ = (collisions E sumKey).card+T.card*(t*(t+1)) := by
      rw [Finset.sum_add_distrib, ← hcoll]
      simp [nsmul_eq_mul]
    _ ≤ _ := Nat.add_le_add_right (collision_upper hE hinj) _

#print axioms offPairs_card
#print axioms fiber_total
#print axioms collisions_total
#print axioms cross_inj
#print axioms cross_count
#print axioms diff_fiber_le
#print axioms selected_fiber_le_one
#print axioms fiber_charge
#print axioms collision_upper
#print axioms convex_nat
#print axioms collision_sieve

end Erdos650PureThree

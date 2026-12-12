import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum

set_option warningAsError true

namespace Erdos650.PrimitiveCut
open Finset

/-- Exactly the union of the neighborhoods of the chosen divisors,
within one fixed finite ambient set of possible multiples. -/
def neighbors (V S : Finset ℕ) : Finset ℕ :=
  V.filter fun z => ∃ a ∈ S, a ∣ z

/-- Minimal failing Hall subset, not an arbitrary low-degree subgraph. -/
structure MinimalDefect (V S : Finset ℕ) : Prop where
  deficient : (neighbors V S).card < S.card
  proper : ∀ T : Finset ℕ, T ⊂ S → T.card ≤ (neighbors V T).card

theorem neighbor_mono {V S T : Finset ℕ} (h : S ⊆ T) :
    neighbors V S ⊆ neighbors V T := by
  intro z hz
  obtain ⟨hv,a,ha,hd⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hv,a,h ha,hd⟩

theorem minimal_defect_one {V S : Finset ℕ} (h : MinimalDefect V S) :
    (neighbors V S).card + 1 = S.card := by
  have hs : S.Nonempty := Finset.card_pos.mp (by have := h.deficient; omega)
  obtain ⟨a,ha⟩ := hs
  have hproper := h.proper (S.erase a) (Finset.erase_ssubset ha)
  rw [Finset.card_erase_of_mem ha] at hproper
  have hm := Finset.card_le_card (neighbor_mono (Finset.erase_subset a S) (V:=V))
  have hd := h.deficient
  omega

/-- Every failing finite Hall instance has an actual minimal obstruction. -/
theorem exists_minimal_defect {V S : Finset ℕ}
    (h : (neighbors V S).card < S.card) :
    ∃ T ⊆ S, MinimalDefect V T := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hp : ∀ T : Finset ℕ, T ⊂ S → T.card ≤ (neighbors V T).card
  · exact ⟨S,Finset.Subset.rfl,⟨h,hp⟩⟩
  · push Not at hp
    obtain ⟨T,hT,hbad⟩ := hp
    obtain ⟨U,hU,hmin⟩ := ih T hT (by omega)
    exact ⟨U,hU.trans hT.1,hmin⟩

/-- Multiples reached exclusively from B, allowing B=S. -/
def exclusive (V S B : Finset ℕ) : Finset ℕ :=
  neighbors V S \ neighbors V (S \ B)

/-- A minimal deficiency is a strict budget for every nonempty group:
one more exclusive point than this bound would contradict minimality. -/
theorem exclusive_budget {V S B : Finset ℕ}
    (h : MinimalDefect V S) (hB : B ⊆ S) (hne : B.Nonempty) :
    (exclusive V S B).card + 1 ≤ B.card := by
  have hp := h.proper (S \ B) (Finset.sdiff_ssubset hB hne)
  have hsub := neighbor_mono (Finset.sdiff_subset : S \ B ⊆ S) (V:=V)
  have hmono := Finset.card_le_card hsub
  have hcount : (exclusive V S B).card =
      (neighbors V S).card - (neighbors V (S \ B)).card := by
    simp [exclusive,Finset.card_sdiff,Finset.inter_eq_left.mpr hsub]
  have hs : (S \ B).card = S.card - B.card := by
    simp [Finset.card_sdiff,Finset.inter_eq_left.mpr hB]
  have he := minimal_defect_one h
  have hb := Finset.card_le_card hB
  rw [hs] at hp
  omega

/-- Every point of a minimal obstruction has a second incident label.
No multiplicity-one row may be discarded as a free variable. -/
theorem no_private_point {V S : Finset ℕ} (h : MinimalDefect V S)
    {z a : ℕ} (hz : z ∈ V) (ha : a ∈ S) (hd : a ∣ z) :
    ∃ b ∈ S, b ≠ a ∧ b ∣ z := by
  classical
  by_contra hn
  have hb : ({a} : Finset ℕ) ⊆ S := by simpa using ha
  have hex := exclusive_budget h hb (Finset.singleton_nonempty a)
  have hm : z ∈ exclusive V S {a} := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hz,a,ha,hd⟩,?_⟩
    intro hz'
    obtain ⟨_,b,hbs,hbd⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hbs,hba⟩ := Finset.mem_sdiff.mp hbs
    exact hn ⟨b,hbs,by simpa using hba,hbd⟩
  have hpos := Finset.card_pos.mpr ⟨z,hm⟩
  rw [Finset.card_singleton] at hex
  omega

/-- The common-divisor cut is defined on labels, not on freely chosen
arithmetic residue representatives. -/
def outside (S : Finset ℕ) (d : ℕ) : Finset ℕ :=
  S.filter fun a => ¬ d ∣ a

theorem outside_subset (S : Finset ℕ) (d : ℕ) : outside S d ⊆ S :=
  Finset.filter_subset _ _

theorem outside_exclusive {V S : Finset ℕ} {d a z : ℕ}
    (ha : a ∈ S) (hz : z ∈ V) (hd : a ∣ z) (hno : ¬ d ∣ z) :
    z ∈ exclusive V S (outside S d) := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hz,a,ha,hd⟩,?_⟩
  intro hb
  obtain ⟨_,b,hbs,hbd⟩ := Finset.mem_filter.mp hb
  obtain ⟨hbs,hnot⟩ := Finset.mem_sdiff.mp hbs
  have hdb : d ∣ b := by
    by_contra hh
    exact hnot (Finset.mem_filter.mpr ⟨hbs,hh⟩)
  exact hno (hdb.trans hbd)

/-- Exact residual period after canceling the common gcd. -/
theorem reduced_period {a d k : ℕ} (ha : 0 < a) :
    d ∣ a*k ↔ d / Nat.gcd d a ∣ k := by
  let g := Nat.gcd d a
  have hg : 0 < g := Nat.gcd_pos_of_pos_right d ha
  have hde : g*(d/g)=d := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left d a)
  have hae : g*(a/g)=a := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right d a)
  have hc : Nat.Coprime (d/g) (a/g) := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro hd
    have hd' : g*(d/g) ∣ g*((a/g)*k) := by
      rw [← Nat.mul_assoc, hde,hae]
      exact hd
    exact hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg hd')
  · intro hd
    have hd' : d/g ∣ (a/g)*k := by
      obtain ⟨l,hl⟩ := hd
      change k = (d/g)*l at hl
      exact ⟨(a/g)*l,by rw [hl,← Nat.mul_assoc,Nat.mul_comm (a/g) (d/g),Nat.mul_assoc]⟩
    have hh := Nat.mul_dvd_mul_left g hd'
    rwa [← Nat.mul_assoc,hde,hae] at hh

/-- Multiples of the forbidden period in h consecutive indices can
occupy at most one index per block of r indices. The offset t is arbitrary. -/
theorem blocked_index_budget (t h r K : ℕ) (hr : 0 < r)
    (hcover : h ≤ K*r) :
    ((Finset.range h).filter fun i => r ∣ t+i).card ≤ K := by
  rw [← Finset.card_range K]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => i/r)
  · intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr (lt_of_lt_of_le hi' hcover))
  · intro i hi j hj he
    have hmodi := Nat.mod_lt i hr
    have hmodj := Nat.mod_lt j hr
    have hdi := Nat.mod_add_div i r
    have hdj := Nat.mod_add_div j r
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    change i/r = j/r at he
    rw [he] at hdi
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · have hgap := Nat.dvd_sub hj' hi'
      rw [show t+j-(t+i)=j-i by omega] at hgap
      have hh := Nat.le_of_dvd (by omega : 0 < j-i) hgap
      omega
    · have hgap := Nat.dvd_sub hi' hj'
      rw [show t+i-(t+j)=i-j by omega] at hgap
      have hh := Nat.le_of_dvd (by omega : 0 < i-j) hgap
      omega

/-- Arithmetic obstruction: if a lies outside the d-divisible label
group, then h consecutive a-multiples consume h-K of its strict
exclusive budget, with r=d/gcd(d,a) and h<=K*r. -/
theorem reduced_cut_budget {V S : Finset ℕ} (hmin : MinimalDefect V S)
    {a d t h K : ℕ} (ha : a ∈ S) (hap : 0 < a) (hd : 0 < d) (hna : ¬ d ∣ a)
    (hcover : h ≤ K*(d/Nat.gcd d a))
    (hwin : ∀ i < h, a*(t+i) ∈ V) :
    h+1 ≤ (outside S d).card + K := by
  let r := d/Nat.gcd d a
  have hg : Nat.gcd d a ≤ d := Nat.gcd_le_left a hd
  have hr : 0 < r := Nat.div_pos hg (Nat.gcd_pos_of_pos_right d hap)
  let B := outside S d
  have haB : a ∈ B := Finset.mem_filter.mpr ⟨ha,hna⟩
  have hb := exclusive_budget hmin (outside_subset S d) ⟨a,haB⟩
  let U := (Finset.range h).filter fun i => ¬ r ∣ t+i
  have hcard : U.card + ((Finset.range h).filter fun i => r ∣ t+i).card = h := by
    simpa [U,Nat.add_comm] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.range h) (fun i => r ∣ t+i))
  have hblock := blocked_index_budget t h r K hr hcover
  have hinj : Function.Injective (fun i : ℕ => a*(t+i)) := by
    intro i j he
    have hh := Nat.eq_of_mul_eq_mul_left hap he
    omega
  have hmap : U.image (fun i => a*(t+i)) ⊆ exclusive V S B := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,hbad⟩ := Finset.mem_filter.mp hi
    have hno : ¬ d ∣ a*(t+i) := fun hh => hbad ((reduced_period hap).mp hh)
    exact outside_exclusive ha (hwin i (Finset.mem_range.mp hi)) (Nat.dvd_mul_right _ _) hno
  have hc := Finset.card_le_card hmap
  rw [Finset.card_image_of_injective _ hinj] at hc
  change U.card ≤ (exclusive V S (outside S d)).card at hc
  omega

/-- The actual strict integer 3N window (positive labels in [1,N]). -/
def window (N X : ℕ) : Finset ℕ := Finset.Ioo X (X+3*N)

def firstIndex (X a : ℕ) := X/a+1

theorem consecutive_window {N X a h : ℕ} (ha : 0 < a)
    (hstrict : h*a < 3*N) :
    ∀ i < h, a*(firstIndex X a+i) ∈ window N X := by
  intro i hi
  have hdiv := Nat.mod_add_div X a
  have hmod := Nat.mod_lt X ha
  have he : a*(firstIndex X a+i) = a*(X/a) + a*(1+i) := by
    unfold firstIndex
    rw [Nat.add_assoc,Nat.mul_add]
  have hb : a*(1+i) ≤ a*h := Nat.mul_le_mul_left a (by omega)
  have hlow : a ≤ a*(1+i) := by
    simpa using Nat.mul_le_mul_left a (show 1 ≤ 1+i by omega)
  unfold window
  apply Finset.mem_Ioo.mpr
  rw [he]
  rw [Nat.mul_comm a h] at hb
  exact ⟨by omega,by omega⟩

/-- Two consecutive multiples always exist in a strict 3N window
when 0<a<=N, including the aligned endpoint label N. -/
theorem two_window {N X a : ℕ} (ha : 0<a) (haN : a≤N) :
    ∀ i < 2, a*(firstIndex X a+i) ∈ window N X :=
  consecutive_window ha (by omega)

/-- Unique nondivisible label is impossible, for every modulus d>0,
not just for prime d. -/
theorem no_single_exception {N X : ℕ} {S : Finset ℕ}
    (hmin : MinimalDefect (window N X) S)
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) {d : ℕ} (hd : 0<d)
    (hne : (outside S d).Nonempty) :
    2 ≤ (outside S d).card := by
  obtain ⟨a,haB⟩ := hne
  obtain ⟨ha,hna⟩ := Finset.mem_filter.mp haB
  have h := hS a ha
  have hr : 2 ≤ d/Nat.gcd d a := by
    have hnd : ¬ d/Nat.gcd d a ∣ 1 := by
      intro hh
      have he := (reduced_period (a:=a) h.1).mpr hh
      apply hna
      simpa using he
    by_contra hb
    have hle : d/Nat.gcd d a ≤ 1 := by omega
    have hpos : 0 < d/Nat.gcd d a :=
      Nat.div_pos (Nat.gcd_le_left a hd) (Nat.gcd_pos_of_pos_right d h.1)
    have he : d/Nat.gcd d a = 1 := by omega
    exact hnd (by simp [he])
  have hh := reduced_cut_budget hmin ha h.1 hd hna
    (h:=2) (t:=firstIndex X a) (K:=1) (by simpa using hr)
    (two_window h.1 h.2)
  omega

/-- An odd prime has either no exceptional divisor or at least three.
If there were only two, at least one is strictly below N, hence has
three consecutive multiples; at most one can be divisible by p. -/
theorem odd_prime_three_exceptions {N X : ℕ} {S : Finset ℕ}
    (hmin : MinimalDefect (window N X) S)
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) {p : ℕ} (hp : p.Prime) (hp3 : 3≤p)
    (hne : (outside S p).Nonempty) :
    3 ≤ (outside S p).card := by
  have htwo := no_single_exception hmin hS hp.pos hne
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (outside S p).card)
  have hchoose : ∃ c ∈ outside S p, c<N := by
    have haN := (hS a (Finset.mem_filter.mp ha).1).2
    have hbN := (hS b (Finset.mem_filter.mp hb).1).2
    by_cases ha' : a<N
    · exact ⟨a,ha,ha'⟩
    · exact ⟨b,hb,by omega⟩
  obtain ⟨c,hc,hcN⟩ := hchoose
  obtain ⟨hcS,hpc⟩ := Finset.mem_filter.mp hc
  have hcp := (hS c hcS).1
  have hg : Nat.gcd p c = 1 := (hp.coprime_iff_not_dvd.mpr hpc)
  have hr : 3 ≤ p/Nat.gcd p c := by simpa [hg] using hp3
  have hh := reduced_cut_budget hmin hcS hcp hp.pos hpc
    (h:=3) (t:=firstIndex X c) (K:=1) (by simpa using hr)
    (consecutive_window hcp (by omega))
  omega

/-- The common gcd survives deletion of any single label, expressed
without any choice of gcd function on an empty set. -/
theorem common_divisor_restoration {N X : ℕ} {S : Finset ℕ}
    (hmin : MinimalDefect (window N X) S)
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) {a d : ℕ} (ha : a ∈ S) (hd : 0<d)
    (hrest : ∀ b ∈ S.erase a, d ∣ b) : d ∣ a := by
  by_contra hn
  have he : outside S d = {a} := by
    ext b
    simp only [outside,Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hb,hnd⟩
      by_contra hne
      exact hnd (hrest b (Finset.mem_erase.mpr ⟨hne,hb⟩))
    · rintro rfl
      exact ⟨ha,hn⟩
  have h := no_single_exception hmin hS hd
    (show (outside S d).Nonempty by rw [he]; exact Finset.singleton_nonempty _)
  rw [he,Finset.card_singleton] at h
  omega

#print axioms minimal_defect_one
#print axioms exists_minimal_defect
#print axioms exclusive_budget
#print axioms no_private_point
#print axioms outside_exclusive
#print axioms reduced_period
#print axioms blocked_index_budget
#print axioms reduced_cut_budget
#print axioms consecutive_window
#print axioms two_window
#print axioms no_single_exception
#print axioms odd_prime_three_exceptions
#print axioms common_divisor_restoration


/-- Full matching, with precisely the actual finite divisor neighborhood. -/
def HasMatching (V S : Finset ℕ) : Prop :=
  ∃ f : S → ℕ, Function.Injective f ∧ ∀ a, f a ∈ V ∧ a.val ∣ f a

theorem failure_has_minimal {V S : Finset ℕ}
    (hbad : ¬ HasMatching V S) : ∃ T ⊆ S, MinimalDefect V T := by
  classical
  by_contra hn
  apply hbad
  let N (a : S) := V.filter fun z => a.val ∣ z
  have hhall : ∀ U : Finset S, U.card ≤ (U.biUnion N).card := by
    intro U
    let T := U.image Subtype.val
    have hTS : T ⊆ S := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
      exact b.property
    have hcard : T.card = U.card :=
      Finset.card_image_of_injective U Subtype.val_injective
    have heq : neighbors V T = U.biUnion N := by
      ext z
      constructor
      · intro hz
        obtain ⟨hv,a,ha,hd⟩ := Finset.mem_filter.mp hz
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨hv,hd⟩⟩
      · intro hz
        obtain ⟨a,ha,haz⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨hv,hd⟩ := Finset.mem_filter.mp haz
        exact Finset.mem_filter.mpr ⟨hv,a.val,Finset.mem_image_of_mem _ ha,hd⟩
    rw [← heq,← hcard]
    by_contra! h
    obtain ⟨B,hB,hmin⟩ := exists_minimal_defect h
    exact hn ⟨B,hB.trans hTS,hmin⟩
  obtain ⟨f,hfi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hhall
  exact ⟨f,hfi,fun a => Finset.mem_filter.mp (hf a)⟩

/-- A genuine matching failure in an open real 3N interval yields
a minimal obstruction in the strict integer window at floor(x).
This direction deliberately uses a smaller integer window. -/
theorem real_failure_has_minimal (N : ℕ) (A : Finset ℕ) (x : ℝ)
    (hx : 0 ≤ x)
    (hbad : ¬ ∃ f : A → ℕ, Function.Injective f ∧
      ∀ a, x < (f a : ℝ) ∧ (f a : ℝ) < x+3*(N:ℝ) ∧ a.val ∣ f a) :
    ∃ S ⊆ A, MinimalDefect (window N ⌊x⌋₊) S := by
  apply failure_has_minimal
  rintro ⟨f,hfi,hf⟩
  apply hbad
  refine ⟨f,hfi,?_⟩
  intro a
  obtain ⟨ha,hd⟩ := hf a
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ioo.mp ha
  have hfloor := Nat.floor_le hx
  have hfloor' := Nat.lt_floor_add_one x
  have h1 : (⌊x⌋₊ : ℝ)+1 ≤ (f a : ℝ) := by
    exact_mod_cast (show ⌊x⌋₊+1 ≤ f a by omega)
  have h2 : (f a : ℝ) < (⌊x⌋₊ : ℝ)+3*(N:ℝ) := by exact_mod_cast hhi
  exact ⟨hfloor'.trans_le h1, h2.trans_le (add_le_add_left hfloor _),hd⟩

/-- Sparse ambient sets cannot replace the actual interval. The bound
can be sharp even on an exact minimally deficient incidence system. -/
theorem sparse_control : MinimalDefect ({4,6} : Finset ℕ) ({1,2,3} : Finset ℕ) := by
  constructor
  · decide
  · intro T hT
    have hsub : T ⊆ ({1,2,3} : Finset ℕ) := hT.1
    have hs : T.card < 3 := by
      have h := Finset.card_lt_card hT
      simpa using h
    have htable : ∀ U : ↥(({1,2,3} : Finset ℕ).powerset),
        U.val.card < 3 → U.val.card ≤ (neighbors {4,6} U.val).card := by
      decide
    exact htable ⟨T,Finset.mem_powerset.mpr hsub⟩ hs

theorem sparse_sharp :
    (outside ({1,2,3} : Finset ℕ) 3).card = 2 ∧
    (exclusive ({4,6} : Finset ℕ) {1,2,3} (outside {1,2,3} 3)).card = 1 := by decide

#print axioms failure_has_minimal
#print axioms real_failure_has_minimal
#print axioms sparse_control
#print axioms sparse_sharp
end Erdos650.PrimitiveCut


import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Combinatorics.Hall.Finite

/-! Strict 3N windows, with marks expressed relative to the integer origin. -/
set_option autoImplicit false
namespace FirstFailure
open Finset

abbrev Pool := Finset ℤ
def hits (o N d : ℤ) : Pool := (Ioo 0 (3*N)).filter fun z => d ∣ o+z
def marks (o N : ℤ) (D : Pool) := D.biUnion (hits o N)
def left (N : ℤ) (A : Pool) := A.filter fun x => x ≤ N
def mid (N : ℤ) (A : Pool) := A.filter fun x => N < x ∧ x ≤ 2*N
def right (N : ℤ) (A : Pool) := A.filter fun x => 2*N < x

lemma hit {o N d z : ℤ} : z ∈ hits o N d ↔ 0 < z ∧ z < 3*N ∧ d ∣ o+z := by
  simp only [hits, mem_filter, mem_Ioo, and_assoc]

lemma mark {o N z : ℤ} {D : Pool} : z ∈ marks o N D ↔
    ∃ d ∈ D, 0 < z ∧ z < 3*N ∧ d ∣ o+z := by
  simp only [marks, mem_biUnion, hit]

structure Circuit (o N : ℤ) (D : Pool) : Prop where
  max_mem : N ∈ D
  bounds : ∀ d ∈ D, 0 < d ∧ d ≤ N
  tight : (marks o N D).card + 1 = D.card
  proper : ∀ E : Pool, E.card < D.card → ∀ k M : ℤ, (∀ d ∈ E, 0 < d ∧ d ≤ M) →
    E.card ≤ (marks k M E).card

theorem extractCircuit {o N : ℤ} {D : Pool}
    (b : ∀ d ∈ D, 0 < d ∧ d ≤ N) (bad : (marks o N D).card < D.card) :
    ∃ (k M : ℤ) (B : Pool), B.card ≤ D.card ∧ Circuit k M B := by
  classical
  let P (q : ℕ) := ∃ (k M : ℤ) (B : Pool), B.card = q ∧
    (∀ d ∈ B, 0 < d ∧ d ≤ M) ∧ (marks k M B).card < q
  have h : ∃ q, P q := ⟨_,o,N,D,rfl,b,bad⟩
  obtain ⟨k,M,B,eq,bB,lt⟩ := Nat.find_spec h
  have minB (E : Pool) (e : E.card < B.card) (t R : ℤ)
      (bd : ∀ d ∈ E, 0 < d ∧ d ≤ R) : E.card ≤ (marks t R E).card := by
    by_contra! l
    exact Nat.find_min h (show E.card < Nat.find h by omega) ⟨t,R,E,rfl,bd,l⟩
  have ne : B.Nonempty := card_pos.mp (by omega)
  let u := B.max' ne
  have hu : u ∈ B := max'_mem B ne
  have bu (d : ℤ) (hd : d ∈ B) : 0 < d ∧ d ≤ u := ⟨(bB d hd).1, le_max' B d hd⟩
  have sub : marks k u B ⊆ marks k M B := by
    intro z hz
    obtain ⟨d,hd,a,c,f⟩ := mark.mp hz
    have := (bB u hu).2
    exact mark.mpr ⟨d,hd,a,by omega,f⟩
  have he := card_erase_add_one hu
  have lower := minB (B.erase u) (by omega) k u (fun d hd => bu d (mem_of_mem_erase hd))
  have sub' : marks k u (B.erase u) ⊆ marks k u B := by
    intro z hz
    obtain ⟨d,hd,w⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨d,mem_of_mem_erase hd,w⟩
  have := card_le_card sub
  have := card_le_card sub'
  have cap := Nat.find_min' h (show P D.card from ⟨o,N,D,rfl,b,bad⟩)
  exact ⟨k,u,B,by omega,hu,bu,by omega,minB⟩

variable {o N : ℤ} {D : Pool}

theorem Circuit.owners (h : Circuit o N D) {z : ℤ} (hz : z ∈ marks o N D) :
    ∃ a ∈ D, ∃ b ∈ D, b ≠ a ∧ a ∣ o+z ∧ b ∣ o+z := by
  obtain ⟨a,ha,_,_,ea⟩ := mark.mp hz
  have e := card_erase_add_one ha
  have l := h.proper (D.erase a) (by omega) o N
    (fun d hd => h.bounds d (mem_of_mem_erase hd))
  have same : marks o N (D.erase a) = marks o N D := by
    refine eq_of_subset_of_card_le ?_ (by have := h.tight; omega)
    intro t ht
    obtain ⟨d,hd,w⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨d,mem_of_mem_erase hd,w⟩
  rw [← same] at hz
  obtain ⟨b,hb,_,_,eb⟩ := mark.mp hz
  exact ⟨a,ha,b,(mem_erase.mp hb).2,(mem_erase.mp hb).1,ea,eb⟩

def lastHit (o d c : ℤ) := c - (o+c)%d

theorem cut (o d c : ℤ) (p : 0 < d) :
    d ∣ o+lastHit o d c ∧ lastHit o d c ≤ c ∧ c < lastHit o d c+d := by
  have hn := Int.emod_nonneg (o+c) (by omega : d ≠ 0)
  have hb := Int.emod_lt_of_pos (o+c) p
  unfold lastHit
  refine ⟨?_, by omega, by omega⟩
  rw [← Int.add_sub_assoc, Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod,
    Int.sub_self, Int.zero_emod]

theorem shift {d t : ℤ} (a : d ∣ o+t) : d ∣ o+(t+d) ∧ d ∣ o+(t-d) := by
  rw [← Int.add_assoc, ← Int.add_sub_assoc]
  exact ⟨Int.dvd_add a (dvd_refl d), Int.dvd_sub a (dvd_refl d)⟩
end FirstFailure
#print axioms FirstFailure.extractCircuit
#print axioms FirstFailure.Circuit.owners

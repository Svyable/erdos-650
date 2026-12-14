import Cut
import Mathlib.Tactic

/-! The fourteen-label gap-only coverage statement becomes false at sixteen. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace PacketRanks.Barrier
open Finset

def S : Family := {
  ⟨4,7,10,4,7,10⟩,
  ⟨4,8,11,4,8,11⟩,
  ⟨4,6,8,8,9,11⟩,
  ⟨4,9,12,4,9,12⟩,
  ⟨3,7,11,3,7,11⟩,
  ⟨3,5,8,5,8,10⟩,
  ⟨3,9,13,3,9,13⟩,
  ⟨2,8,12,2,8,12⟩,
  ⟨2,5,10,2,5,10⟩,
  ⟨2,9,14,2,9,14⟩,
  ⟨1,8,13,1,8,13⟩,
  ⟨1,7,12,1,7,12⟩,
  ⟨1,5,11,1,5,11⟩,
  ⟨0,7,14,0,7,14⟩,
  ⟨0,6,13,0,6,13⟩,
  ⟨0,5,12,0,5,12⟩}

def y (i : ℕ) : ℤ := ([0,6,8,12,14,16,17,19,20,23,24,26,32,34,38] : List ℤ)[i]?.getD 0

lemma inc (i j : ℕ) (lt : i < j) (hi : j < 15) : y i < y j := by
  have ok : ∀ i j : Fin 15, i.val < j.val → y i.val < y j.val := by decide +kernel
  exact ok ⟨i,by omega⟩ ⟨j,hi⟩ lt

lemma slopes : ∀ b ∈ S, y b.t-y b.u = y b.u-y b.i ∧
    y b.v-y b.s = y b.u-y b.i ∧ y b.j-y b.v = y b.u-y b.i := by decide +kernel

lemma distinct : ∀ b ∈ S, ∀ d ∈ S, y b.u-y b.i = y d.u-y d.i → b=d := by decide +kernel

lemma shape : ∀ b ∈ S, Shape 15 5 10 false b := by unfold Shape; decide +kernel

lemma ap {i t j : ℕ} (p : Triple S i t j) : i<t ∧ t<j ∧ j<15 ∧ y i+y j=2*y t := by
  obtain ⟨b,hb,tr⟩ := p
  obtain ⟨_,_,_,_,_,_,_,k⟩ := shape b hb
  obtain ⟨_,_,_⟩ := slopes b hb
  rcases tr with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases k with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_,_,_⟩ <;> omega

lemma le {i j : ℕ} (ij : i ≤ j) (hi : j < 15) : y i ≤ y j := by
  rcases Nat.eq_or_lt_of_le ij with rfl|h
  · exact le_rfl
  exact (inc _ _ h hi).le

theorem rank_search : Search 15 5 10 false 16 S := by
  refine ⟨by decide +kernel,?_,?_,shape,?_⟩
  · intro b hb d hd u v
    exact distinct b hb d hd (by rw [u,v])
  · intro b hb d hd u v
    exact distinct b hb d hd (by rw [←(slopes b hb).2.2,←(slopes d hd).2.2,u,v])
  intro i t j a b c p q
  obtain ⟨_,_,_,_⟩ := ap p
  obtain ⟨_,_,_,_⟩ := ap q
  constructor
  · intro ia jc
    have := le ia (by omega)
    have := le jc (by omega)
    by_contra! bad
    have := inc _ _ bad (by omega)
    omega
  · intro ia jc eq
    subst b
    have := le ia (by omega)
    have := le jc (by omega)
    constructor
    · by_contra ne
      have := inc i a (by omega) (by omega)
      omega
    · by_contra ne
      have := inc j c (by omega) (by omega)
      omega

lemma equal {i j a b : ℕ} (e : Equal S i j a b) : y j-y i = y b-y a := by
  induction e with
  | ap t => have := ap t; omega
  | _ => omega

theorem no_clash : ¬ Clash 15 S := by
  intro c
  cases c with
  | @nested i j a b e u v w lt hi =>
    have := equal e
    have := le u (by omega)
    have := le v hi
    rcases w with l|r
    · have := inc a i l (by omega)
      omega
    · have := inc j b r hi
      omega
  | left e f g ne =>
    have h := equal e
    obtain ⟨u,hu,rfl,rfl⟩ := f
    obtain ⟨v,hv,rfl,rfl⟩ := g
    rw [distinct u hu v hv h] at ne
    exact ne rfl
  | right e f g ne =>
    have h := equal e
    obtain ⟨u,hu,rfl,rfl⟩ := f
    obtain ⟨v,hv,rfl,rfl⟩ := g
    rw [(slopes u hu).2.2,(slopes v hv).2.2] at h
    rw [distinct u hu v hv h] at ne
    exact ne rfl

/-- Just three of the sixteen blocks suffice to exclude every realization. -/
theorem violates : ¬ Dominance S := by
  intro h
  exact h ⟨4,8,11,4,8,11⟩ (by decide +kernel) ⟨3,5,8,5,8,10⟩ (by decide +kernel)
    ⟨1,5,11,1,5,11⟩ (by decide +kernel) (by decide) (.inr ⟨le_rfl,le_rfl⟩)

theorem no_model (x : ℕ → ℤ) : ¬ Model x 15 5 10 false S :=
  fun h => violates h.dominance

end PacketRanks.Barrier
#print axioms PacketRanks.Barrier.violates
#print axioms PacketRanks.Barrier.rank_search
#print axioms PacketRanks.Barrier.no_clash
#print axioms PacketRanks.Barrier.no_model

import HallNine
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic

namespace Erdos650
open Finset Erdos650F3Interval

noncomputable def f₃ (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
      (∀ i, a i ∣ b i)}

theorem full_matching_le_nine {m N : ℕ} (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hm : A.card = m) (hm9 : m ≤ 9)
    (x : ℝ) (hx : 1 ≤ x) :
    ∃ a b : Fin m → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x+3*(N : ℝ))) ∧
      (∀ i, a i ∣ b i) := by
  classical
  let t := ⌊x⌋₊
  let fibers : A → Finset ℕ := fun a =>
    (Finset.Ioo t (t+3*N)).filter (fun b => a.val ∣ b)
  have hHall : ∀ s : Finset A, s.card ≤ (s.biUnion fibers).card := by
    intro s
    let S := s.image (fun a : A => a.val)
    have hcard : S.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hS : S ⊆ A := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact i.property
    have hvalid : ∀ a ∈ S, 0<a ∧ a≤N := by
      intro a ha
      have h := Finset.mem_Icc.mp (hA (hS ha))
      omega
    have hS9 : S.card ≤ 9 := by
      have hh := Finset.card_le_card hS
      omega
    have h := hall_neighborhood (t := t) S hvalid hS9
    have heq : neigh N t S = s.biUnion fibers := by
      ext b
      constructor
      · intro hb
        obtain ⟨hi,a,ha,hd⟩ := Finset.mem_filter.mp hb
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hi,hd⟩⟩
      · intro hb
        obtain ⟨j,hj,hb⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hi,j.val,Finset.mem_image.mpr ⟨j,hj,rfl⟩,hd⟩
    rwa [hcard,heq] at h
  obtain ⟨b,hbi,hbf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' fibers).mp hHall
  let e : Fin m ≃ A := (Finset.equivFinOfCardEq hm).symm
  refine ⟨fun i => (e i).val, fun i => b (e i),
    Subtype.val_injective.comp e.injective, hbi.comp e.injective,
    fun i => (e i).property, ?_, ?_⟩
  · intro i
    have hi := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hbf (e i))).1
    have hlow : x < (t : ℝ)+1 := Nat.lt_floor_add_one x
    have hhigh : (t : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h1 : (t : ℝ)+1 ≤ (b (e i) : ℝ) := by
      exact_mod_cast (show t+1≤b (e i) by omega)
    have h2 : (b (e i) : ℝ) < (t : ℝ)+3*(N : ℝ) := by exact_mod_cast hi.2
    exact ⟨lt_of_lt_of_le hlow h1, by linarith⟩
  · intro i
    exact (Finset.mem_filter.mp (hbf (e i))).2

theorem f₃_eq_self {m : ℕ} (hm9 : m≤9) : f₃ m = m := by
  classical
  let S : Set ℕ := {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
      (∀ i, a i ∣ b i)}
  change sSup S = m
  have hmem : m∈S := by
    intro N A hA hm x hx
    exact full_matching_le_nine A hA hm hm9 x hx
  have hbound : ∀ r∈S, r≤m := by
    intro r hr
    let A := Finset.Icc 1 m
    have hA : A.card = m := by simp [A]
    obtain ⟨a,_,ha,_,ham,_,_⟩ := hr m A (by rfl) hA 1 (by norm_num)
    let a' : Fin r → A := fun i => ⟨a i,ham i⟩
    have hInj : Function.Injective a' := by
      intro i j hij
      exact ha (congrArg Subtype.val hij)
    have hc := Fintype.card_le_of_injective a' hInj
    simpa [hA] using hc
  have hb : BddAbove S := ⟨m,hbound⟩
  exact le_antisymm (csSup_le ⟨m,hmem⟩ hbound) (le_csSup hb hmem)

theorem f₃_nine : f₃ 9 = 9 := f₃_eq_self (by decide)

#print axioms full_matching_le_nine
#print axioms f₃_eq_self
#print axioms f₃_nine

end Erdos650

/-
Full length-3N variant, including the open real endpoints, Hall matching,
cardinality upper bound, and sSup definition. Uses the actual interval
pair injection, not an assumed Hall-pair inequality. No admitted facts.

Replay in this directory, using Lean 4.35.0-rc2 and mathlib revision
065356127b1dc0016f66b7283ce0ce2c4055aa55:
  LEAN_PATH=.:<mathlib and dependency olean paths> lean -DwarningAsError=true -o TripleCollapse.olean TripleCollapse.lean
  LEAN_PATH=.:<mathlib and dependency olean paths> lean -DwarningAsError=true -o IntervalPairs.olean IntervalPairs.lean
  LEAN_PATH=.:<mathlib and dependency olean paths> lean -DwarningAsError=true -o HallNine.olean HallNine.lean
  LEAN_PATH=.:<mathlib and dependency olean paths> lean -DwarningAsError=true -o F3Exact.olean F3Exact.lean

Repository-pinned Lean 4.28.0 build is separate and was not tested.
No external submission. The statement is the length-3N variant of #650,
not a new solution of the already-solved length-2N original.
-/

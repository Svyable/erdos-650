import PacketWindow
import FinalGadgets
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! The remaining input is bounded rank coverage. The integer windows
are contained in the real windows even at integral left endpoints. -/

namespace PacketRanks
open Finset Erdos650Three
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem good_of_coverage (cov : Coverage) {m : ℕ} (size : m ≤ 16) : Good m m := by
  intro N A sub count x hx
  let D := A.image (fun a : ℕ => (a : ℤ))
  have dc : D.card = m := (card_image_of_injective _ Nat.cast_injective).trans count
  have bd (a : ℤ) (ha : a ∈ D) : 0 < a ∧ a ≤ (N : ℤ) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨l,r⟩ := mem_Icc.mp (sub hb)
    omega
  let k : ℤ := ⌊x⌋
  have kl : (k : ℝ) ≤ x := Int.floor_le x
  have ku : x < (k : ℝ)+1 := Int.lt_floor_add_one x
  have kp : 1 ≤ k := Int.le_floor.mpr (by simpa using hx)
  obtain ⟨f,inj,hf⟩ := matching_of_coverage cov k N D (dc.le.trans size) bd
  let e : Fin m ≃ A := (Fintype.equivFinOfCardEq (α := A) (by rw [Fintype.card_coe,count])).symm
  let idx : Fin m → D := fun i => ⟨((e i).val : ℤ),mem_image_of_mem _ (e i).property⟩
  have cast (i : Fin m) : ((f (idx i)).toNat : ℤ) = f (idx i) :=
    Int.toNat_of_nonneg (by have := (hf (idx i)).1;omega)
  refine ⟨fun i => (e i).val,fun i => (f (idx i)).toNat,
    Subtype.val_injective.comp e.injective,?_,fun i => (e i).property,?_,?_⟩
  · intro i j h
    change (f (idx i)).toNat = (f (idx j)).toNat at h
    have equal : f (idx i) = f (idx j) := by rw [← cast i,← cast j,h]
    have t : ((e i).val : ℤ) = ((e j).val : ℤ) := congrArg Subtype.val (inj equal)
    exact e.injective (Subtype.ext (by exact_mod_cast t))
  · intro i
    obtain ⟨lo,hi,_⟩ := hf (idx i)
    have a : (k : ℝ)+1 ≤ (f (idx i) : ℝ) := by exact_mod_cast (show k+1 ≤ f (idx i) by omega)
    have b : (f (idx i) : ℝ) < (k : ℝ)+3*(N : ℝ) := by exact_mod_cast hi
    have c : ((f (idx i)).toNat : ℝ) = (f (idx i) : ℝ) := by exact_mod_cast cast i
    change x < ((f (idx i)).toNat : ℝ) ∧ ((f (idx i)).toNat : ℝ) < x+3*(N : ℝ)
    rw [c]
    exact ⟨ku.trans_le a,b.trans_le (by linarith)⟩
  intro i
  have d : ((e i).val : ℤ) ∣ ((f (idx i)).toNat : ℤ) := by rw [cast];exact (hf (idx i)).2.2
  exact_mod_cast d

-- The size argument from Erdos650Dilation.good_le on the CRT definitions.
private theorem bound {m r : ℕ} (h : Good m r) : r ≤ m := by
  obtain ⟨a,_,ha,_,ham,_⟩ := h m (Icc 1 m) (fun _ hh => hh) (by simp) 1 (by norm_num)
  have sub : univ.image a ⊆ Icc 1 m := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ham i
  have c := card_le_card sub
  rw [card_image_of_injective _ ha,card_univ,Fintype.card_fin] at c
  simpa using c

theorem first_failure_of_coverage (cov : Coverage) :
    IsLeast {m : ℕ | f3 m < m} 17 := by
  refine ⟨f3_seventeen_lt,?_⟩
  intro m hm
  by_contra! small
  have l : m ≤ f3 m := le_csSup (s := {r : ℕ | Good m r})
    ⟨m,fun _ h => bound h⟩ (good_of_coverage cov (by omega))
  exact (not_lt.mpr l) hm

end PacketRanks
#print axioms PacketRanks.good_of_coverage
#print axioms PacketRanks.first_failure_of_coverage

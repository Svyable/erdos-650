import HallGraph
import GadgetUpward650
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Transfer to the precise real-origin definition and the merged CRT obstruction. -/
set_option autoImplicit false
namespace ThreeEdge
open Erdos650Three Finset

private theorem good_le {m r : ℕ} (h : Good m r) : r ≤ m := by
  obtain ⟨a, _, ha, _, ham, _, _⟩ :=
    h m (Finset.Icc 1 m) (fun _ hh => hh) (by simp) 1 (by norm_num)
  have hsub : Finset.univ.image a ⊆ Finset.Icc 1 m := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact ham i
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ ha, card_univ, Fintype.card_fin] at hcard
  simpa using hcard

theorem good_of_coverage {r m : ℕ} (cover : Coverage r) (hm : r ≤ m) : Good m r := by
  classical
  intro N A hA card x hx
  obtain ⟨B,sub,sz⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card B = r by simp [sz])).symm
  let a (i : Fin r) := (e i).val
  have mem (i) : a i ∈ A := sub (e i).property
  have inj : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have ai : Function.Injective (fun i => (a i : ℤ)) := by
    intro i j h
    exact inj (by exact_mod_cast h)
  have bound (i) : 0 < (a i : ℤ) ∧ (a i : ℤ) ≤ (N : ℤ) := by
    have := mem_Icc.mp (hA (mem i))
    omega
  obtain ⟨f,hf,win⟩ := hall (V := Fin r) cover (by simp) ai bound ⌊x⌋
  have fl := Int.floor_le x
  have fr := Int.lt_floor_add_one x
  have fp (i) : 0 ≤ f i := by
    have h : (⌊x⌋ : ℝ) + 1 ≤ (f i : ℝ) := by exact_mod_cast (show ⌊x⌋ + 1 ≤ f i by have := (win i).1; omega)
    have t : (0 : ℝ) ≤ f i := by linarith
    exact_mod_cast t
  have back (i) : ((f i).toNat : ℤ) = f i := Int.toNat_of_nonneg (fp i)
  refine ⟨a,fun i => (f i).toNat,inj,?_,mem,?_,?_⟩
  · intro i j h
    apply hf
    change (f i).toNat = (f j).toNat at h
    rw [← back i, ← back j, h]
  · intro i
    have l : (⌊x⌋ : ℝ) + 1 ≤ (f i : ℝ) := by exact_mod_cast (show ⌊x⌋ + 1 ≤ f i by have := (win i).1; omega)
    have u : (f i : ℝ) < (⌊x⌋ : ℝ) + 3 * (N : ℝ) := by exact_mod_cast (win i).2.1
    have v : ((f i).toNat : ℝ) = (f i : ℝ) := by exact_mod_cast back i
    change ((f i).toNat : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))
    rw [v]
    exact Set.mem_Ioo.mpr ⟨fr.trans_le l,by linarith⟩
  · intro i
    have d : (a i : ℤ) ∣ ((f i).toNat : ℤ) := by rw [back]; exact (win i).2.2
    exact_mod_cast d

theorem lower {r m : ℕ} (cover : Coverage r) (hm : r ≤ m) : r ≤ f3 m :=
  le_csSup (s := {t : ℕ | Good m t}) ⟨m,fun _ h => good_le h⟩ (good_of_coverage cover hm)

theorem apex (cover : Coverage 16) :
    IsLeast {m : ℕ | f3 m < m} 17 ∧ f3 17 = 16 ∧
    ∀ m, f3 m < m ↔ 17 ≤ m := by
  have iff' (m : ℕ) : f3 m < m ↔ 17 ≤ m := by
    refine ⟨fun bad => ?_, f3_lt_of_ge_seventeen m⟩
    by_contra! lt
    have c : Coverage m := fun n hn => cover n (by omega)
    exact bad.not_ge (lower c le_rfl)
  exact ⟨⟨f3_seventeen_lt,fun m h => (iff' m).mp h⟩,
    le_antisymm f3_seventeen_le_sixteen (lower cover (by decide)),iff'⟩

end ThreeEdge
#print axioms ThreeEdge.good_of_coverage
#print axioms ThreeEdge.apex

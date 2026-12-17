import PacketWindow
import GadgetUpward650
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/- Floor transport and CRT composition adapted from Svyable/erdos-650 #76,
   34dbcd885c7530ee1f7f1d135c9c96c191055353. Only the three-shape
   coverage premise from this branch is used. -/
set_option autoImplicit false
namespace PacketRanks
open Erdos650Three Finset

/-- The real open window contains the integer open window at its floor. -/
theorem full (hc : Coverage16) (m : ℕ) (hm : m ≤ 16) : Good m m := by
  classical
  intro N A sub size x hx
  let D := A.image (fun a : ℕ => (a : ℤ))
  have bound (a : ℤ) (ha : a ∈ D) : 0 < a ∧ a ≤ (N : ℤ) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_⟩ := mem_Icc.mp (sub hb)
    omega
  obtain ⟨f,inj,hf⟩ := matching_sixteen hc ⌊x⌋ N D
    (card_image_le.trans (size.le.trans hm)) bound
  let e : Fin m ≃ A :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,size])).symm
  let g : Fin m → D := fun i => ⟨(e i).val,mem_image_of_mem _ (e i).property⟩
  have pos (i : Fin m) : 0 ≤ f (g i) :=
    (Int.floor_nonneg.mpr (by linarith : 0 ≤ x)).trans (hf (g i)).1.le
  have back (i : Fin m) : ((f (g i)).toNat : ℤ) = f (g i) := Int.toNat_of_nonneg (pos i)
  refine ⟨fun i => (e i).val,fun i => (f (g i)).toNat,
    fun i j h => e.injective (Subtype.ext h),?_,fun i => (e i).property,?_,?_⟩
  · intro i j h
    change (f (g i)).toNat = (f (g j)).toNat at h
    have eq := inj (show f (g i) = f (g j) by rw [← back i,← back j,h])
    have t : ((e i).val : ℤ) = ((e j).val : ℤ) := congrArg Subtype.val eq
    exact e.injective (Subtype.ext (Int.ofNat_inj.mp t))
  · intro i
    obtain ⟨l,r,_⟩ := hf (g i)
    have lo : x < (f (g i) : ℝ) := Int.floor_lt.mp l
    have hi : (f (g i) : ℝ) < (⌊x⌋ : ℝ) + 3*(N : ℝ) := by exact_mod_cast r
    have eq : ((f (g i)).toNat : ℝ) = (f (g i) : ℝ) := by exact_mod_cast back i
    change ((f (g i)).toNat : ℝ) ∈ Set.Ioo x (x+3*(N : ℝ))
    rw [eq]
    exact ⟨lo,by linarith [Int.floor_le x]⟩
  · intro i
    have dvd : ((e i).val : ℤ) ∣ ((f (g i)).toNat : ℤ) := by
      rw [back]
      exact (hf (g i)).2.2
    exact_mod_cast dvd

private theorem cap {m r : ℕ} (h : Good m r) : r ≤ m := by
  obtain ⟨a,_,ha,_,ham,_,_⟩ :=
    h m (Finset.Icc 1 m) (fun _ hh => hh) (by simp) 1 (by norm_num)
  have hsub : Finset.univ.image a ⊆ Finset.Icc 1 m := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact ham i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin] at hcard
  simpa using hcard

theorem exact_small (hc : Coverage16) (m : ℕ) (hm : m ≤ 16) : f3 m = m := by
  have hit : m ∈ {r : ℕ | Good m r} := full hc m hm
  have ub : ∀ r ∈ {r : ℕ | Good m r}, r ≤ m := fun _ h => cap h
  exact le_antisymm (csSup_le ⟨m,hit⟩ ub) (le_csSup ⟨m,fun {_} h => cap h⟩ hit)

/-- Coverage16 remains a finite proof obligation. The upper direction is unconditional. -/
theorem threshold (hc : Coverage16) : IsLeast {m : ℕ | f3 m < m} 17 := by
  refine ⟨f3_lt_of_ge_seventeen 17 le_rfl,?_⟩
  intro m h
  change f3 m < m at h
  by_contra! t
  exact h.ne (exact_small hc m (by omega))

end PacketRanks
#print axioms PacketRanks.full
#print axioms PacketRanks.exact_small
#print axioms PacketRanks.threshold

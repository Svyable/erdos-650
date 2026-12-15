import PacketSearchCert
import PinnedDefinitions
import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false

namespace PacketRanks
open Finset Erdos650Three

/-- The same open-window definition as the existing dilation and obstruction packages.
No passage from a real lower endpoint to the floor licenses either endpoint. -/
theorem good_of_coverage (h : Coverage) (m : ℕ) (hm : m ≤ 16) : Good m m := by
  intro N A hA hcard x hx
  let k := ⌊x⌋
  let D : Finset ℤ := A.image (fun a : ℕ => (a : ℤ))
  have imageInj : Function.Injective (fun a : ℕ => (a : ℤ)) := by
    intro a b hab
    change (a : ℤ) = (b : ℤ) at hab
    exact_mod_cast hab
  have dcard : D.card = m := (card_image_of_injective _ imageInj).trans hcard
  have dbound : ∀ a ∈ D, 0 < a ∧ a ≤ (N : ℤ) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    have he := mem_Icc.mp (hA hb)
    exact ⟨by exact_mod_cast he.1, by exact_mod_cast he.2⟩
  obtain ⟨f,fi,hf⟩ := matching_of_coverage h k (N : ℤ) D (dcard ▸ hm) dbound
  let e : Fin m ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hcard])).symm
  let b (i : Fin m) : D := ⟨(e i).val, mem_image.mpr ⟨(e i).val,(e i).property,rfl⟩⟩
  have binj : Function.Injective b := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact imageInj (congrArg Subtype.val hij)
  have kpos : 0 ≤ k := by
    dsimp [k]
    exact Int.le_floor.mpr (by simp; linarith)
  have fpos (i : Fin m) : 0 ≤ f (b i) := kpos.trans (hf (b i)).1.le
  have fcast (i : Fin m) : (Int.toNat (f (b i)) : ℤ) = f (b i) := Int.toNat_of_nonneg (fpos i)
  refine ⟨fun i => (e i).val, fun i => (f (b i)).toNat,
    fun i j hi => e.injective (Subtype.ext hi), ?_, fun i => (e i).property, ?_, ?_⟩
  · intro i j eq
    apply binj
    apply fi
    change (f (b i)).toNat = (f (b j)).toNat at eq
    rw [← fcast i, ← fcast j, eq]
  · intro i
    obtain ⟨lo,hi,_⟩ := hf (b i)
    have above : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    have below : (k : ℝ) ≤ x := Int.floor_le x
    have alo : (k : ℝ) + 1 ≤ ((f (b i)) : ℝ) := by
      exact_mod_cast (show k+1 ≤ f (b i) by omega)
    have ahi : ((f (b i)) : ℝ) < (k : ℝ) + 3*(N : ℝ) := by exact_mod_cast hi
    have cf : ((f (b i)).toNat : ℝ) = ((f (b i)) : ℝ) := by exact_mod_cast (fcast i)
    rw [Set.mem_Ioo, cf]
    exact ⟨lt_of_lt_of_le above alo, by linarith⟩
  · intro i
    have hdiv := (hf (b i)).2.2
    rw [← fcast i] at hdiv
    change ((e i).val : ℤ) ∣ ((f (b i)).toNat : ℤ) at hdiv
    exact_mod_cast hdiv

private theorem good_zero (m : ℕ) : Good m 0 := by
  intro N A _ _ x _
  exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

private theorem good_le {m r : ℕ} (h : Good m r) : r ≤ m := by
  obtain ⟨a, _b, ha, _hb, ham, _hwin, _hdvd⟩ :=
    h m (Finset.Icc 1 m) (fun _ hh => hh) (by simp) 1 (by norm_num)
  have hsub : Finset.univ.image a ⊆ Finset.Icc 1 m := by
    intro v hv
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hv
    exact ham i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin] at hcard
  simpa using hcard

private theorem f3_le (m : ℕ) : Erdos650Three.f3 m ≤ m := by
  unfold Erdos650Three.f3
  exact csSup_le ⟨0, good_zero m⟩ (fun _r hr => good_le hr)

theorem f3_eq_of_coverage (h : Coverage) (m : ℕ) (hm : m ≤ 16) : f3 m = m := by
  apply le_antisymm (f3_le m)
  exact le_csSup ⟨m, fun _ hr => good_le hr⟩ (good_of_coverage h m hm)

/-- Assemble a finite coverage proof with the separately certified seventeen-label witness. -/
theorem first_failure_of_coverage (h : Coverage) (upper : f3 17 < 17) : IsLeast {m : ℕ | f3 m < m} 17 := by
  refine ⟨upper, ?_⟩
  intro m hm
  by_contra! hs
  have hEq := f3_eq_of_coverage h m (by omega)
  change f3 m < m at hm
  omega

end PacketRanks

#print axioms PacketRanks.good_of_coverage
#print axioms PacketRanks.f3_eq_of_coverage

#print axioms PacketRanks.first_failure_of_coverage

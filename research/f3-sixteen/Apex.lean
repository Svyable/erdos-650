import Reduction
import Cut
import FinalGadgets
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
namespace PacketRanks.Sixteen
open Finset Erdos650Three

theorem good_of_coverage (h : Coverage) {m : ℕ} (hm : m ≤ 16) : Good m m := by
  classical
  intro N A sub size x hx
  let k := ⌊x⌋₊
  let D := A.image (fun a : ℕ => (a : ℤ))
  have card : D.card = m := by
    unfold D
    rw [card_image_of_injective _ (show Function.Injective (fun a : ℕ => (a : ℤ)) from Int.ofNat_injective),size]
  have bounds : ∀ a ∈ D, 0 < a ∧ a ≤ (N : ℤ) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have := mem_Icc.mp (sub hb)
    omega
  obtain ⟨f,inj,win⟩ := matching_of_coverage h k N D (by omega) bounds
  let e : Fin m ≃ (↑A : Set ℕ) := (Fintype.equivFinOfCardEq (by simp [size])).symm
  let j : Fin m → D := fun i => ⟨((e i).val : ℤ),mem_image_of_mem _ (e i).property⟩
  have ji : Function.Injective j := by
    intro i l eq
    have t : ((e i).val : ℤ) = (e l).val := congrArg Subtype.val eq
    exact e.injective (Subtype.ext (by exact_mod_cast t))
  let b := fun i => (f (j i)).toNat
  have cast (i) : (b i : ℤ) = f (j i) := Int.toNat_of_nonneg (by have := (win (j i)).1; omega)
  refine ⟨fun i => (e i).val,b,Subtype.val_injective.comp e.injective,?_,fun i => (e i).property,?_,?_⟩
  · intro i l eq
    exact ji (inj (by rw [←cast i,←cast l,eq]))
  · intro i
    have hk : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
    have lt : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
    obtain ⟨lo,hi,_⟩ := win (j i)
    rw [←cast i] at lo hi
    have hl : k+1 ≤ b i := by omega
    have hu : b i < k+3*N := by omega
    have l : ((k+1 : ℕ) : ℝ) ≤ b i := by exact_mod_cast hl
    have u : (b i : ℝ) < ((k+3*N : ℕ) : ℝ) := by exact_mod_cast hu
    push_cast at l u
    exact ⟨lt.trans_le l,by linarith⟩
  · intro i
    have t : ((e i).val : ℤ) ∣ f (j i) := (win (j i)).2.2
    rw [←cast i] at t
    exact_mod_cast t

theorem good_le {m r : ℕ} (h : Good m r) : r ≤ m := by
  obtain ⟨a, _b, ha, _hb, ham, _hwin, _hdvd⟩ :=
    h m (Finset.Icc 1 m) (fun _ hh => hh) (by simp) 1 (by norm_num)
  have hsub : Finset.univ.image a ⊆ Finset.Icc 1 m := by
    intro v hv
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hv
    exact ham i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin] at hcard
  simpa using hcard

theorem first_failure_of_coverage (h : Coverage) :
    IsLeast {m : ℕ | f3 m < m} 17 := by
  refine ⟨f3_seventeen_lt,?_⟩
  intro m hm
  change f3 m < m at hm
  by_contra! bad
  have full : m ≤ f3 m := le_csSup
    (show BddAbove {r : ℕ | Good m r} from ⟨m,fun _ hr => good_le hr⟩)
    (show m ∈ {r : ℕ | Good m r} from good_of_coverage h (by omega))
  omega

/-- Finite certificate target with an extra metric cut rule.
This is a sufficient criterion. Its truth remains to be tested. -/
def CutCoverage : Prop :=
  ∀ n L H : ℕ, n ≤ 15 → 0 < L → L < H → H < n →
    ∀ (s : Bool) (S : Family), Search n L H s (if s then n else n+1) S →
      Candidate n L H s S → Dominance S → AnchorCut L H s S → Clash n S

theorem first_failure_of_cuts (h : CutCoverage) :
    IsLeast {m : ℕ | f3 m < m} 17 := by
  apply first_failure_of_coverage
  intro n L H hn lp lh hr s S x layout
  exact layout.survives.2 (h n L H hn lp lh hr s S layout.survives.1
    layout.model.candidate layout.model.dominance layout.model.anchorCut)

end PacketRanks.Sixteen
#print axioms PacketRanks.Sixteen.first_failure_of_cuts
#print axioms PacketRanks.Sixteen.good_of_coverage
#print axioms PacketRanks.Sixteen.first_failure_of_coverage

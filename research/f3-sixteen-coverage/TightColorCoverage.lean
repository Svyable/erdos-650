/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import CertificateTrees

set_option autoImplicit false

namespace PacketSixteen
open Finset

/-- If there are at most as many colors as rows still needed, every color
must be used unless the candidate already clashes. -/
theorem Search.hits_tight_color {n L H T c : ℕ} {s : Bool} {S P U : Family}
    (search : Search n L H s T S)
    (hp : P ⊆ S) (hu : S \ P ⊆ U)
    (col : Block → Fin c) (j : Fin c)
    (separate : ∀ a ∈ U, ∀ b ∈ U, Edge a b → col a = col b →
      Clash n (insert a (insert b P)))
    (tight : P.card + c ≤ T) (good : ¬ Clash n S) :
    ∃ b ∈ S \ P, col b = j := by
  have inj : Set.InjOn col (S \ P : Family) := by
    intro a ha b hb eq
    by_contra ne
    change a ∈ S \ P at ha
    change b ∈ S \ P at hb
    have sa := (mem_sdiff.mp ha).1
    have sb := (mem_sdiff.mp hb).1
    exact good ((separate a (hu ha) b (hu hb) (search.edge sa sb ne) eq).mono
      (insert_subset sa (insert_subset sb hp)))
  have hs := card_sdiff_add_card_eq_card hp
  have hcS := search.count
  have allColors : (S \ P).image col = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_fin, card_image_of_injOn inj]
    omega
  exact mem_image.mp (by rw [allColors]; exact mem_univ j)

/-- Branch over only one chosen color class. For each possible row in it,
a child certificate may discard incompatible rows and additional proved
clashes. There is no branch omitting the whole color class. -/
theorem Search.tight_color_sound {n L H T c : ℕ} {s : Bool} {S P U : Family}
    (search : Search n L H s T S)
    (hp : P ⊆ S) (hu : S \ P ⊆ U)
    (col : Block → Fin c) (j : Fin c)
    (separate : ∀ a ∈ U, ∀ b ∈ U, Edge a b → col a = col b →
      Clash n (insert a (insert b P)))
    (tight : P.card + c ≤ T)
    (children : ∀ b ∈ U, col b = j → ∃ V : Family,
      (∀ a ∈ U.erase b, Edge a b → a ∉ V → Clash n (insert a (insert b P))) ∧
      (insert b P ⊆ S → S \ insert b P ⊆ V → Clash n S)) :
    Clash n S := by
  by_contra good
  obtain ⟨b, hb, color⟩ := search.hits_tight_color hp hu col j separate tight good
  have sb := (mem_sdiff.mp hb).1
  obtain ⟨V, cut, tree⟩ := children b (hu hb) color
  apply good
  apply tree (insert_subset sb hp)
  intro a ha
  obtain ⟨sa, notInsert⟩ := mem_sdiff.mp ha
  have ne : a ≠ b := fun e => notInsert (e ▸ mem_insert_self b P)
  have na : a ∉ P := fun h => notInsert (mem_insert_of_mem h)
  have au := hu (mem_sdiff.mpr ⟨sa, na⟩)
  by_contra miss
  exact good ((cut a (mem_erase.mpr ⟨ne, au⟩) (search.edge sa sb ne) miss).mono
    (insert_subset sa (insert_subset sb hp)))

/-- A coverage tree can mix existing checked subtrees and tight-color pivots. -/
inductive TightRefute (n T : ℕ) : Family → Family → Prop where
  | ordinary {P U : Family} : Refute n T P U → TightRefute n T P U
  | tight {P U : Family} {c : ℕ} (col : Block → Fin c) (j : Fin c)
      (V : Block → Family)
      (separate : ∀ a ∈ U, ∀ b ∈ U, Edge a b → col a = col b →
        Clash n (insert a (insert b P)))
      (budget : P.card + c ≤ T)
      (cuts : ∀ b ∈ U, col b = j → ∀ a ∈ U.erase b, Edge a b → a ∉ V b →
        Clash n (insert a (insert b P)))
      (children : ∀ b ∈ U, col b = j → TightRefute n T (insert b P) (V b)) :
      TightRefute n T P U

theorem TightRefute.sound {n T L H : ℕ} {s : Bool} {P U S : Family}
    (cert : TightRefute n T P U) (search : Search n L H s T S)
    (hp : P ⊆ S) (hu : S \ P ⊆ U) : Clash n S := by
  induction cert with
  | ordinary t => exact t.sound search hp hu
  | tight col j V sep budget cuts _ ih =>
    exact search.tight_color_sound hp hu col j sep budget
      (fun b hb ec => ⟨V b, cuts b hb ec, ih b hb ec⟩)

/-- This forest has the same root obligations as the original forest. -/
def TightForest : Prop :=
  ∀ n L H : ℕ, n ≤ 15 → 0 < L → L < H → H < n →
    ∀ s : Bool, let T := if s then n else n+1
    T ≤ L * (H-L-(if s then 1 else 0)) → T ≤ (H-L)*(n-H) →
    ∃ U : Family, (∀ b, Shape n L H s b → b ∈ U) ∧ TightRefute n T ∅ U

theorem tight_forest_coverage (trees : TightForest) : Coverage := by
  intro n L H hn l m r s S h
  obtain ⟨U,pool,tree⟩ := trees n L H hn l m r s h.cellCaps.1 h.cellCaps.2
  apply tree.sound h (empty_subset _)
  intro b hb
  exact pool b (h.shape b (mem_sdiff.mp hb).1)

theorem first_failure_of_tight_forest (trees : TightForest) :
    IsLeast {m : ℕ | Erdos650Three.f3 m < m} 17 :=
  SixteenApex.first_failure_of_coverage (tight_forest_coverage trees)

end PacketSixteen

#print axioms PacketSixteen.Search.hits_tight_color
#print axioms PacketSixteen.Search.tight_color_sound
#print axioms PacketSixteen.tight_forest_coverage

#print axioms PacketSixteen.first_failure_of_tight_forest

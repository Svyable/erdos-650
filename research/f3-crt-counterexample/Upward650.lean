import PinnedDefinitions
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos650Three

theorem f3_le_of_partial_mark_cover {m B N X : ℕ} {A S : Finset ℕ} {C : Finset ℤ}
    (hA : A ⊆ Finset.Icc 1 N) (hm : A.card = m) (hSA : S ⊆ A)
    (hX : 1 ≤ X) (hC : C.card ≤ B)
    (cover : ∀ a ∈ S, ∀ b : ℕ, X < b → b < X + 3*N → a ∣ b → (b : ℤ) ∈ C) :
    f3 m ≤ m-S.card+B := by
  classical
  unfold f3
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro N' A' hA' hm' x hx
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro i; exact Fin.elim0 i
  · intro r hr
    obtain ⟨a,b,ha,hb,haA,hw,hd⟩ := hr N A hA hm (X : ℝ) (by exact_mod_cast hX)
    let I := Finset.univ.filter (fun i : Fin r => a i ∈ S)
    let J := Finset.univ \ I
    have hI : I.card ≤ B := by
      have hc : I.image (fun i => (b i : ℤ)) ⊆ C := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        have hai : a i ∈ S := (Finset.mem_filter.mp hi).2
        exact cover (a i) hai (b i)
          (by exact_mod_cast (hw i).1) (by exact_mod_cast (hw i).2) (hd i)
      have hcard := (Finset.card_le_card hc).trans hC
      rw [Finset.card_image_of_injective] at hcard
      · exact hcard
      · intro i j h
        apply hb
        change (b i : ℤ) = (b j : ℤ) at h
        exact_mod_cast h
    have hJ : J.card ≤ m-S.card := by
      have hs : J.image a ⊆ A \ S := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_sdiff.mpr ⟨haA i, fun hs =>
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)⟩
      have hc := Finset.card_le_card hs
      rwa [Finset.card_image_of_injective _ ha, Finset.card_sdiff_of_subset hSA, hm] at hc
    have hJsum : J.card + I.card = r := by
      dsimp [J]
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    omega

/-- Dilate an actual integer-endpoint witness, then fill the new label universe.
The original discrepancy persists at every larger size. -/
theorem f3_le_of_dilated_mark_cover {N X m B : ℕ} {S : Finset ℕ} {C : Finset ℤ}
    (hN : 1 ≤ N) (hS : S ⊆ Finset.Icc 1 N) (hm : S.card ≤ m)
    (hX : 1 ≤ X) (hC : C.card ≤ B)
    (cover : ∀ a ∈ S, ∀ b : ℕ, X < b → b < X+3*N → a ∣ b → (b : ℤ) ∈ C) :
    f3 m ≤ m-S.card+B := by
  let d := m+1
  have hd : 0 < d := by omega
  let T := S.image (d*·)
  let D := C.image (fun b : ℤ => (d:ℤ)*b)
  have hcard : T.card = S.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h)
  have hT : T ⊆ Finset.Icc 1 (d*N) := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha0,haN⟩ := Finset.mem_Icc.mp (hS ha)
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hd ha0,Nat.mul_le_mul_left d haN⟩
  have hm' : m ≤ (Finset.Icc 1 (d*N)).card := by
    have hN' := Nat.mul_le_mul_left d hN
    simpa using (show m ≤ d*N by omega)
  obtain ⟨A,hTA,hA,hmA⟩ := Finset.exists_subsuperset_card_eq hT (by rwa [hcard]) hm'
  have hDX : 1 ≤ d*X := Nat.mul_pos hd hX
  have hD : D.card ≤ B := Finset.card_image_le.trans hC
  rw [← hcard]
  refine f3_le_of_partial_mark_cover hA hmA hTA hDX hD ?_
  intro t ht b hl hu hdiv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨k,rfl⟩ := hdiv
  rw [Nat.mul_assoc] at hl hu
  have heq : d*X + 3*(d*N) = d*(X+3*N) := by ring
  rw [heq] at hu
  have hlo : X < a*k := Nat.lt_of_mul_lt_mul_left hl
  have hup : a*k < X+3*N := Nat.lt_of_mul_lt_mul_left hu
  refine Finset.mem_image.mpr ⟨(a*k : ℕ), cover a ha _ hlo hup (dvd_mul_right _ _), ?_⟩
  push_cast
  ring

theorem f3_lt_of_dilated_mark_cover {N X m : ℕ} {S : Finset ℕ} {C : Finset ℤ}
    (hN : 1 ≤ N) (hS : S ⊆ Finset.Icc 1 N) (hm : S.card ≤ m) (hX : 1 ≤ X)
    (hC : C.card < S.card)
    (cover : ∀ a ∈ S, ∀ b : ℕ, X < b → b < X+3*N → a ∣ b → (b : ℤ) ∈ C) :
    f3 m < m := by
  have h := f3_le_of_dilated_mark_cover hN hS hm hX (le_refl C.card) cover
  omega

#print axioms f3_le_of_partial_mark_cover
#print axioms f3_le_of_dilated_mark_cover
#print axioms f3_lt_of_dilated_mark_cover
end Erdos650Three

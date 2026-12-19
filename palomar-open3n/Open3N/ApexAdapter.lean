module

public import Open3N.PinnedDefinitions
public import Open3N.ThreePools
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option warningAsError true

namespace Erdos650Three

theorem f3_le_of_mark_cover {m B N X : ℕ} {A : Finset ℕ} {C : Finset ℤ}
    (hA : A ⊆ Finset.Icc 1 N) (hm : A.card = m) (hX : 1 ≤ X)
    (hC : C.card ≤ B)
    (cover : ∀ a ∈ A, ∀ b : ℕ, X < b → b < X + 3 * N → a ∣ b → (b : ℤ) ∈ C) :
    f3 m ≤ B := by
  classical
  unfold f3
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro N' A' hA' hm' x hx
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro i; exact Fin.elim0 i
  · intro r hr
    have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    obtain ⟨a, b, _, hb, ha, hw, hd⟩ := hr N A hA hm (X : ℝ) hXr
    let b' : Fin r → C := fun i => ⟨(b i : ℤ), cover (a i) (ha i) (b i)
      (by exact_mod_cast (hw i).1) (by exact_mod_cast (hw i).2) (hd i)⟩
    have hinj : Function.Injective b' := by
      intro i j h
      apply hb
      have hz : (b i : ℤ) = (b j : ℤ) := congrArg Subtype.val h
      exact_mod_cast hz
    have := Fintype.card_le_of_injective b' hinj
    have hrr : r ≤ C.card := by simpa using this
    exact hrr.trans hC

end Erdos650Three

namespace Erdos650Three

theorem f3_le_of_crt_menus
    (M Q X B : ℕ) (D U V W : Finset ℕ)
    (hQ : 0 < Q) (hM : 189 * Q < M) (hX : M < X)
    (hcard : U.card + V.card + W.card ≤ B)
    (hD : ∀ d ∈ D, d ≤ 63)
    (hmenu : ∀ d ∈ D, ∃ u ∈ U, ∃ v ∈ V,
       u ≤ 42 ∧ v ≤ 21 ∧ d = u + v ∧ u + 2*v ∈ W ∧
       (M : ℤ) + (Q : ℤ)*(u+v) ∣ (X : ℤ) - (Q : ℤ)*u) :
    f3 D.card ≤ B := by
  let N := M + 63*Q
  let A := D.image (fun d => M+Q*d)
  let P := U.image (fun u : ℕ => (X : ℤ) - (Q : ℤ)*u)
  let S := V.image (fun v : ℕ => (X : ℤ) + M + (Q : ℤ)*v)
  let T := W.image (fun w : ℕ => (X : ℤ) + 2*M + (Q : ℤ)*w)
  have hA : A ⊆ Finset.Icc 1 N := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    have hdl : d ≤ 63 := hD d hd
    have hm1 : 1 ≤ M := by omega
    rw [Finset.mem_Icc]
    constructor
    · omega
    · unfold N
      simpa [Nat.mul_comm] using Nat.add_le_add_left (Nat.mul_le_mul_left Q hdl) M
  have hAc : A.card = D.card := by
    unfold A
    apply Finset.card_image_of_injective
    intro d d' hd
    exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel hd)
  have hp : P.card ≤ U.card := Finset.card_image_le
  have hs : S.card ≤ V.card := Finset.card_image_le
  have ht : T.card ≤ W.card := Finset.card_image_le
  have hc : (P ∪ S ∪ T).card ≤ B := by
    have hl := Finset.card_union_le P S
    have hr := Finset.card_union_le (P ∪ S) T
    omega
  refine f3_le_of_mark_cover (X := X-M) hA hAc (by omega) hc ?_
  intro a ha b hbl hbr hdvd
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨u, hu, v, hv, hu42, hv21, rfl, hw, hbase⟩ := hmenu d hd
  have hstart : ((X-M : ℕ) : ℤ) = (X : ℤ)-M := Nat.cast_sub hX.le
  have hlo : (X : ℤ)-M < (b : ℤ) := by
    rw [← hstart]
    exact_mod_cast hbl
  have hhi : (b : ℤ) < (X : ℤ)-M + 3*((M : ℤ)+63*Q) := by
    rw [← hstart]
    exact_mod_cast hbr
  have hdiv : (M : ℤ) + (Q : ℤ)*(u+v) ∣ (b : ℤ) := by exact_mod_cast hdvd
  have hm0 : (189 : ℤ) * Q < M := by exact_mod_cast hM
  have hq0 : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hU : 0 ≤ (u : ℤ) ∧ (u : ℤ) ≤ 42 := ⟨by positivity, by exact_mod_cast hu42⟩
  have hV : 0 ≤ (v : ℤ) ∧ (v : ℤ) ≤ 21 := ⟨by positivity, by exact_mod_cast hv21⟩
  rcases (Erdos650ThreePools.exact_three_pools hq0 hm0 hU hV hbase).mp ⟨hlo,hhi,hdiv⟩
    with h | h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,hu,h.symm⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,hv,h.symm⟩))
  · have h' : (X : ℤ) + 2*M + (Q : ℤ)*(↑(u + 2*v) : ℤ) = (b : ℤ) := by
      push_cast
      exact h.symm
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u + 2*v,hw,h'⟩)

end Erdos650Three

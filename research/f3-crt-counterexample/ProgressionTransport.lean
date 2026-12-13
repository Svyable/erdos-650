import ApexAdapter
import BoundedCRT
import ScaledPools
import Mathlib.Data.Int.ModEq

namespace Erdos650Three
open Finset

/-- Unconditional transport of arbitrary finite progressions with prescribed
distinct differences into a genuine open 3N multiples window. -/
theorem f3_le_of_progression_cover (D A : Finset ℕ) (p : ℕ → ℕ)
    (cover : ∀ d ∈ D, p d ∈ A ∧ p d + d ∈ A ∧ p d + 2*d ∈ A) :
    f3 D.card ≤ 3 * A.card := by
  classical
  let L := D.sup id + 1
  let P := A.sup id
  let Q := L.factorial
  let B := Q * (3*L+1)
  let M := Q * (3*L+P+2) + 1
  let N := M + L*Q
  have hL : 0 < L := by dsimp [L]; omega
  have hQ : 0 < Q := Nat.factorial_pos _
  have hD : ∀ d ∈ D, d ≤ L := by
    intro d hd
    exact (Finset.le_sup (f := id) hd).trans (Nat.le_succ _)
  have hp : ∀ d ∈ D, p d ≤ P := fun d hd => Finset.le_sup (f := id) (cover d hd).1
  obtain ⟨X, hX, hcrt⟩ :=
    Erdos650General.crt_beyond L (3*L+P+2) (B+Q*P) D (fun d => Q*(P-p d)) hD
  let Y : ℤ := (X : ℤ) - (Q : ℤ)*P
  let U := A.image (fun z : ℕ => Y + (Q:ℤ)*z)
  let V := A.image (fun z : ℕ => Y + (M:ℤ) + (Q:ℤ)*z)
  let W := A.image (fun z : ℕ => Y + 2*(M:ℤ) + (Q:ℤ)*z)
  let labels := D.image (fun d => M+Q*d)
  have hcards : (U ∪ V ∪ W).card ≤ 3*A.card := by
    have hU : U.card ≤ A.card := Finset.card_image_le
    have hV : V.card ≤ A.card := Finset.card_image_le
    have hW : W.card ≤ A.card := Finset.card_image_le
    have h₁ := Finset.card_union_le U V
    have h₂ := Finset.card_union_le (U ∪ V) W
    omega
  have hlabels : labels ⊆ Finset.Icc 1 N := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_Icc]
    refine ⟨by dsimp [M]; omega, ?_⟩
    dsimp [N]
    simpa [Nat.mul_comm] using Nat.add_le_add_left (Nat.mul_le_mul_left Q (hD d hd)) M
  have hlabelcard : labels.card = D.card := by
    apply Finset.card_image_of_injective
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel h)
  refine f3_le_of_mark_cover (X := X-(B+Q*P)) hlabels hlabelcard (by omega) hcards ?_
  intro a ha b hlo hhi hdvd
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
  have hxStart : ((X-(B+Q*P) : ℕ) : ℤ) = Y-(B:ℤ) := by
    rw [Nat.cast_sub hX.le]
    push_cast
    dsimp [Y]
    ring
  have hlo' : Y-(B:ℤ) < (b:ℤ) := by rw [← hxStart]; exact_mod_cast hlo
  have hhi' : (b:ℤ) < Y-(B:ℤ)+3*((M:ℤ)+(L:ℤ)*Q) := by
    rw [← hxStart]
    exact_mod_cast hhi
  have hdvd' : (M:ℤ)+(Q:ℤ)*d ∣ (b:ℤ) := by exact_mod_cast hdvd
  have hr := (Int.natCast_modEq_iff.mpr (hcrt d hd).symm).dvd
  have hbase : (M:ℤ)+(Q:ℤ)*d ∣ Y+(Q:ℤ)*p d := by
    change ((M+Q*d : ℕ):ℤ) ∣ (X:ℤ) - ((Q*(P-p d) : ℕ):ℤ) at hr
    rw [Nat.cast_mul, Nat.cast_sub (hp d hd)] at hr
    push_cast at hr
    convert hr using 1
    dsimp [Y]
    ring
  have hB' : (3:ℤ)*L*Q < B := by
    rw [show (B:ℤ) = (Q:ℤ)*(3*L+1) by simp [B]]
    nlinarith [show (0:ℤ) < Q by exact_mod_cast hQ]
  have hM' : (B:ℤ)+(Q:ℤ)*P < M := by
    rw [show (M:ℤ) = (Q:ℤ)*(3*L+P+2)+1 by simp [M],
        show (B:ℤ) = (Q:ℤ)*(3*L+1) by simp [B]]
    nlinarith [show (0:ℤ) < Q by exact_mod_cast hQ]
  have hq0 : (0:ℤ) < Q := by exact_mod_cast hQ
  have hl0 : (0:ℤ) < L := by exact_mod_cast hL
  have hpP : (p d:ℤ) ≤ P := by exact_mod_cast hp d hd
  have hdL : (d:ℤ) ≤ L := by exact_mod_cast hD d hd
  rcases (Erdos650ScaledPools.arbitrary_progression_open hq0 hl0 hB' hM'
      (by positivity) hpP (by positivity) hdL hbase).mp ⟨hlo',hhi',hdvd'⟩ with e|e|e
  · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨p d,(cover d hd).1,e.symm⟩))
  · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨p d+d,(cover d hd).2.1,?_⟩))
    push_cast
    exact e.symm
  · refine mem_union_right _ (mem_image.mpr ⟨p d+2*d,(cover d hd).2.2,?_⟩)
    push_cast
    exact e.symm

#print axioms f3_le_of_progression_cover
end Erdos650Three

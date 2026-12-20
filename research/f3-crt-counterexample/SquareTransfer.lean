import PowerEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A single square inequality sufficient to improve the exponent at every size. -/
set_option autoImplicit false
namespace Erdos650Three.Power
open Finset Real

private theorem posRank {m : ℕ} (hm : 0 < m) : 0 < f3 m := by
  obtain ⟨A,⟨D,p,hD,hp⟩,ha⟩ := K_hit m
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨hpos,h₀,h₁,_⟩ := hp d hd
  have h : 1 < A.card := one_lt_card.mpr ⟨_,h₀,_,h₁,by omega⟩
  have := kit_sub_one_le_f3 m
  omega

theorem matching {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hl : (1-t)/b < 1) (h : ∃ K, EnergyBound b t K)
    (m : ℕ) (hm : 0 < m) :
    ((2*m-1 : ℕ) : ℝ) ^ b ≤ (f3 m : ℝ) := by
  have hf : 0 < (f3 m : ℝ) := by exact_mod_cast posRank hm
  by_cases h1 : m = 1
  · subst m
    norm_num
    exact_mod_cast (show 1 ≤ f3 1 from posRank (by decide))
  have large : 2 ≤ m := by omega
  have hd : 1 < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2*m-1)
  have hp := projection_of_partition hb ((energy_iff hb ht hl).mp h)
  have hh := (projection_iff_signed_matching b).mp hp m large
  rw [le_div_iff₀ (log_pos hd),mul_comm] at hh
  have hp' := lt_trans zero_lt_one hd
  rw [← log_le_log_iff (rpow_pos_of_pos hp' _) hf,log_rpow hp',mul_comm]
  exact hh

def SquareBound (K : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (x y : J → ℤ),
    Function.Injective (fun i => x i-y i) →
    ∀ p : ℤ → ℝ, Budget p → (∀ i, 0 < p (x i)) → (∀ i, 0 < p (y i)) →
    ∑ z ∈ bins x y, (∑ i, if x i+y i = z then
      (p (x i)*p (y i)) ^ (33/50 : ℝ) else 0)^2 ≤ K

theorem square_iff (K : ℝ) : SquareBound K ↔ EnergyBound (50/91) (66/91) K := by
  have he {J : Type} [Fintype J] (x y : J → ℤ) (p : ℤ → ℝ)
      (hx : ∀ i, 0 < p (x i)) (hy : ∀ i, 0 < p (y i)) :
      (∑ z ∈ bins x y, (∑ i, if x i+y i = z then
        (p (x i)*p (y i)) ^ (33/50 : ℝ) else 0)^2) =
      ∑ z ∈ bins x y, power ((1-66/91)/(50/91)) (coeff x y (50/91) (66/91) p z) := by
    apply sum_congr rfl
    intro z hz
    have hp := positiveCoeff x y (50/91) (66/91) p hz
    unfold power
    rw [show ∀ l : ℝ, l / (1 - (1-66/91)/(50/91)) = l+l by intro; ring,
      exp_add,exp_log hp,← sq]
    congr 1
    unfold coeff
    apply sum_congr rfl
    intro i _
    split
    · unfold edge
      rw [rpow_def_of_pos (mul_pos (hx i) (hy i)),log_mul (hx i).ne' (hy i).ne']
      congr 1
      ring
    · rfl
  constructor
  · intro JBound J tJ nJ x y hi p hp hx hy
    rw [← he x y p hx hy]
    exact JBound x y hi p hp hx hy
  · intro JBound J tJ nJ x y hi p hp hx hy
    rw [he x y p hx hy]
    exact JBound x y hi p hp hx hy

theorem square_transfer (h : ∃ K, SquareBound K) :
    SquareBound 1 ∧ Constant3b.C3b ≤ 91/50 ∧ (550576:ℝ)/1002539 < 50/91 ∧
    ∀ m : ℕ, 0 < m → ∀ w : ℝ, 3 ≤ w →
      ((2*m-1 : ℕ) : ℝ) ^ (50/91 : ℝ) ≤ (widthRank w m : ℝ) := by
  have hb : (0:ℝ) < 50/91 := by norm_num
  have ht : (66/91:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hl : (1-66/91:ℝ)/(50/91) < 1 := by norm_num
  have hh : ∃ K, EnergyBound (50/91) (66/91) K := (exists_congr square_iff).mp h
  have hp : PartitionBound (50/91) (66/91) := (energy_iff hb ht hl).mp hh
  refine ⟨(square_iff 1).mpr (sharp hl hp),?_,by norm_num,?_⟩
  · apply (partition_iff_c3b (by norm_num : (0:ℝ) < 91/50)).mp
    rw [show (1:ℝ)/(91/50) = 50/91 by norm_num]
    exact ⟨_,ht,hp⟩
  · intro m hm w hw
    exact (matching hb ht hl hh m hm).trans (by exact_mod_cast f3_le_widthRank hw m)
end Erdos650Three.Power
#print axioms Erdos650Three.Power.matching
#print axioms Erdos650Three.Power.square_iff
#print axioms Erdos650Three.Power.square_transfer

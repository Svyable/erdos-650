import BoundedCRT
import Mathlib.Tactic

/-! Finite projection certificates for strict windows of real width. -/
set_option autoImplicit false
namespace Erdos650General
open Finset

def affineProjection (T : Finset ℕ) (p : ℕ → ℕ) (j : ℕ) : Finset ℤ :=
  T.image (fun d => (j : ℤ) * d - p d)

/-- Realize a finite kit of affine projections using one CRT solution.
No projection disjointness, or equality of the eligible marks and the cover,
is needed. -/
theorem affine_width_cover (T : Finset ℕ) (p : ℕ → ℕ) (c : ℕ) (w : ℝ)
    (hw : w < (c : ℝ) + 1) :
    ∃ (N x : ℕ) (A : Finset ℕ) (U : Finset ℤ),
      1 ≤ x ∧ A ⊆ Icc 1 N ∧ A.card = T.card ∧
      U.card ≤ ∑ j ∈ range c, (affineProjection T p j).card ∧
      ∀ a ∈ A, ∀ b : ℕ, x < b → (b : ℝ) < x + w*N → a ∣ b → (b : ℤ) ∈ U := by
  classical
  let L := T.sup id
  let P := T.sup p
  let Q := L.factorial
  let gap : ℝ := (c : ℝ) + 1 - w
  have hg : 0 < gap := sub_pos.mpr hw
  let H : ℝ := (Q : ℝ) * (P + w*L) + 1
  obtain ⟨C, hC⟩ := exists_nat_gt (max (P : ℝ) (H / gap))
  let M := Q*C+1
  let B := Q*C
  let N := M+Q*L
  have hQ : 0 < Q := Nat.factorial_pos _
  have hCM : C ≤ M := by
    have h := Nat.mul_le_mul_right C hQ
    change 1 * C ≤ Q * C at h
    rw [one_mul] at h
    exact h.trans (Nat.le_add_right _ _)
  have hbound : H < gap*(M : ℝ) := by
    have h1 := (div_lt_iff₀ hg).mp (lt_of_le_of_lt (le_max_right _ _) hC)
    have h2 : (C : ℝ) ≤ M := by exact_mod_cast hCM
    calc
      H < (C : ℝ) * gap := h1
      _ ≤ gap * M := by rw [mul_comm (C : ℝ)]; gcongr
  have hL (d : ℕ) (hd : d ∈ T) : d ≤ L := le_sup (f := id) hd
  have hP (d : ℕ) (hd : d ∈ T) : p d ≤ P := le_sup hd
  obtain ⟨X,hX,hcrt⟩ := crt_beyond L C B T (fun d => Q*p d) hL
  let A := T.image (fun d => M+Q*d)
  let Uj (j : ℕ) := (affineProjection T p j).image
    (fun z => (X : ℤ) + (j : ℤ)*M + Q*z)
  let U := (range c).biUnion Uj
  refine ⟨N,X-B,A,U,by omega,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨by dsimp [M]; omega, Nat.add_le_add_left
      (Nat.mul_le_mul_left Q (hL d hd)) M⟩
  · apply card_image_of_injective
    intro d e hh
    exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel hh)
  · exact card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  intro a ha b hlo hhi hb
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  have hbase := (Int.natCast_modEq_iff.mpr (hcrt d hd).symm).dvd
  change ((M+Q*d : ℕ):ℤ) ∣ (X:ℤ)-((Q*p d : ℕ):ℤ) at hbase
  have hb' : ((M+Q*d : ℕ):ℤ) ∣ (b:ℤ) := by exact_mod_cast hb
  obtain ⟨j,hj⟩ := dvd_sub hb' hbase
  push_cast at hj
  have hlo' : (X:ℤ) - B < (b:ℤ) := by
    have hh : ((X-B:ℕ):ℤ) < b := by exact_mod_cast hlo
    rwa [Nat.cast_sub hX.le] at hh
  rw [Nat.cast_sub hX.le] at hhi
  have hBM' : (B:ℤ) + 1 = M := by simp [B,M]
  have ha0 : 0 ≤ (M:ℤ)+Q*d := by positivity
  have hp0 : 0 ≤ (Q:ℤ)*p d := by positivity
  have hd0 : 0 ≤ (Q:ℤ)*d := by positivity
  have hj0 : 0 ≤ j := by
    by_contra! he
    have h := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) ha0
    nlinarith
  have hjc : j < (c:ℤ) := by
    by_contra! he
    have h := mul_le_mul_of_nonneg_left he ha0
    have hr : (c:ℝ)*((M:ℝ)+Q*d) ≤ (j:ℝ)*((M:ℝ)+Q*d) := by
      have hh : (↑(M+Q*d : ℕ) : ℝ) * (c : ℝ) ≤ ↑(M+Q*d : ℕ) * (j : ℝ) := by exact_mod_cast h
      push_cast at hh
      simpa only [mul_comm] using hh
    have hjr : (b:ℝ) - ((X:ℝ)-(Q:ℝ)*p d) = ((M:ℝ)+Q*d)*(j:ℝ) := by
      exact_mod_cast hj
    have hBr : (B:ℝ)+1 = M := by exact_mod_cast hBM'
    have hNr : (N:ℝ) = M + (Q:ℝ)*L := by simp [N]
    have hPr : (p d : ℝ) ≤ P := by exact_mod_cast hP d hd
    have hpQ := mul_le_mul_of_nonneg_left hPr (show (0:ℝ) ≤ Q by positivity)
    have hcd : 0 ≤ (c:ℝ)*((Q:ℝ)*d) := by positivity
    dsimp only [H,gap] at hbound
    rw [hNr] at hhi
    nlinarith only [hhi,hbound,hBr,hpQ,hcd,hr,hjr]
  have hi : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
  refine mem_biUnion.mpr ⟨j.toNat,mem_range.mpr (by omega),mem_image.mpr ?_⟩
  refine ⟨(j:ℤ)*d-p d,mem_image.mpr ⟨d,hd,by rw [hi]⟩,?_⟩
  rw [hi]
  nlinarith only [hj]

private def fourCodes : Finset ℕ :=
  (range 72) \ {10,22,34,46,58,70,71}
private def fourPhase (d : ℕ) : ℕ := 6*(d/2%6) + 24*(d/12%2) + 24*(d/24)
private def fiveCodes : Finset ℕ :=
  (range 288) \ {3,18,19,42,43,51,67,94,97,154,157,162,167,203,217,219,220,
    221,228,241,244,245,251,253,265,268,269}
private def fivePhase (d : ℕ) : ℕ :=
  3*(d%2) + 24*(d/6%4) + 24*(d/24%3) + 144*(d/72)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem four_table :
    fourCodes.card = 65 ∧
      (∑ j ∈ range 4, (affineProjection fourCodes fourPhase j).card) = 64 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem five_table :
    fiveCodes.card = 261 ∧
      (∑ j ∈ range 5, (affineProjection fiveCodes fivePhase j).card) = 260 := by
  decide +kernel

/-- At every real width multiplier less than 5 there is a 65-label instance
whose eligible multiples occupy at most 64 marks. -/
theorem four_small_width_witness (w : ℝ) (hw : w < 5) :
    ∃ (N x : ℕ) (A : Finset ℕ) (U : Finset ℤ),
      1 ≤ x ∧ A ⊆ Icc 1 N ∧ A.card = 65 ∧ U.card ≤ 64 ∧
      ∀ a ∈ A, ∀ b : ℕ, x < b → (b : ℝ) < x + w*N → a ∣ b → (b : ℤ) ∈ U := by
  obtain ⟨N,x,A,U,hx,hA,hcard,hU,hcover⟩ :=
    affine_width_cover fourCodes fourPhase 4 w (by norm_num; exact hw)
  exact ⟨N,x,A,U,hx,hA,hcard.trans four_table.1,hU.trans_eq four_table.2,hcover⟩

/-- At every real width multiplier less than 6 there is a 261-label instance
whose eligible multiples occupy at most 260 marks. -/
theorem five_small_width_witness (w : ℝ) (hw : w < 6) :
    ∃ (N x : ℕ) (A : Finset ℕ) (U : Finset ℤ),
      1 ≤ x ∧ A ⊆ Icc 1 N ∧ A.card = 261 ∧ U.card ≤ 260 ∧
      ∀ a ∈ A, ∀ b : ℕ, x < b → (b : ℝ) < x + w*N → a ∣ b → (b : ℤ) ∈ U := by
  obtain ⟨N,x,A,U,hx,hA,hcard,hU,hcover⟩ :=
    affine_width_cover fiveCodes fivePhase 5 w (by norm_num; exact hw)
  exact ⟨N,x,A,U,hx,hA,hcard.trans five_table.1,hU.trans_eq five_table.2,hcover⟩

/-- A labelled injection into eligible multiples contradicts a smaller cover. -/
theorem no_matching_of_affine_cover {A : Finset ℕ} {U : Finset ℤ}
    {N x : ℕ} {w : ℝ} (hk : U.card < A.card)
    (hcover : ∀ a ∈ A, ∀ b : ℕ, x < b → (b : ℝ) < x+w*N → a ∣ b → (b : ℤ) ∈ U) :
    ¬ ∃ f : A → ℕ, Function.Injective f ∧
      ∀ a : A, x < f a ∧ (f a : ℝ) < x+w*N ∧ (a : ℕ) ∣ f a := by
  rintro ⟨f,hf,h⟩
  let g (a : A) : U := ⟨f a, hcover a a.property (f a) (h a).1 (h a).2.1 (h a).2.2⟩
  have hg : Function.Injective g := by
    intro a b eq
    apply hf
    have hh := congrArg (fun u : U => (u : ℤ)) eq
    change (f a : ℤ) = (f b : ℤ) at hh
    exact_mod_cast hh
  apply (not_le_of_gt hk)
  simpa using Fintype.card_le_of_injective g hg

/-- A strict width below 5N can fail full matching on 65 labels. -/
theorem four_small_width_failure (w : ℝ) (hw : w < 5) :
    ∃ (N x : ℕ) (A : Finset ℕ), 1 ≤ x ∧ A ⊆ Icc 1 N ∧ A.card = 65 ∧
      ¬ ∃ f : A → ℕ, Function.Injective f ∧
        ∀ a : A, x < f a ∧ (f a : ℝ) < x + w*N ∧ (a : ℕ) ∣ f a := by
  obtain ⟨N,x,A,U,hx,hA,hcard,hU,hcover⟩ := four_small_width_witness w hw
  exact ⟨N,x,A,hx,hA,hcard,no_matching_of_affine_cover (by omega) hcover⟩

/-- A strict width below 6N can fail full matching on 261 labels. -/
theorem five_small_width_failure (w : ℝ) (hw : w < 6) :
    ∃ (N x : ℕ) (A : Finset ℕ), 1 ≤ x ∧ A ⊆ Icc 1 N ∧ A.card = 261 ∧
      ¬ ∃ f : A → ℕ, Function.Injective f ∧
        ∀ a : A, x < f a ∧ (f a : ℝ) < x + w*N ∧ (a : ℕ) ∣ f a := by
  obtain ⟨N,x,A,U,hx,hA,hcard,hU,hcover⟩ := five_small_width_witness w hw
  exact ⟨N,x,A,hx,hA,hcard,no_matching_of_affine_cover (by omega) hcover⟩

#print axioms no_matching_of_affine_cover
#print axioms affine_width_cover
#print axioms four_small_width_witness
#print axioms five_small_width_witness
#print axioms four_small_width_failure
#print axioms five_small_width_failure
end Erdos650General

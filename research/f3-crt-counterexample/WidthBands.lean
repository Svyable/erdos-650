import BoundedCRT
import FinalGadgets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Convert

/-!
# Arbitrarily varying strict windows from 3N up to 4N

The upper construction chooses its CRT base after the real width c is
fixed. Only c < 4 is needed, with no lower bound on the distance to 4.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

def WidthGood (c : ℝ) (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
  ∀ x : ℝ, 1 ≤ x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + c * (N : ℝ))) ∧
    (∀ i, a i ∣ b i)

noncomputable def widthRank (c : ℝ) (m : ℕ) : ℕ := sSup {r : ℕ | WidthGood c m r}

theorem widthRank_three (m : ℕ) : widthRank 3 m = f3 m := rfl

private theorem width_bdd (c : ℝ) (m : ℕ) : BddAbove {r | WidthGood c m r} := by
  refine ⟨m, ?_⟩
  intro r hr
  obtain ⟨a,_,ha,_,hm,_,_⟩ :=
    hr m (Finset.Icc 1 m) (by rfl) (by simp) 1 (by norm_num)
  let a' : Fin r → (Finset.Icc 1 m : Finset ℕ) := fun i => ⟨a i, hm i⟩
  have ha' : Function.Injective a' := fun i j hij => ha (congrArg Subtype.val hij)
  simpa using Fintype.card_le_of_injective a' ha'

theorem f3_le_widthRank {c : ℝ} (hc : 3 ≤ c) (m : ℕ) : f3 m ≤ widthRank c m := by
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro N A hA hm x hx
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro i; exact Fin.elim0 i
  intro r hr
  apply le_csSup (width_bdd c m)
  intro N A hA hm x hx
  obtain ⟨a,b,ha,hb,hm',hw,hd⟩ := hr N A hA hm x hx
  refine ⟨a,b,ha,hb,hm',?_,hd⟩
  intro i
  exact ⟨(hw i).1,(hw i).2.trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)) _)⟩

private theorem width_mark_cover {c : ℝ} {m B N X : ℕ} {A : Finset ℕ} {C : Finset ℤ}
    (hA : A ⊆ Finset.Icc 1 N) (hm : A.card = m) (hX : 1 ≤ X)
    (hC : C.card ≤ B)
    (cover : ∀ a ∈ A, ∀ b : ℕ, X < b → (b : ℝ) < X + c * N → a ∣ b → (b : ℤ) ∈ C) :
    widthRank c m ≤ B := by
  classical
  unfold widthRank
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro N' A' hA' hm' x hx
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro i; exact Fin.elim0 i
  · intro r hr
    have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    obtain ⟨a, b, _, hb, ha, hw, hd⟩ := hr N A hA hm (X : ℝ) hXr
    let b' : Fin r → C := fun i => ⟨(b i : ℤ), cover (a i) (ha i) (b i)
      (by exact_mod_cast (hw i).1) (hw i).2 (hd i)⟩
    have hinj : Function.Injective b' := by
      intro i j h
      apply hb
      have hz : (b i : ℤ) = (b j : ℤ) := congrArg Subtype.val h
      exact_mod_cast hz
    have := Fintype.card_le_of_injective b' hinj
    have hrr : r ≤ C.card := by simpa using this
    exact hrr.trans hC

/-- Stretch the common base until the fourth multiple is excluded. -/
private theorem choose_base {c : ℝ} (hc : c < 4) {Q : ℕ} (hQ : 0 < Q) (L P : ℕ) :
    ∃ C : ℕ, c * ((Q*C+1+L*Q : ℕ) : ℝ) + (Q:ℝ)*P < 4*((Q*C+1:ℕ):ℝ) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (((Q:ℝ)*P + 4*L*Q)/(4-c))
  have h := (div_lt_iff₀ (sub_pos.mpr hc)).mp hC
  have hCM : C ≤ Q*C+1 := by
    have := Nat.mul_le_mul_right C hQ
    omega
  have hCM' : (C:ℝ) ≤ ((Q*C+1:ℕ):ℝ) := by exact_mod_cast hCM
  have h' := h.trans_le (mul_le_mul_of_nonneg_right hCM' (sub_pos.mpr hc).le)
  refine ⟨C,?_⟩
  rw [Nat.cast_add (Q*C+1), Nat.cast_mul L]
  nlinarith [mul_le_mul_of_nonneg_right hc.le (show (0:ℝ) ≤ (L:ℝ)*Q by positivity)]

private theorem three_hits {Y M Q p P d b : ℤ}
    (hQ : 0 < Q) (hM : 0 < M) (hp : 0 ≤ p) (hpP : p ≤ P) (hd : 0 ≤ d)
    (hbase : M + Q*d ∣ Y + Q*p) (hb : M + Q*d ∣ b)
    (hlo : Y + Q*P - M < b) (hhi : b < Y + 3*M) :
    b = Y + Q*p ∨ b = Y + M + Q*(p+d) ∨ b = Y + 2*M + Q*(p+2*d) := by
  obtain ⟨k,hk⟩ := dvd_sub hb hbase
  have hdQ := mul_nonneg hQ.le hd
  have hpQ := mul_nonneg hQ.le hp
  have hle := mul_le_mul_of_nonneg_left hpP hQ.le
  have ha : 0 ≤ M + Q*d := by omega
  have hk0 : 0 ≤ k := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) ha
    nlinarith
  have hk2 : k ≤ 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 3 ≤ k by omega) ha
    nlinarith
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (by nlinarith))

theorem width_three_bands {c : ℝ} (hc : c < 4) (D A B E : Finset ℕ) (p : ℕ → ℕ)
    (cover : ∀ d ∈ D, p d ∈ A ∧ p d + d ∈ B ∧ p d + 2*d ∈ E) :
    widthRank c D.card ≤ A.card + B.card + E.card := by
  classical
  let L := D.sup id + 1
  let P := A.sup id
  let Q := L.factorial
  have hQ : 0 < Q := Nat.factorial_pos _
  obtain ⟨C,hC⟩ := choose_base hc hQ L P
  let M := Q*C + 1
  let N := M + L*Q
  have hD : ∀ d ∈ D, d ≤ L := by
    intro d hd
    exact (Finset.le_sup (f := id) hd).trans (Nat.le_succ _)
  have hp : ∀ d ∈ D, p d ≤ P := fun d hd => Finset.le_sup (f := id) (cover d hd).1
  obtain ⟨X, hX, hcrt⟩ :=
    Erdos650General.crt_beyond L C M D (fun d => Q*(P-p d)) hD
  let Y : ℤ := (X : ℤ) - (Q : ℤ)*P
  let U := A.image (fun z : ℕ => Y + (Q:ℤ)*z)
  let V := B.image (fun z : ℕ => Y + (M:ℤ) + (Q:ℤ)*z)
  let W := E.image (fun z : ℕ => Y + 2*(M:ℤ) + (Q:ℤ)*z)
  let labels := D.image (fun d => M+Q*d)
  have hcards : (U ∪ V ∪ W).card ≤ A.card + B.card + E.card := by
    have hU : U.card ≤ A.card := Finset.card_image_le
    have hV : V.card ≤ B.card := Finset.card_image_le
    have hW : W.card ≤ E.card := Finset.card_image_le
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
  refine width_mark_cover (X := X-M) (c := c) hlabels hlabelcard (by omega) hcards ?_
  intro a ha b hlo hhi hdvd
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
  have hlo' : Y + (Q:ℤ)*P - M < (b:ℤ) := by
    have h : ((X-M:ℕ):ℤ) < (b:ℤ) := by exact_mod_cast hlo
    rw [Nat.cast_sub hX.le] at h
    dsimp [Y]
    linarith
  have hhi' : (b:ℤ) < Y + 3*(M:ℤ) := by
    rw [Nat.cast_sub hX.le] at hhi
    change c * (N:ℝ) + (Q:ℝ)*P < 4*(M:ℝ) at hC
    have h : (b:ℝ) < (X:ℝ) - (Q:ℝ)*P + 3*(M:ℝ) := by linarith
    dsimp [Y]
    exact_mod_cast h
  have hdvd' : (M:ℤ)+(Q:ℤ)*d ∣ (b:ℤ) := by exact_mod_cast hdvd
  have hr := (Int.natCast_modEq_iff.mpr (hcrt d hd).symm).dvd
  have hbase : (M:ℤ)+(Q:ℤ)*d ∣ Y+(Q:ℤ)*p d := by
    change ((M+Q*d : ℕ):ℤ) ∣ (X:ℤ) - ((Q*(P-p d) : ℕ):ℤ) at hr
    rw [Nat.cast_mul, Nat.cast_sub (hp d hd)] at hr
    push_cast at hr
    convert hr using 1
    dsimp [Y]
    ring
  have hq0 : (0:ℤ) < Q := by exact_mod_cast hQ
  have hm0 : (0:ℤ) < M := by exact_mod_cast (show 0 < M by dsimp [M]; omega)
  have hpP : (p d:ℤ) ≤ P := by exact_mod_cast hp d hd
  rcases three_hits hq0 hm0 (by positivity) hpP (by positivity) hbase hdvd' hlo' hhi'
    with e|e|e
  · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨p d,(cover d hd).1,e.symm⟩))
  · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨p d+d,(cover d hd).2.1,?_⟩))
    push_cast
    exact e.symm
  · refine mem_union_right _ (mem_image.mpr ⟨p d+2*d,(cover d hd).2.2,?_⟩)
    push_cast
    exact e.symm

/-- The 17 differences of P17, translated into three separate bands.
For each (w,v) take d = 2w+v and start at 28−2w. -/
private def start17 (d : ℕ) : ℕ := match d with
  | 3 => 28
  | 6 => 22
  | 7 => 28
  | 10 => 28
  | 11 => 20
  | 13 => 22
  | 14 => 14
  | 16 => 22
  | 17 => 14
  | 18 => 20
  | 20 => 8
  | 21 => 14
  | 23 => 8
  | 24 => 14
  | 27 => 8
  | 28 => 0
  | 31 => 0
  | _ => 0

private def D17 : Finset ℕ := {3,6,7,10,11,13,14,16,17,18,20,21,23,24,27,28,31}
private def A17 : Finset ℕ := {28,22,20,14,8,0}
private def B17 : Finset ℕ := {31,28,35,38}
private def E17 : Finset ℕ := {34,42,48,54,56,62}

theorem width_seventeen_le {c : ℝ} (hc : c < 4) : widthRank c 17 ≤ 16 := by
  have cover : ∀ d ∈ D17, start17 d ∈ A17 ∧ start17 d + d ∈ B17 ∧
      start17 d + 2*d ∈ E17 := by decide +kernel
  have h := width_three_bands hc D17 A17 B17 E17 start17 cover
  rw [show D17.card = 17 by decide +kernel,
    show A17.card + B17.card + E17.card = 16 by decide +kernel] at h
  exact h

private theorem width_mono_labels (c : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    widthRank c m ≤ widthRank c n := by
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro N A hA hm x hx
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro i; exact Fin.elim0 i
  intro r hr
  apply le_csSup (width_bdd c n)
  intro N A hA hn x hx
  obtain ⟨B,sub,sz⟩ := exists_subset_card_eq (show m ≤ A.card by omega)
  obtain ⟨a,b,ha,hb,hm,hw,hd⟩ := hr N B (fun _ h => hA (sub h)) sz x hx
  exact ⟨a,b,ha,hb,fun i => sub (hm i),hw,hd⟩

theorem width_transfer_seventeen
    (first : IsLeast {m : ℕ | f3 m < m} 17)
    {c : ℝ} (lo : 3 ≤ c) (hi : c < 4) :
    IsLeast {m : ℕ | widthRank c m < m} 17 ∧ widthRank c 17 = 16 := by
  have lower (m : ℕ) (hm : m < 17) : m ≤ widthRank c m := by
    apply le_trans _ (f3_le_widthRank lo m)
    exact le_of_not_gt fun bad => (Nat.not_le_of_lt hm) (first.2 bad)
  have upper := width_seventeen_le hi
  refine ⟨⟨Nat.lt_succ_of_le upper,?_⟩,le_antisymm upper
    ((lower 16 (by decide)).trans (width_mono_labels c (by decide)))⟩
  intro m bad
  exact le_of_not_gt fun h => (Nat.not_lt_of_le (lower m h)) bad

end Erdos650Three
#print axioms Erdos650Three.width_three_bands
#print axioms Erdos650Three.width_seventeen_le
#print axioms Erdos650Three.width_transfer_seventeen

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The exact worst-case matching guarantee below twice the scale.
The interval is open, and the scale may be any upper bound on the labels. -/
set_option autoImplicit false
namespace Erdos650ShortWidth
open Finset

def Guarantees (w : ℝ) (m r : ℕ) : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N → A.card = m →
    ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
        ∀ i, a i ∈ A ∧ x < b i ∧ (b i : ℝ) < x + w*N ∧ a i ∣ b i

noncomputable def value (w : ℝ) (m : ℕ) : ℕ :=
  if 1 ≤ w ∧ (1 < m ∨ 1 < w ∧ 0 < m) then 1 else 0

private theorem zero (w : ℝ) (m : ℕ) : Guarantees w m 0 := by
  intro N A hA hm x hx
  exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

private theorem one_of_room {w x : ℝ} {N a : ℕ} (hx : 1 ≤ x)
    (ha : 0 < a) (room : (a : ℝ) < w*N) :
    ∃ b : ℕ, x < b ∧ (b : ℝ) < x + w*N ∧ a ∣ b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  let t := x / (a : ℝ)
  have ht : 0 ≤ t := div_nonneg (by linarith) ha'.le
  have hlo := Nat.lt_floor_add_one t
  have hhi := Nat.floor_le ht
  have hx' : t * (a : ℝ) = x := div_mul_cancel₀ x ha'.ne'
  refine ⟨(⌊t⌋₊ + 1)*a, ?_, ?_, dvd_mul_left _ _⟩
  · push_cast
    rw [← hx']
    gcongr
  · push_cast
    have h := mul_le_mul_of_nonneg_right hhi ha'.le
    nlinarith only [h, hx', room]

private theorem lower {w : ℝ} {m : ℕ} (h : 1 ≤ w ∧ (1 < m ∨ 1 < w ∧ 0 < m)) :
    Guarantees w m 1 := by
  intro N A hA hm x hx
  have pos : 0 < m := by rcases h.2 with h'|h' <;> omega
  have ne : A.Nonempty := card_pos.mp (hm.symm ▸ pos)
  obtain ⟨a, ha, room⟩ : ∃ a ∈ A, (a : ℝ) < w*N := by
    rcases h.2 with big|⟨hw, _⟩
    · obtain ⟨b,hb,c,hc,hcb⟩ := Finset.one_lt_card.mp (hm.symm ▸ big)
      have hbN := (mem_Icc.mp (hA hb)).2
      have hcN := (mem_Icc.mp (hA hc)).2
      have hn : (0 : ℝ) ≤ N := by positivity
      have hN : (N : ℝ) ≤ w*N := by nlinarith [mul_nonneg (sub_nonneg.mpr h.1) hn]
      by_cases hbn : b < N
      · exact ⟨b,hb,(show (b : ℝ) < N by exact_mod_cast hbn).trans_le hN⟩
      · have hcn : c < N := by omega
        exact ⟨c,hc,(show (c : ℝ) < N by exact_mod_cast hcn).trans_le hN⟩
    · obtain ⟨b,hb⟩ := ne
      have hh := mem_Icc.mp (hA hb)
      have hp : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
      have hd : (b : ℝ) ≤ N := by exact_mod_cast hh.2
      exact ⟨b,hb,hd.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hw) hp])⟩
  have ha' : 0 < a := (mem_Icc.mp (hA ha)).1
  obtain ⟨b,lo,hi,dvd⟩ := one_of_room hx ha' room
  exact ⟨fun _ => a, fun _ => b, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨ha,lo,hi,dvd⟩⟩

private def labels (B m : ℕ) : Finset ℕ := (range m).image (B + ·)

private theorem labels_card (B m : ℕ) : (labels B m).card = m := by
  rw [labels, card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), card_range]

private theorem labels_bounds {B m a : ℕ} (ha : a ∈ labels B m) :
    B ≤ a ∧ a ≤ B+m := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have := mem_range.mp hi
  omega

private theorem labels_subset {B m : ℕ} (hB : 1 ≤ B) :
    labels B m ⊆ Icc 1 (B+m) := by
  intro a ha
  obtain ⟨h,u⟩ := labels_bounds ha
  exact mem_Icc.mpr ⟨hB.trans h,u⟩

private theorem margin {w c e : ℝ} (m : ℕ) (hw : w < c) :
    ∃ B : ℕ, 2 ≤ B ∧ e + w*(B+m) < c*B := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max 2 ((e+w*m)/(c-w)))
  have h₂ : (2 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have h₂' : 2 ≤ B := by exact_mod_cast h₂.le
  have he := (div_lt_iff₀ (sub_pos.mpr hw)).mp ((le_max_right _ _).trans_lt hB)
  exact ⟨B,h₂',by linarith only [he]⟩

/-- All eligible multiples can be forced to coincide, for arbitrarily many labels. -/
theorem at_most_one {w : ℝ} (hw : w < 2) {m r : ℕ} (h : Guarantees w m r) : r ≤ 1 := by
  obtain ⟨B,hB,hroom⟩ := margin (e := 0) m hw
  let N := B+m
  let X := (N+2)*N.factorial
  let x := (X : ℝ) - w*N/2
  have hwidth : w*N/2 < B := by dsimp [N]; push_cast; linarith
  have hXN : N+2 ≤ X := by
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos N)
  have hXr : (N : ℝ)+2 ≤ X := by exact_mod_cast hXN
  have hBr : (B : ℝ) ≤ N := by
    exact_mod_cast (show B ≤ N by omega)
  have hx : 1 ≤ x := by dsimp [x]; linarith
  obtain ⟨a,b,_,hb,hm⟩ := h N (labels B m)
    (labels_subset (by omega)) (labels_card B m) x hx
  have eqX (i : Fin r) : b i = X := by
    obtain ⟨mem,lo,hi,dvd⟩ := hm i
    obtain ⟨hBa,haN⟩ := labels_bounds mem
    have ha : 0 < a i := by omega
    have hadvd : a i ∣ X := dvd_mul_of_dvd_right (Nat.dvd_factorial ha haN) _
    have hBa' : (B : ℝ) ≤ a i := by exact_mod_cast hBa
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have dv := Nat.dvd_sub hadvd dvd
      have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) dv
      have hh : a i + b i ≤ X := by omega
      have hh' : (a i : ℝ) + b i ≤ X := by exact_mod_cast hh
      dsimp [x] at lo
      linarith
    · have dv := Nat.dvd_sub dvd hadvd
      have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) dv
      have hh : a i + X ≤ b i := by omega
      have hh' : (a i : ℝ) + X ≤ b i := by exact_mod_cast hh
      dsimp [x] at hi
      linarith
  by_contra! hr
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have he := congrArg Fin.val (hb ((eqX i).trans (eqX j).symm))
  exact (by decide : (0 : ℕ) ≠ 1) he

/-- Below one scale, an arbitrarily large label set can miss the entire interval. -/
theorem below_one {w : ℝ} (hw : w < 1) {m r : ℕ} (h : Guarantees w m r) : r = 0 := by
  obtain ⟨B,hB,hroom⟩ := margin (e := 1) m hw
  obtain ⟨a,b,_,_,hm⟩ := h (B+m) (labels B m) (labels_subset (by omega))
    (labels_card B m) 1 le_rfl
  by_contra hn
  let i : Fin r := ⟨0,by omega⟩
  obtain ⟨mem,lo,hi,dvd⟩ := hm i
  have hbp : 0 < b i := by exact_mod_cast (show (0 : ℝ) < b i by linarith)
  have hle := (labels_bounds mem).1.trans (Nat.le_of_dvd hbp dvd)
  have : (B : ℝ) ≤ b i := by exact_mod_cast hle
  push_cast at hi
  linarith

private theorem no_single_at_one {r : ℕ} (h : Guarantees 1 1 r) : r = 0 := by
  obtain ⟨_, b, _, _, hm⟩ := h 1 {1} (by decide) (by decide) 1 le_rfl
  by_contra hn
  let i : Fin r := ⟨0,by omega⟩
  obtain ⟨_,lo,hi,_⟩ := hm i
  norm_num at hi
  have h₁ : 1 < b i := by exact_mod_cast lo
  have h₂ : b i < 2 := by exact_mod_cast hi
  omega

private theorem no_nonzero_for_empty {w : ℝ} {r : ℕ} (h : Guarantees w 0 r) : r = 0 := by
  obtain ⟨a,_,_,_,hm⟩ := h 0 ∅ (by simp) (by simp) 1 le_rfl
  by_contra hn
  exact notMem_empty _ (hm ⟨0,by omega⟩).1

/-- Exact answer for all real multipliers below two, including the endpoint w=1. -/
theorem exact_guarantee {w : ℝ} (hw : w < 2) (m r : ℕ) :
    Guarantees w m r ↔ r ≤ value w m := by
  unfold value
  split_ifs with h
  · refine ⟨at_most_one hw,?_⟩
    intro hr
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl|rfl
    · exact zero w m
    · exact lower h
  · refine ⟨?_,?_⟩
    · intro hg
      by_cases h₁ : w < 1
      · exact (below_one h₁ hg).le
      by_cases hm : m = 0
      · subst m
        exact (no_nonzero_for_empty hg).le
      have hm' : m = 1 := by
        by_contra! e
        exact h ⟨by linarith,Or.inl (by omega)⟩
      have he : w = 1 := by
        by_contra e
        exact h ⟨by linarith,Or.inr ⟨by rcases lt_or_gt_of_ne e <;> linarith,by omega⟩⟩
      subst m
      subst w
      exact (no_single_at_one hg).le
    · intro hr
      have : r = 0 := by omega
      subst r
      exact zero w m

/-- The first cardinality at which the universal full matching fails below 2N. -/
theorem first_failure {w : ℝ} (hw : w < 2) :
    let k := if 1 < w then 2 else 1
    ¬ Guarantees w k k ∧ ∀ m < k, Guarantees w m m := by
  dsimp
  split_ifs with h
  · refine ⟨?_,?_⟩
    · rw [exact_guarantee hw]
      simp [value, h.le, h]
    · intro m hm
      have hcases : m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl|rfl
      · exact zero w 0
      · exact lower ⟨h.le, Or.inr ⟨h, by decide⟩⟩
  · refine ⟨?_,?_⟩
    · rw [exact_guarantee hw]
      simp [value, h]
    · intro m hm
      have : m = 0 := by omega
      subst m
      exact zero w 0

#print axioms first_failure
#print axioms exact_guarantee
#print axioms at_most_one
#print axioms below_one
end Erdos650ShortWidth

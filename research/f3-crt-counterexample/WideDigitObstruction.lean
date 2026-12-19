import BoundedCRT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# A Hall obstruction for every positive integer window width

The label code determines all digits. In band j the j-th digit cancels
from the mark, so that band sees one fewer digit.
-/

set_option autoImplicit false
namespace Erdos650General
open Finset

private def code {q c : ℕ} (t : Fin c → Fin q) : ℕ :=
  ∑ r, q ^ r.val * (t r).val

private theorem code_injective {q : ℕ} (hq : 0 < q) (c : ℕ) :
    Function.Injective (@code q c) := by
  induction c with
  | zero =>
    intro t u _
    funext i
    exact Fin.elim0 i
  | succ c ih =>
    intro t u h
    have expand (v : Fin (c+1) → Fin q) :
        code v = (v 0).val + q * code (fun i : Fin c => v i.succ) := by
      rw [code, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]
      simp [code, Finset.mul_sum]
    rw [expand t, expand u] at h
    have h0 := congrArg (fun n : ℕ => n % q) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (t 0).isLt,
      Nat.mod_eq_of_lt (u 0).isLt] at h0
    have ht : (fun i : Fin c => t i.succ) = (fun i : Fin c => u i.succ) := by
      apply ih
      exact Nat.eq_of_mul_eq_mul_left hq (by omega)
    funext i
    refine Fin.cases ?_ (fun j => congrFun ht j) i
    exact Fin.ext h0

private def drift {q c : ℕ} (t : Fin c → Fin q) : ℕ :=
  ∑ r, r.val * (q ^ r.val * (t r).val)

private theorem cast_code_drift {q c : ℕ} (j : Fin c) (t : Fin c → Fin q) :
    (j.val : ℤ) * (code t : ℤ) - (drift t : ℤ) =
      ∑ r, ((j.val : ℤ) - (r.val : ℤ)) * ((q : ℤ) ^ r.val * (t r).val) := by
  unfold code drift
  push_cast
  rw [mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

private theorem projection_card {q k : ℕ} (X M Q : ℤ) (j : Fin (k+1)) :
    (univ.image (fun t : Fin (k+1) → Fin q =>
      X + (j.val : ℤ)*M + Q*((j.val : ℤ)*code t - drift t))).card ≤ q^k := by
  classical
  let f (t : Fin k → Fin q) :=
    X + (j.val : ℤ)*M + Q*(∑ r : Fin k,
      ((j.val : ℤ) - (j.succAbove r).val) *
        ((q : ℤ) ^ (j.succAbove r).val * (t r).val))
  refine (card_le_card (t := univ.image f) ?_).trans ?_
  · intro a ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨fun r => t (j.succAbove r), mem_univ _, ?_⟩
    rw [cast_code_drift, Fin.sum_univ_succAbove _ j]
    simp [f]
  · exact card_image_le.trans (by simp)

/-- In the strict positive-start window of width (k+1)N, there can be q^(k+1)
labels with at most (k+1)q^k possible marks in total. -/
theorem wide_digit_cover (k q : ℕ) (hq : 0 < q) :
    ∃ (N x : ℕ) (A : Finset ℕ) (U : Finset ℤ),
      1 ≤ x ∧ A ⊆ Icc 1 N ∧ A.card = q^(k+1) ∧ U.card ≤ (k+1)*q^k ∧
      ∀ a ∈ A, ∀ b : ℕ, x < b → b < x + (k+1)*N → a ∣ b → (b : ℤ) ∈ U := by
  classical
  let T : Finset (Fin (k+1) → Fin q) := univ
  let L := T.sup code
  let P := T.sup drift
  let Q := L.factorial
  let B := Q*(P+(k+1)*L+1)
  let C := B+1
  let M := Q*C+1
  let N := M+Q*L
  have hQ : 0 < Q := Nat.factorial_pos _
  have hBM : B < M := by
    have h : 1 * C ≤ Q*C := Nat.mul_le_mul_right C hQ
    rw [one_mul] at h
    change B < Q*C+1
    change B+1 ≤ Q*C at h
    omega
  have hL (t : Fin (k+1) → Fin q) : code t ≤ L := le_sup (mem_univ _)
  have hP (t : Fin (k+1) → Fin q) : drift t ≤ P := le_sup (mem_univ _)
  obtain ⟨X,hX,hcrt⟩ := crt_indexed L C B T code (fun t => Q*drift t)
    (code_injective hq (k+1)).injOn (fun t _ => hL t)
  let A := T.image (fun t => M+Q*code t)
  let Uj (j : Fin (k+1)) := T.image (fun t =>
    (X:ℤ) + (j.val : ℤ)*M + Q*((j.val : ℤ)*code t - drift t))
  let U := univ.biUnion Uj
  refine ⟨N,X-B,A,U,by omega,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨by dsimp [M]; omega, Nat.add_le_add_left
      (Nat.mul_le_mul_left Q (hL t)) M⟩
  · rw [card_image_of_injective]
    · simp [T]
    · intro t u h
      exact code_injective hq _ (Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel h))
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j : Fin (k+1), q^k :=
        sum_le_sum (fun j _ => projection_card (q := q) X M Q j)
      _ = _ := by simp
  intro a ha b hlo hhi hb
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  have hbase := (Int.natCast_modEq_iff.mpr (hcrt t ht).symm).dvd
  change ((M+Q*code t : ℕ):ℤ) ∣ (X:ℤ)-((Q*drift t : ℕ):ℤ) at hbase
  have hb' : ((M+Q*code t : ℕ):ℤ) ∣ (b:ℤ) := by exact_mod_cast hb
  obtain ⟨j,hj⟩ := dvd_sub hb' hbase
  push_cast at hj
  have hlo' : (X:ℤ) - B < (b:ℤ) := by
    have hh : ((X-B:ℕ):ℤ) < b := by exact_mod_cast hlo
    rwa [Nat.cast_sub hX.le] at hh
  have hhi' : (b:ℤ) < (X:ℤ)-B+((k:ℤ)+1)*N := by
    have hh : (b:ℤ) < ((X-B+(k+1)*N:ℕ):ℤ) := by exact_mod_cast hhi
    simpa [Nat.cast_sub hX.le] using hh
  have hBM' : (B:ℤ) < M := by exact_mod_cast hBM
  have ha0 : 0 ≤ (M:ℤ)+Q*code t := by positivity
  have hp0 : 0 ≤ (Q:ℤ)*drift t := by positivity
  have hd0 : 0 ≤ (Q:ℤ)*code t := by positivity
  have hbudget : (Q:ℤ)*drift t + ((k:ℤ)+1)*((Q:ℤ)*L) ≤ B := by
    have hp : (drift t:ℤ) ≤ P := by exact_mod_cast hP t
    have hh := mul_le_mul_of_nonneg_left hp (show (0:ℤ) ≤ Q by positivity)
    unfold B
    push_cast
    nlinarith
  have hN : (N:ℤ) = M + (Q:ℤ)*L := by simp [N]
  have hj0 : 0 ≤ j := by
    by_contra! he
    have h := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) ha0
    nlinarith
  have hjk : j < (k:ℤ)+1 := by
    by_contra! he
    have h := mul_le_mul_of_nonneg_left he ha0
    have hk0 : (0:ℤ) ≤ (k:ℤ)+1 := by positivity
    have hdp := mul_nonneg hk0 hd0
    rw [hN] at hhi'
    nlinarith
  let i : Fin (k+1) := ⟨j.toNat,by omega⟩
  have hi : (i.val : ℤ) = j := Int.toNat_of_nonneg hj0
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨t,ht,by rw [hi]; nlinarith⟩⟩

/-- No full matching at the specified finite size, even with natural starts. -/
theorem wide_digit_failure (k q : ℕ) (hq : k+1 < q) :
    ∃ (N x : ℕ) (A : Finset ℕ),
      1 ≤ x ∧ A ⊆ Icc 1 N ∧ A.card = q^(k+1) ∧
      ¬ ∃ a b : Fin (q^(k+1)) → ℕ, Function.Injective b ∧
        (∀ i, a i ∈ A) ∧ (∀ i, x < b i ∧ b i < x+(k+1)*N) ∧
        (∀ i, a i ∣ b i) := by
  obtain ⟨N,x,A,U,hx,hA,hcard,hU,hcover⟩ := wide_digit_cover k q (by omega)
  refine ⟨N,x,A,hx,hA,hcard,?_⟩
  rintro ⟨a,b,hb,ha,hw,hd⟩
  let v : Fin (q^(k+1)) → U := fun i => ⟨b i,
    hcover _ (ha i) _ (hw i).1 (hw i).2 (hd i)⟩
  have hv : Function.Injective v := by
    intro i j h
    apply hb
    have hh := congrArg (fun u : U => (u : ℤ)) h
    change (b i : ℤ) = (b j : ℤ) at hh
    exact_mod_cast hh
  have hn : q^(k+1) ≤ U.card := by simpa using Fintype.card_le_of_injective v hv
  rw [pow_succ'] at hn
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hq (pow_pos (by omega) _)))
    (hn.trans hU)

/-- 625 labels can have at most 500 eligible marks in an open 4N window. -/
theorem four_width_witness :
    ∃ (N x : ℕ) (A : Finset ℕ) (U : Finset ℤ),
      1 ≤ x ∧ A ⊆ Icc 1 N ∧ A.card = 625 ∧ U.card ≤ 500 ∧
      ∀ a ∈ A, ∀ b : ℕ, x < b → b < x + 4*N → a ∣ b → (b : ℤ) ∈ U := by
  simpa using wide_digit_cover 3 5 (by decide)

/-- 7776 labels can have at most 6480 eligible marks in an open 5N window. -/
theorem five_width_witness :
    ∃ (N x : ℕ) (A : Finset ℕ) (U : Finset ℤ),
      1 ≤ x ∧ A ⊆ Icc 1 N ∧ A.card = 7776 ∧ U.card ≤ 6480 ∧
      ∀ a ∈ A, ∀ b : ℕ, x < b → b < x + 5*N → a ∣ b → (b : ℤ) ∈ U := by
  simpa using wide_digit_cover 4 6 (by decide)

#print axioms wide_digit_cover
#print axioms wide_digit_failure
#print axioms four_width_witness
#print axioms five_width_witness

end Erdos650General

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

set_option warningAsError true

namespace Erdos650Gadget
open Finset
open scoped Function

def Q : ℕ := Nat.factorial 63

def M : ℕ := 190 * Q + 1

def C : Finset ℕ := {0, 1, 4, 5, 16}

def S : Finset (ℕ × ℕ) := (C ×ˢ C).filter fun i => i.1 ≠ i.2

def code (i : ℕ × ℕ) : ℕ := 2 * i.1 + i.2

def modulus (i : ℕ × ℕ) : ℕ := M + Q * code i

theorem Q_pos : 0 < Q := Nat.factorial_pos _

theorem S_card : S.card = 20 := by decide

theorem code_inj : Set.InjOn code (↑S : Set (ℕ × ℕ)) := by
  have h : ∀ i ∈ S, ∀ j ∈ S, code i = code j → i = j := by decide
  exact fun _ hi _ hj hij => h _ hi _ hj hij

theorem code_bound : ∀ i ∈ S, code i ≤ 63 := by decide

theorem coprimeAux {a b : ℕ} (hab : a < b) (hb : b ≤ 63) :
    (M + Q * a).Coprime (M + Q * b) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hd
  have h₁ := hd.trans (Nat.gcd_dvd_left (M + Q * a) (M + Q * b))
  have h₂ := hd.trans (Nat.gcd_dvd_right (M + Q * a) (M + Q * b))
  have hdiff := Nat.dvd_sub h₂ h₁
  rw [Nat.add_sub_add_left, ← Nat.mul_sub] at hdiff
  have hPQ : p ∣ Q := (hp.dvd_mul.mp hdiff).elim id (fun hd' =>
    hd'.trans (show b - a ∣ Q from Nat.dvd_factorial (by omega) (by omega)))
  have hmul : p ∣ Q * (190 + a) := dvd_mul_of_dvd_left hPQ _
  have hcoef : M + Q * a = Q * (190 + a) + 1 := by unfold M; ring
  rw [hcoef] at h₁
  have h1 := Nat.dvd_sub h₁ hmul
  apply hp.not_dvd_one
  rwa [Nat.add_sub_cancel_left] at h1

theorem coprime_pair : Set.Pairwise (↑S : Set (ℕ × ℕ)) (Nat.Coprime on modulus) := by
  intro i hi j hj hne
  change (M + Q * code i).Coprime (M + Q * code j)
  rcases lt_or_gt_of_ne (fun e => hne (code_inj hi hj e)) with h | h
  · exact coprimeAux h (code_bound j hj)
  · exact (coprimeAux h (code_bound i hi)).symm

theorem crt_of_codes (T : Finset (ℕ × ℕ))
    (hi : Set.InjOn code (↑T : Set (ℕ × ℕ))) (hb : ∀ i ∈ T, code i ≤ 63) :
    ∃ X : ℕ, M < X ∧ ∀ i ∈ T, X ≡ Q * (2 * i.1) [MOD modulus i] := by
  classical
  have hpair : Set.Pairwise (↑T : Set (ℕ × ℕ)) (Nat.Coprime on modulus) := by
    intro i hiT j hjT hij
    change (M + Q * code i).Coprime (M + Q * code j)
    rcases lt_or_gt_of_ne (fun e => hij (hi hiT hjT e)) with h | h
    · exact coprimeAux h (hb j hjT)
    · exact (coprimeAux h (hb i hiT)).symm
  let r := Nat.chineseRemainderOfFinset (fun i : ℕ × ℕ => Q * (2 * i.1)) modulus T
    (fun i _ => by unfold modulus M; omega) hpair
  let P := ∏ i ∈ T, modulus i
  have hp : 0 < P := Finset.prod_pos (fun i _ => by unfold modulus M; omega)
  refine ⟨r.val + P * (M + 1), ?_, ?_⟩
  · have h : 1 * (M + 1) ≤ P * (M + 1) := Nat.mul_le_mul_right _ hp
    omega
  · intro i hiT
    have hd : modulus i ∣ P * (M + 1) := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem modulus hiT) _
    have hz := Nat.modEq_zero_iff_dvd.mpr hd
    simpa using (r.property i hiT).add hz

theorem crt : ∃ X : ℕ, M < X ∧ ∀ i ∈ S, X ≡ Q * (2 * i.1) [MOD modulus i] :=
  crt_of_codes S code_inj code_bound

end Erdos650Gadget

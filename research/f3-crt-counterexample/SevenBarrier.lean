import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! Exact barrier for the orbit relaxation specified here. Q7A data from
Lluis Eriksson, cert_c3b_1002539_550576.json, SHA256 108875b95baae756...
Indices are entropy orbits, numbered from zero. A feasible vector need
not come from random variables. No lower bound on C3b follows. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Erdos650Three.Seven

noncomputable def family3 (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((-1) * h 4 + (2) * h 7 + (-1) * h 22) + k * ((-1) * h 4 + (-3) * h 5 + (4) * h 7 + (3) * h 20 + (1) * h 21 + (-5) * h 22 + (1) * h 30) +
    (k:ℝ)*((k:ℝ)-1)/2 * ((-2) * h 5 + (2) * h 7 + (2) * h 20 + (-2) * h 22)

noncomputable def family47 (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((-1) * h 1 + (1) * h 5 + (-1) * h 21 + (1) * h 33) + k * ((-3) * h 1 + (3) * h 5 + (1) * h 8 + (3) * h 9 + (-1) * h 10 + (-1) * h 20 + (-3) * h 21 + (-1) * h 32 + (2) * h 33) +
    (k:ℝ)*((k:ℝ)-1)/2 * ((-1) * h 1 + (1) * h 5 + (2) * h 9 + (-2) * h 21 + (-1) * h 32 + (1) * h 33)

structure Feasible (h : ℕ → ℝ) : Prop where
  zero : h 0 = 0
  hx : h 1 ≤ 6606912
  hy : h 2 ≤ 6606912
  hs : h 3 ≤ 6606912
  r0 : 0 ≤ (-1) * h 0 + (1) * h 1 + (1) * h 3 + (-1) * h 6
  r1 : 0 ≤ (-1) * h 0 + (1) * h 1 + (1) * h 3 + (-1) * h 9
  r2 : 0 ≤ (-1) * h 0 + (1) * h 1 + (-1) * h 10 + (1) * h 32
  r3 : 0 ≤ (-1) * h 0 + (2) * h 2 + (-1) * h 12
  r4 : 0 ≤ (-1) * h 0 + (1) * h 2 + (1) * h 3 + (-1) * h 13
  r5 : 0 ≤ (-1) * h 0 + (1) * h 2 + (1) * h 3 + (-1) * h 15
  r6 : 0 ≤ (-1) * h 0 + (1) * h 2 + (-1) * h 16 + (1) * h 34
  r7 : 0 ≤ (-1) * h 0 + (1) * h 2 + (-1) * h 14 + (1) * h 37
  r8 : 0 ≤ (-1) * h 0 + (1) * h 3 + (-1) * h 38 + (1) * h 39
  r9 : 0 ≤ (-1) * h 4 + (1) * h 7 + (1) * h 10 + (-1) * h 22
  r10 : 0 ≤ (-1) * h 1 + (1) * h 4 + (1) * h 5 + (-1) * h 11
  r11 : 0 ≤ (-1) * h 1 + (1) * h 5 + (-1) * h 22 + (1) * h 33
  r12 : 0 ≤ (-1) * h 1 + (-1) * h 19 + (1) * h 29 + (1) * h 36
  r13 : 0 ≤ (-1) * h 4 + (1) * h 14 + (1) * h 16 + (-1) * h 27
  r14 : 0 ≤ (-1) * h 5 + (2) * h 7 + (-1) * h 18
  r15 : 0 ≤ (-1) * h 8 + (1) * h 10 + (1) * h 23 + (-1) * h 24
  r16 : 0 ≤ (-1) * h 17 + (1) * h 18 + (-1) * h 25 + (1) * h 40
  r17 : 0 ≤ (1) * h 19 + (-1) * h 20 + (1) * h 22 + (-1) * h 25
  r18 : 0 ≤ (1) * h 16 + (1) * h 22 + (-1) * h 25 + (-1) * h 29
  r19 : 0 ≤ (1) * h 22 + (-1) * h 25 + (1) * h 27 + (-1) * h 30
  r20 : 0 ≤ (-1) * h 25 + (1) * h 26 + (1) * h 27 + (-1) * h 31
  r21 : 0 ≤ (1) * h 9 + (-1) * h 26 + (1) * h 31 + (-1) * h 32
  r22 : 0 ≤ (1) * h 21 + (-1) * h 22 + (1) * h 30 + (-1) * h 33
  r23 : 0 ≤ (1) * h 15 + (-1) * h 28 + (-1) * h 34 + (1) * h 35
  r24 : 0 ≤ (1) * h 22 + (-1) * h 25 + (1) * h 28 + (-1) * h 35
  r25 : 0 ≤ (2) * h 11 + (-1) * h 19 + (-1) * h 36
  r26 : 0 ≤ (1) * h 13 + (-1) * h 17 + (-1) * h 37 + (1) * h 38
  r27 : 0 ≤ (2) * h 6 + (-1) * h 7 + (-1) * h 39
  r28 : 0 ≤ (2) * h 6 + (-1) * h 23 + (-1) * h 39
  r29 : 0 ≤ (1) * h 24 + (-1) * h 40
  m3 : ∀ k : ℕ, 0 ≤ family3 h k
  m47 : ∀ k : ℕ, 0 ≤ family47 h k
  e0 : (-1) * h 1 + (2) * h 4 + (-1) * h 14 = 0
  e1 : (-1) * h 12 + (2) * h 14 + (-1) * h 18 = 0
  e2 : (-1) * h 17 + (2) * h 18 + (-1) * h 25 = 0

def primal : ℕ → ℝ
  | 0 => 0
  | 1 => 6606912
  | 2 => 6606912
  | 3 => 6606912
  | 4 => 12030468
  | 5 => 12426192
  | 6 => 13213824
  | 7 => 17060208
  | 8 => 11431962
  | 9 => 13213824
  | 10 => 16065978
  | 11 => 17849748
  | 12 => 13213824
  | 13 => 13213824
  | 14 => 17454024
  | 15 => 13213824
  | 16 => 15869070
  | 17 => 18341064
  | 18 => 21694224
  | 19 => 20504994
  | 20 => 16553328
  | 21 => 19031196
  | 22 => 21095718
  | 23 => 17060208
  | 24 => 21694224
  | 25 => 25047384
  | 26 => 22982862
  | 27 => 21292626
  | 28 => 18496633
  | 29 => 11917404
  | 30 => 17340960
  | 31 => 19228104
  | 32 => 9459066
  | 33 => 15276438
  | 34 => 9262158
  | 35 => 14544967
  | 36 => 15194502
  | 37 => 10847112
  | 38 => 15974352
  | 39 => 9367440
  | 40 => 21694224
  | _ => 0

theorem attainable : Feasible primal := by
  constructor <;> try norm_num [primal]
  · intro n
    rcases le_or_gt n 3 with hn|hn
    · have ht : (n:ℝ) ≤ 3 := by exact_mod_cast hn
      norm_num [family3,primal]
      nlinarith [sq_nonneg ((n:ℝ)-3)]
    · have ht : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
      norm_num [family3,primal]
      nlinarith [sq_nonneg ((n:ℝ)-4)]
  · intro n
    rcases le_or_gt n 46 with hn|hn
    · have ht : (n:ℝ) ≤ 46 := by exact_mod_cast hn
      norm_num [family47,primal]
      nlinarith [sq_nonneg ((n:ℝ)-46)]
    · have ht : (47:ℝ) ≤ n := by exact_mod_cast (show 47 ≤ n by omega)
      norm_num [family47,primal]
      nlinarith [sq_nonneg ((n:ℝ)-47)]

theorem ceiling (h : ℕ → ℝ) (f : Feasible h) : h 4 ≤ 12030468 := by
  have a := f.m3 3
  have b := f.m47 47
  unfold family3 at a
  unfold family47 at b
  norm_num at a b
  have aux : 550576 * h 4 ≤ 550576 * 12030468 := by
    linear_combination
      (-451963) * f.zero +
      98636 * f.r0 +
      24636 * f.r1 +
      16411 * f.r2 +
      115024 * f.r3 +
      49318 * f.r4 +
      24651 * f.r5 +
      24651 * f.r6 +
      49318 * f.r7 +
      49318 * f.r8 +
      16411 * f.r9 +
      16 * f.r10 +
      7827 * f.r11 +
      8 * f.r12 +
      24643 * f.r13 +
      16059 * f.r14 +
      329 * f.r15 +
      329 * f.r16 +
      16 * f.r17 +
      8 * f.r18 +
      16128 * f.r19 +
      8515 * f.r20 +
      8515 * f.r21 +
      16059 * f.r22 +
      24651 * f.r23 +
      24651 * f.r24 +
      8 * f.r25 +
      49318 * f.r26 +
      48989 * f.r27 +
      329 * f.r28 +
      329 * f.r29 +
      377994 * f.hx +
      377986 * f.hy +
      246559 * f.hs +
      23 * a +
      7 * b +
      254723 * f.e0 +
      115024 * f.e1 +
      49647 * f.e2
  linarith only [aux]

theorem exact_cut (c : ℝ) :
    (∀ h, Feasible h → h 4 ≤ c * 6606912) ↔ 1002539 / 550576 ≤ c := by
  constructor
  · intro g
    have l := g primal attainable
    norm_num [primal] at l
    linarith
  · intro hc h f
    exact (ceiling h f).trans (by linarith)

end Erdos650Three.Seven
#print axioms Erdos650Three.Seven.attainable
#print axioms Erdos650Three.Seven.ceiling
#print axioms Erdos650Three.Seven.exact_cut

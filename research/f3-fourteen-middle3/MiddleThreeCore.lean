import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000

/-!
# Fourteen-label >=3-middle packet finite core

Exact scope: this file kernel-checks the arithmetic of the deduplicated
Farkas pattern certificates used by `replay.py` for the remaining
regular profiles (3,7,3), (3,6,4), (4,6,3), (4,5,4) and the aligned
(3,5,3) case, the two forced equal-gap certificates, and proves
abstract Farkas soundness and the rectangle missing-cell budget
arithmetic.  It does not by itself formalise packet-row enumeration
completeness or the actual-window adapter; those are the computational
replay in this directory, the written reduction in the README, and the
profile-independent packet translation in PR #42.  No claim of a Lean
proof of `f3(14)=14`.
-/

namespace Erdos650Fourteen.MiddleThree

/-- Abstract Farkas soundness: a nonnegative combination of nonnegative
inequalities, with one strictly positive term, cannot sum to zero. -/
theorem farkas_sound {ι : Type*} (s : Finset ι) (y g : ι → ℚ) (t : ι)
    (ht : t ∈ s) (hy : ∀ i ∈ s, 0 ≤ y i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hyt : 0 < y t) (hgt : 0 < g t) :
    0 < ∑ i ∈ s, y i * g i := by
  have h1 : y t * g t ≤ ∑ i ∈ s, y i * g i :=
    Finset.single_le_sum (f := fun i => y i * g i)
      (fun i hi => mul_nonneg (hy i hi) (hg i hi)) ht
  exact lt_of_lt_of_le (mul_pos hyt hgt) h1

/-- Rectangle budget, first cut: a menu with `s >= 4` middle terms and
at least `s-1 >= 3` left terms forces at least nine missing cells. -/
theorem rectangle_missing_ge_nine {x s : Nat} (hx : 3 ≤ x) (hs : 4 ≤ s) :
    9 ≤ x * (s - 1) := by
  calc 9 = 3 * 3 := rfl
    _ ≤ x * (s - 1) := Nat.mul_le_mul hx (by omega)

/-- Rectangle budget, second cut: the endpoint exception costs one, so
a menu with `s >= 4` middle terms forces at least eight missing
second-cut cells. -/
theorem rectangle_missing_ge_eight {z s : Nat} (hz : 3 ≤ z) (hs : 4 ≤ s) :
    8 ≤ z * (s - 1) - 1 := by
  have h : 9 ≤ z * (s - 1) := rectangle_missing_ge_nine hz hs
  omega

/-- Form coefficients.  Kinds: 0 AP triple, 1 matched gap equality,
2 increment, 3 `x0`, 4 `3N-x12`, 5 `x_a-N`, 6 `x_a-2N`, 7 `N-x_a`,
8 `2N-x_a`, 9 `N`, 10/11 gap at most `N`, 12 extra-left,
13 extra-right, 14/15 strict gap `< N` (aligned), 16 anchor `x_a-N`,
17 anchor `x_a-2N`.  Variables are `x0,...,x12,N` at indices
`0,...,13`. -/
def formCoeff (kind a b c d k : Nat) : Int :=
  match kind with
  | 0 => (if k = a then 1 else 0) + (if k = c then 1 else 0)
      - 2 * (if k = b then 1 else 0)
  | 1 => (if k = b then 1 else 0) - (if k = a then 1 else 0)
      - (if k = d then 1 else 0) + (if k = c then 1 else 0)
  | 2 => (if k = a + 1 then 1 else 0) - (if k = a then 1 else 0)
  | 3 => if k = 0 then 1 else 0
  | 4 => (if k = 13 then 3 else 0) - (if k = 12 then 1 else 0)
  | 5 => (if k = a then 1 else 0) - (if k = 13 then 1 else 0)
  | 6 => (if k = a then 1 else 0) - 2 * (if k = 13 then 1 else 0)
  | 7 => (if k = 13 then 1 else 0) - (if k = a then 1 else 0)
  | 8 => 2 * (if k = 13 then 1 else 0) - (if k = a then 1 else 0)
  | 9 => if k = 13 then 1 else 0
  | 10 => (if k = 13 then 1 else 0) - (if k = b then 1 else 0)
      + (if k = a then 1 else 0)
  | 11 => (if k = 13 then 1 else 0) - (if k = b then 1 else 0)
      + (if k = a then 1 else 0)
  | 12 => 2 * (if k = a then 1 else 0) - (if k = b then 1 else 0)
      - (if k = 0 then 1 else 0)
  | 13 => (if k = 12 then 1 else 0) - 2 * (if k = b then 1 else 0)
      + (if k = a then 1 else 0)
  | 14 => (if k = 13 then 1 else 0) - (if k = b then 1 else 0)
      + (if k = a then 1 else 0)
  | 15 => (if k = 13 then 1 else 0) - (if k = b then 1 else 0)
      + (if k = a then 1 else 0)
  | 16 => (if k = a then 1 else 0) - (if k = 13 then 1 else 0)
  | 17 => (if k = a then 1 else 0) - 2 * (if k = 13 then 1 else 0)
  | _ => 0

def isEqKind (kind : Nat) : Bool :=
  kind == 0 || kind == 1 || kind == 16 || kind == 17

def isStrictKind (kind : Nat) : Bool :=
  kind == 2 || kind == 3 || kind == 4 || kind == 5 || kind == 6 ||
  kind == 9 || kind == 14 || kind == 15

/-- Packed term decoding:
`((((((coeff+256)*32+kind)*16+a)*16+b)*16+c)*16+d`.

The checker evaluates the total form at base `B=100000`: variable `k`
contributes `B^k`.  Patterns have at most 20 terms with
`|coeff| <= 200`, so every coordinate of the total form has absolute
value at most `20*200*3 = 12000 < B/2`; hence the base-`B` value is
zero iff every coordinate is zero (signed-digit uniqueness).  This
avoids a dense 14-variable fold per term in the kernel. -/
def powB : Nat → Int
  | 0 => 1
  | 1 => 100000
  | 2 => 10000000000
  | 3 => 1000000000000000
  | 4 => 100000000000000000000
  | 5 => 10000000000000000000000000
  | 6 => 1000000000000000000000000000000
  | 7 => 100000000000000000000000000000000000
  | 8 => 10000000000000000000000000000000000000000
  | 9 => 1000000000000000000000000000000000000000000000
  | 10 => 100000000000000000000000000000000000000000000000000
  | 11 => 10000000000000000000000000000000000000000000000000000000
  | 12 => 1000000000000000000000000000000000000000000000000000000000000
  | 13 => 100000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def formValue (kind a b c d : Nat) : Int :=
  match kind with
  | 0 => powB (a) + powB (c) - 2 * powB (b)
  | 1 => powB (b) - powB (a) - powB (d) + powB (c)
  | 2 => powB (a + 1) - powB (a)
  | 3 => 1
  | 4 => 3 * powB 13 - powB 12
  | 5 => powB (a) - powB 13
  | 6 => powB (a) - 2 * powB 13
  | 7 => powB 13 - powB (a)
  | 8 => 2 * powB 13 - powB (a)
  | 9 => powB 13
  | 10 => powB 13 - powB (b) + powB (a)
  | 11 => powB 13 - powB (b) + powB (a)
  | 12 => 2 * powB (a) - powB (b) - 1
  | 13 => powB 12 - 2 * powB (b) + powB (a)
  | 14 => powB 13 - powB (b) + powB (a)
  | 15 => powB 13 - powB (b) + powB (a)
  | 16 => powB (a) - powB 13
  | 17 => powB (a) - 2 * powB 13
  | _ => 0

def checkPackedPattern (p : List Nat) : Bool :=
  p.length <= 20 &&
  (p.foldl (fun acc n =>
    let d := n % 16
    let c := n / 16 % 16
    let b := n / 256 % 16
    let a := n / 4096 % 16
    let kind := n / 65536 % 32
    let coeff : Int := (n / 2097152 : Nat) - 256
    acc + coeff * formValue kind a b c d) 0 == 0) &&
  p.all (fun n =>
    let kind := n / 65536 % 32
    let coeff : Int := (n / 2097152 : Nat) - 256
    coeff.natAbs <= 200 && (isEqKind kind || 0 ≤ coeff)) &&
  (0 < p.foldl (fun acc n =>
    let kind := n / 65536 % 32
    let coeff : Int := (n / 2097152 : Nat) - 256
    if isStrictKind kind then acc + coeff else acc) 0)

/- Farkas patterns live in `patterns/PatternsNN.lean` chunk files
(1000 patterns each), each kernel-checked separately; see check.sh. -/

/-- Forced equal-gap certificates: `(i,t,i2,t2,scale,den,terms)` with
`scale * (weighted equation form) = den * ((x_t-x_i)-(x_t2-x_i2))`,
checked at base `B=100000` under the same coefficient/length bounds. -/
def checkGapPattern (g : Nat × Nat × Nat × Nat × Nat × Nat × List Nat) :
    Bool :=
  let (i, t, i2, t2, scale, den, p) := g
  p.length <= 20 &&
  ((p.foldl (fun acc n =>
    let d := n % 16
    let c := n / 16 % 16
    let b := n / 256 % 16
    let a := n / 4096 % 16
    let kind := n / 65536 % 32
    let coeff : Int := (n / 2097152 : Nat) - 256
    acc + coeff * formValue kind a b c d) 0) * scale ==
    den * (powB (t) - powB (i) - powB (t2) + powB (i2))) &&
  p.all (fun n =>
    let coeff : Int := (n / 2097152 : Nat) - 256
    coeff.natAbs <= 200 && isEqKind (n / 65536 % 32))

def gapPatterns :
    List (Nat × Nat × Nat × Nat × Nat × Nat × List Nat) := [
(0,4,1,6,1,2,[534774944,534775216,538973600,538973872]),
(0,4,1,6,1,2,[534774944,534775216,538973600,538973872]),
]

theorem gap_patterns_valid :
    List.all gapPatterns checkGapPattern = true := by
  decide +kernel

#print axioms farkas_sound
#print axioms rectangle_missing_ge_nine
#print axioms rectangle_missing_ge_eight
#print axioms gap_patterns_valid

end Erdos650Fourteen.MiddleThree

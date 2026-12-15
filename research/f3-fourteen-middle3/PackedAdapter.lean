import Mathlib.Tactic.IntervalCases
import BridgeCore
import MiddleThreeCore

namespace BridgeLab
open Erdos650Fourteen.MiddleThree

def unit14 (i : Nat) : List Int := (List.range 14).map fun j => if i = j then 1 else 0

theorem pack_unit14 (i : Nat) (hi : i ≤ 16) :
    pack 100000 (unit14 i) = powB i := by
  interval_cases i <;> decide +kernel

theorem unit14_bound (i : Nat) (x : Int) (hx : x ∈ unit14 i) : |x| ≤ 1 := by
  obtain ⟨j, _, h⟩ := List.mem_map.mp hx
  rw [← h]
  split <;> norm_num

theorem add_bound (xs ys : List Int) (A B : Int) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ∀ d ∈ xs, |d| ≤ A) (hy : ∀ d ∈ ys, |d| ≤ B) :
    ∀ d ∈ add xs ys, |d| ≤ A+B := by
  induction xs generalizing ys with
  | nil =>
    intro d hd
    exact (hy d hd).trans (by omega)
  | cons a xs ih =>
    cases ys with
    | nil =>
      intro d hd
      exact (hx d hd).trans (by omega)
    | cons b ys =>
      intro d hd
      change d ∈ (a+b) :: add xs ys at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · have h1 := hx a (by simp)
        have h2 := hy b (by simp)
        exact (abs_add_le a b).trans (by omega)
      · exact ih ys (fun d h => hx d (List.mem_cons_of_mem _ h))
          (fun d h => hy d (List.mem_cons_of_mem _ h)) d hd

theorem scale_bound (c : Int) (xs : List Int) (A : Int) (_hA : 0 ≤ A)
    (hx : ∀ d ∈ xs, |d| ≤ A) :
    ∀ d ∈ scale c xs, |d| ≤ |c| * A := by
  intro d hd
  obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hd
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx x hx') (abs_nonneg c)

def weight (rs : List (Int × List Int)) : Int := (rs.map fun r => |r.1|).sum

theorem weight_nonneg (rs : List (Int × List Int)) : 0 ≤ weight rs := by
  apply sum_nonneg
  intro d hd
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
  exact abs_nonneg _

theorem combine_bound (rs : List (Int × List Int)) (A : Int) (hA : 0 ≤ A)
    (hr : ∀ r ∈ rs, ∀ d ∈ r.2, |d| ≤ A) :
    ∀ d ∈ combine rs, |d| ≤ weight rs * A := by
  induction rs with
  | nil => simp [combine]
  | cons r rs ih =>
    rcases r with ⟨c,r⟩
    have h1 := scale_bound c r A hA (hr (c,r) (by simp))
    have h2 := ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))
    have a := mul_nonneg (abs_nonneg c) hA
    have b := mul_nonneg (weight_nonneg rs) hA
    intro d hd
    have h := add_bound _ _ _ _ a b h1 h2 d hd
    simpa only [weight, List.map_cons, List.sum_cons, add_mul] using h

def sparse (kind a b c d : Nat) : List (Int × Nat) :=
  match kind with
  | 0 => [(1,a),(1,c),(-2,b)]
  | 1 => [(1,b),(-1,a),(-1,d),(1,c)]
  | 2 => [(1,a+1),(-1,a)]
  | 3 => [(1,0)]
  | 4 => [(3,13),(-1,12)]
  | 5 => [(1,a),(-1,13)]
  | 6 => [(1,a),(-2,13)]
  | 7 => [(1,13),(-1,a)]
  | 8 => [(2,13),(-1,a)]
  | 9 => [(1,13)]
  | 10 | 11 | 14 | 15 => [(1,13),(-1,b),(1,a)]
  | 12 => [(2,a),(-1,b),(-1,0)]
  | 13 => [(1,12),(-2,b),(1,a)]
  | 16 => [(1,a),(-1,13)]
  | 17 => [(1,a),(-2,13)]
  | _ => []

def formRow (kind a b c d : Nat) : List Int :=
    combine ((sparse kind a b c d).map fun t => (t.1, unit14 t.2))

theorem formRow_pack (kind a b c d : Nat) (hk : kind < 32)
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    pack 100000 (formRow kind a b c d) = formValue kind a b c d := by
  have pa := pack_unit14 a (by omega)
  have pb := pack_unit14 b (by omega)
  have pc := pack_unit14 c (by omega)
  have pd := pack_unit14 d (by omega)
  have pa1 := pack_unit14 (a+1) (by omega)
  have p0 := pack_unit14 0 (by decide)
  have p12 := pack_unit14 12 (by decide)
  have p13 := pack_unit14 13 (by decide)
  interval_cases kind <;> simp [formRow, pack_combine, packedSum, sparse,
    formValue, pa, pb, pc, pd, pa1, p0, p12, p13, powB] <;> ring

theorem formRow_bound (kind a b c d : Nat) (hk : kind < 32) :
    ∀ x ∈ formRow kind a b c d, |x| ≤ 4 := by
  have h := combine_bound ((sparse kind a b c d).map fun t => (t.1, unit14 t.2)) 1 (by norm_num)
    (by
      intro r hr x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
      exact unit14_bound t.2 x hx)
  intro x hx
  apply (h x hx).trans
  interval_cases kind <;> norm_num [weight, sparse]

def decKind (n : Nat) := n / 65536 % 32
def decCoeff (n : Nat) : Int := (n / 2097152 : Nat) - 256
def decRow (n : Nat) :=
  formRow (decKind n) (n / 4096 % 16) (n / 256 % 16) (n / 16 % 16) (n % 16)
def rows (p : List Nat) : List (Int × List Int) :=
  p.map fun n => (decCoeff n, decRow n)

theorem decoded_pack (n : Nat) :
    pack 100000 (decRow n) =
      formValue (n / 65536 % 32) (n / 4096 % 16) (n / 256 % 16) (n / 16 % 16) (n % 16) := by
  unfold decRow decKind
  exact formRow_pack _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem decoded_bound (n : Nat) : ∀ x ∈ decRow n, |x| ≤ 4 := by
  exact formRow_bound _ _ _ _ _ (Nat.mod_lt _ (by decide))

theorem fold_sum (xs : List Nat) (f : Nat → Int) (z : Int) :
    xs.foldl (fun acc n => acc + f n) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih => simp [ih, add_assoc]

theorem checked_zero (p : List Nat) (h : checkPackedPattern p = true) :
    packedSum 100000 (rows p) = 0 := by
  simp only [checkPackedPattern, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hlen,hz⟩,hall⟩,hpos⟩ := h
  rw [fold_sum, zero_add] at hz
  unfold packedSum rows
  simp only [List.map_map, Function.comp_def, decoded_pack, decCoeff]
  exact hz

theorem weight_le_length (p : List Nat)
    (h : ∀ n ∈ p, (decCoeff n).natAbs ≤ 200) :
    weight (rows p) ≤ 200 * (p.length : Int) := by
  induction p with
  | nil => simp [weight,rows]
  | cons n p ih =>
    have hn := h n (by simp)
    have hn' : |decCoeff n| ≤ (200 : Int) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hn
    have hp := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [weight, rows, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hp ⊢
    omega

theorem checked_bound (p : List Nat) (h : checkPackedPattern p = true) :
    ∀ x ∈ combine (rows p), -100000 < x ∧ x < 100000 := by
  simp only [checkPackedPattern, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hlen,hz⟩,hall⟩,hpos⟩ := h
  have hc : ∀ n ∈ p, (decCoeff n).natAbs ≤ 200 := by
    intro n hn
    have q := List.all_eq_true.mp hall n hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q
    exact q.1
  have hw := weight_le_length p hc
  have hb := combine_bound (rows p) 4 (by decide)
    (by
      intro r hr
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp hr
      exact decoded_bound n)
  intro x hx
  have hbx := abs_le.mp (hb x hx)
  have hp : weight (rows p) ≤ 4000 := by omega
  omega

/-- Exact bridge from the existing packed checker to arbitrary integer
geometric valuations. No arithmetic certificate is trusted as an oracle. -/
theorem checked_transport (p : List Nat) (v : List Int) (h : checkPackedPattern p = true) :
    (evaluated v (rows p)).sum = 0 :=
  packed_transport _ _ _ (by decide) (checked_bound p h) (checked_zero p h)

theorem checked_farkas (p : List Nat) (v : List Int) (h : checkPackedPattern p = true)
    (hn : ∀ x ∈ evaluated v (rows p), 0 ≤ x)
    (hp : ∃ x ∈ evaluated v (rows p), 0 < x) : False :=
  packed_farkas _ _ _ (by decide) (checked_bound p h) (checked_zero p h) hn hp

end BridgeLab
#print axioms BridgeLab.checked_transport
#print axioms BridgeLab.checked_farkas

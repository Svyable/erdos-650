import ApexAdapter
import GadgetCRT
import Mathlib.Data.Int.ModEq

namespace Erdos650Three

open Erdos650Gadget

def gadgetD (T : Finset (ℕ × ℕ)) : Finset ℕ := T.image code
def gadgetU (T : Finset (ℕ × ℕ)) : Finset ℕ := T.image (2 * ·.1)
def gadgetV (T : Finset (ℕ × ℕ)) : Finset ℕ := T.image Prod.snd
def gadgetW (T : Finset (ℕ × ℕ)) : Finset ℕ := T.image fun i => 2*i.1 + 2*i.2

theorem f3_le_of_gadget (T : Finset (ℕ × ℕ)) (k : ℕ)
    (hInj : ∀ i ∈ T, ∀ j ∈ T, code i = code j → i = j)
    (hbound : ∀ i ∈ T, code i ≤ 63)
    (h42 : ∀ i ∈ T, 2*i.1 ≤ 42)
    (h21 : ∀ i ∈ T, i.2 ≤ 21)
    (hbudget : (gadgetU T).card + (gadgetV T).card + (gadgetW T).card ≤ k) :
    f3 (gadgetD T).card ≤ k := by
  have hinj : Set.InjOn code (↑T : Set (ℕ × ℕ)) :=
    fun _ hi _ hj hEq => hInj _ hi _ hj hEq
  obtain ⟨X, hX, hcrt⟩ := crt_of_codes T hinj hbound
  have hM : 189 * Q < M := by have := Q_pos; unfold M; omega
  refine f3_le_of_crt_menus M Q X k (gadgetD T) (gadgetU T) (gadgetV T) (gadgetW T)
    Q_pos hM hX hbudget ?_ ?_
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    exact hbound i hi
  · intro d hd
    obtain ⟨⟨w,v⟩, hi, rfl⟩ := Finset.mem_image.mp hd
    refine ⟨2*w, Finset.mem_image.mpr ⟨(w,v),hi,rfl⟩, v,
      Finset.mem_image.mpr ⟨(w,v),hi,rfl⟩,
      h42 (w,v) hi, h21 (w,v) hi, rfl,
      Finset.mem_image.mpr ⟨(w,v),hi,rfl⟩, ?_⟩
    have hInt := Int.natCast_modEq_iff.mpr (hcrt (w,v) hi).symm
    have hDvd := hInt.dvd
    push_cast [modulus,code] at hDvd ⊢
    exact hDvd

def P17 : Finset (ℕ × ℕ) :=
    {(0,3),(3,0),(0,7),(0,10),(4,3),(3,7),(7,0),(3,10),(7,3),
      (4,10),(10,0),(7,7),(10,3),(7,10),(10,7),(14,0),(14,3)}

def P18 : Finset (ℕ × ℕ) :=
    {(0,3),(3,0),(0,8),(0,11),(5,3),(3,8),(8,0),(3,11),(5,8),
      (8,3),(5,11),(11,0),(8,8),(11,3),(13,0),(8,11),(13,3),(11,8)}

def P19 : Finset (ℕ × ℕ) :=
    {(0,6),(3,3),(0,10),(6,0),(3,7),(0,14),(3,10),(7,3),(6,7),(3,14),
      (7,7),(10,3),(7,10),(6,14),(10,7),(14,0),(10,10),(14,3),(14,6)}

theorem f3_seventeen_le_sixteen : f3 17 ≤ 16 := by
  rw [← (show (gadgetD P17).card = 17 by decide)]
  exact f3_le_of_gadget P17 16 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem f3_eighteen_le_seventeen : f3 18 ≤ 17 := by
  rw [← (show (gadgetD P18).card = 18 by decide)]
  exact f3_le_of_gadget P18 17 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem f3_nineteen_le_eighteen : f3 19 ≤ 18 := by
  rw [← (show (gadgetD P19).card = 19 by decide)]
  exact f3_le_of_gadget P19 18 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem f3_twenty_le_nineteen : f3 20 ≤ 19 := by
  rw [← (show (gadgetD S).card = 20 by decide)]
  exact f3_le_of_gadget S 19 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem f3_seventeen_lt : f3 17 < 17 := Nat.lt_succ_of_le f3_seventeen_le_sixteen
theorem f3_eighteen_lt : f3 18 < 18 := Nat.lt_succ_of_le f3_eighteen_le_seventeen
theorem f3_nineteen_lt : f3 19 < 19 := Nat.lt_succ_of_le f3_nineteen_le_eighteen
theorem f3_twenty_lt : f3 20 < 20 := Nat.lt_succ_of_le f3_twenty_le_nineteen

#print axioms f3_le_of_gadget
#print axioms f3_seventeen_le_sixteen
#print axioms f3_seventeen_lt
#print axioms f3_eighteen_le_seventeen
#print axioms f3_nineteen_le_eighteen
#print axioms f3_twenty_le_nineteen
#print axioms f3_eighteen_lt
#print axioms f3_nineteen_lt
#print axioms f3_twenty_lt

end Erdos650Three

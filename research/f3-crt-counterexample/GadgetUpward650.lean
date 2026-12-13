import FinalGadgets
import ApexUpward650

namespace Erdos650Three
open Erdos650Gadget

theorem f3_le_of_gadget_upward (T : Finset (ℕ × ℕ)) (k m : ℕ)
    (hm : (gadgetD T).card ≤ m)
    (hInj : ∀ i ∈ T, ∀ j ∈ T, code i = code j → i = j)
    (hbound : ∀ i ∈ T, code i ≤ 63)
    (h42 : ∀ i ∈ T, 2*i.1 ≤ 42)
    (h21 : ∀ i ∈ T, i.2 ≤ 21)
    (hbudget : (gadgetU T).card + (gadgetV T).card + (gadgetW T).card ≤ k) :
    f3 m ≤ m-(gadgetD T).card+k := by
  have hinj : Set.InjOn code (↑T : Set (ℕ × ℕ)) :=
    fun _ hi _ hj hEq => hInj _ hi _ hj hEq
  obtain ⟨X, hX, hcrt⟩ := crt_of_codes T hinj hbound
  have hM : 189 * Q < M := by have := Q_pos; unfold M; omega
  refine f3_le_of_crt_menus_upward M Q X k m (gadgetD T) (gadgetU T) (gadgetV T) (gadgetW T)
    Q_pos hM hX hm hbudget ?_ ?_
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

theorem f3_le_sub_one_of_ge_seventeen (m : ℕ) (h : 17 ≤ m) : f3 m ≤ m - 1 := by
  have hc : (gadgetD P17).card = 17 := by decide
  have hm : (gadgetD P17).card ≤ m := by rwa [hc]
  have hu := f3_le_of_gadget_upward P17 16 m hm (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

theorem f3_lt_of_ge_seventeen (m : ℕ) (h : 17 ≤ m) : f3 m < m := by
  have hu := f3_le_sub_one_of_ge_seventeen m h
  omega

#print axioms f3_le_of_gadget_upward
#print axioms f3_le_sub_one_of_ge_seventeen
#print axioms f3_lt_of_ge_seventeen
end Erdos650Three

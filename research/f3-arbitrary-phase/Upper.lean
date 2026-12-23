import Cuts
noncomputable section
open Finset
namespace Phase

def stepZ (i : Fin 17) : ℤ :=
  [274,277,278,281,282,284,285,287,288,289,291,292,294,295,298,299,302][i.val]!

def startZ (i : Fin 17) : ℤ :=
  [271,265,271,271,263,265,257,265,257,263,251,257,251,257,251,243,243][i.val]!

def pool : Finset ℤ := {243,251,257,263,265,271,542,545,549,552,819,827,833,839,841,847}

set_option maxHeartbeats 4000000 in
theorem tables :
    (∀ i j, stepZ i = stepZ j → i = j) ∧
    pool.card = 16 ∧
    ∀ i, 0 < stepZ i ∧ stepZ i ≤ 302 ∧ startZ i ≤ stepZ i ∧
      906 ≤ startZ i + 3 * stepZ i ∧
      startZ i ∈ pool ∧ startZ i + stepZ i ∈ pool ∧ startZ i + 2*stepZ i ∈ pool := by
  decide +kernel

theorem seventeen : ¬ Good 17 := by
  intro h
  obtain ⟨inj,size,b⟩ := tables
  obtain ⟨f,hf,hit⟩ := h 0 302 (by norm_num) (fun i => (startZ i : ℝ))
    (fun i => (stepZ i : ℝ)) (by
      intro i j e
      exact inj i j (Int.cast_injective (α := ℝ) e)) (by
      intro i
      exact ⟨by exact_mod_cast (b i).1,by exact_mod_cast (b i).2.1⟩)
  have sub : univ.image f ⊆ pool.image (fun a : ℤ => (a : ℝ)) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨lo,hi,z,e⟩ := hit i
    obtain ⟨pos,_,a,c,m0,m1,m2⟩ := b i
    rw [e] at lo hi
    norm_num at hi
    have low : 0 < startZ i + z * stepZ i := by exact_mod_cast lo
    have high : startZ i + z * stepZ i < 906 := by exact_mod_cast hi
    have z0 : 0 ≤ z := by
      by_contra! hz
      have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) pos.le
      linarith
    have z2 : z ≤ 2 := by
      by_contra! hz
      have := mul_le_mul_of_nonneg_right (show 3 ≤ z by omega) pos.le
      linarith
    refine mem_image.mpr ⟨startZ i + z * stepZ i,?_,by push_cast; exact e.symm⟩
    interval_cases z
    · simpa using m0
    · simpa using m1
    · exact m2
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin,size] at le
  omega

end Phase
#print axioms Phase.seventeen

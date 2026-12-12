import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace Erdos650F3

open Finset

/-- A full rectangular family of affine combinations cannot fit in
a set of size at most three. -/
theorem affine_rectangle {X Y Z : Finset ℤ} {c d : ℤ}
    (hx : 2 ≤ X.card) (hy : 3 ≤ Y.card)
    (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ x ∈ X, ∀ y ∈ Y, c*x+d*y ∈ Z) :
    4 ≤ Z.card := by
  classical
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hxX⟩ := hX
  obtain ⟨z, hzX, hzx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x}) (t := X) (by simp; omega)
  have hne : z ≠ x := by simpa using hzx
  have hcz : c*x ≠ c*z := by
    intro he
    exact hne.symm ((mul_right_inj' hc).mp he)
  have aux : ∀ u ∈ X, ∀ v ∈ X, c*u < c*v → 4 ≤ Z.card := by
    intro u hu v hv huv
    let S := Y.image (fun y => c*u+d*y)
    have hinj : Function.Injective (fun y : ℤ => c*u+d*y) := by
      intro a b hab
      change c*u+d*a = c*u+d*b at hab
      apply (mul_right_inj' hd).mp
      omega
    have hS : S.card = Y.card := Finset.card_image_of_injective _ hinj
    have hsub : S ⊆ Z := by
      intro q hq
      obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hq
      exact h u hu y hyY
    have hSn : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hyY, hyEq⟩ := Finset.mem_image.mp (Finset.max'_mem S hSn)
    have hvZ := h v hv y hyY
    have hn : c*v+d*y ∉ S := by
      intro hm
      have hh := Finset.le_max' S _ hm
      omega
    have hIns : insert (c*v+d*y) S ⊆ Z := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hvZ
      · exact hsub hq
    have hcard := Finset.card_le_card hIns
    rw [Finset.card_insert_of_notMem hn, hS] at hcard
    omega
  rcases lt_or_gt_of_ne hcz with hlt | hgt
  · exact aux x hxX z hzX hlt
  · exact aux z hzX x hxX hgt

/-- Any two coordinates of an arithmetic triple determine the third. -/
theorem triples_bound (L M R : Finset ℤ) (T : Finset ((ℤ × ℤ) × ℤ))
    (h : ∀ t ∈ T, t.1.1 ∈ L ∧ t.1.2 ∈ M ∧ t.2 ∈ R ∧
      t.1.1 + t.2 = 2*t.1.2) :
    T.card ≤ L.card*M.card ∧ T.card ≤ M.card*R.card ∧
      T.card ≤ L.card*R.card := by
  classical
  constructor
  · rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t => t.1)
    · intro t ht
      exact Finset.mem_product.mpr ⟨(h t ht).1,(h t ht).2.1⟩
    · intro a ha b hb hab
      have h1 := (h a ha).2.2.2
      have h2 := (h b hb).2.2.2
      change a.1.1 + a.2 = 2*a.1.2 at h1
      change b.1.1 + b.2 = 2*b.1.2 at h2
      have hx := congrArg Prod.fst hab
      have hy := congrArg Prod.snd hab
      change a.1 = b.1 at hab
      change a.1.1 = b.1.1 at hx
      change a.1.2 = b.1.2 at hy
      exact Prod.ext hab (show a.2 = b.2 by omega)
  constructor
  · rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t => (t.1.2,t.2))
    · intro t ht
      exact Finset.mem_product.mpr ⟨(h t ht).2.1,(h t ht).2.2.1⟩
    · intro a ha b hb hab
      have h1 := (h a ha).2.2.2
      have h2 := (h b hb).2.2.2
      change a.1.1 + a.2 = 2*a.1.2 at h1
      change b.1.1 + b.2 = 2*b.1.2 at h2
      have hy := congrArg Prod.fst hab
      have hz := congrArg Prod.snd hab
      change a.1.2 = b.1.2 at hy
      change a.2 = b.2 at hz
      exact Prod.ext (Prod.ext (show a.1.1 = b.1.1 by omega) hy) hz
  · rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t => (t.1.1,t.2))
    · intro t ht
      exact Finset.mem_product.mpr ⟨(h t ht).1,(h t ht).2.2.1⟩
    · intro a ha b hb hab
      have h1 := (h a ha).2.2.2
      have h2 := (h b hb).2.2.2
      change a.1.1 + a.2 = 2*a.1.2 at h1
      change b.1.1 + b.2 = 2*b.1.2 at h2
      have hx := congrArg Prod.fst hab
      have hz := congrArg Prod.snd hab
      change a.1.1 = b.1.1 at hx
      change a.2 = b.2 at hz
      exact Prod.ext (Prod.ext hx (show a.1.2 = b.1.2 by omega)) hz

theorem no_six_arithmetic_triples (L M R : Finset ℤ)
    (T : Finset ((ℤ × ℤ) × ℤ))
    (h : ∀ t ∈ T, t.1.1 ∈ L ∧ t.1.2 ∈ M ∧ t.2 ∈ R ∧
      t.1.1 + t.2 = 2*t.1.2)
    (hcard : L.card + M.card + R.card = 8) : T.card < 6 := by
  classical
  by_contra! hT
  obtain ⟨hLM,hMR,hLR⟩ := triples_bound L M R T h
  have hcases : (L.card = 2 ∧ M.card = 3 ∧ R.card = 3) ∨
      (L.card = 3 ∧ M.card = 2 ∧ R.card = 3) ∨
      (L.card = 3 ∧ M.card = 3 ∧ R.card = 2) := by
    have hl : L.card ≤ 8 := by omega
    have hm : M.card ≤ 8 := by omega
    have hr : R.card ≤ 8 := by omega
    interval_cases L.card <;> interval_cases M.card <;>
      interval_cases R.card <;> omega
  have LMfull (hEq : L.card * M.card = 6) :
      ∀ x ∈ L, ∀ y ∈ M, 2*y-x ∈ R := by
    let f : ((ℤ × ℤ) × ℤ) → ℤ × ℤ := Prod.fst
    have hinj : Set.InjOn f (T : Set ((ℤ × ℤ) × ℤ)) := by
      intro a ha b hb hab
      have h1 := (h a ha).2.2.2
      have h2 := (h b hb).2.2.2
      change a.1.1 + a.2 = 2*a.1.2 at h1
      change b.1.1 + b.2 = 2*b.1.2 at h2
      have hx := congrArg Prod.fst hab
      have hy := congrArg Prod.snd hab
      change a.1 = b.1 at hab
      change a.1.1 = b.1.1 at hx
      change a.1.2 = b.1.2 at hy
      exact Prod.ext hab (show a.2 = b.2 by omega)
    have hsub : T.image f ⊆ L ×ˢ M := by
      intro p hp
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨(h t ht).1,(h t ht).2.1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_product, Finset.card_image_of_injOn hinj, hEq]
      exact hT)
    intro x hx y hy
    have hp : (x,y) ∈ T.image f := by
      rw [heq]
      exact Finset.mem_product.mpr ⟨hx,hy⟩
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hp
    have h1 := (h t ht).2.2.2
    have hx' := congrArg Prod.fst he
    have hy' := congrArg Prod.snd he
    have hz : 2*y-x = t.2 := by
      dsimp [f] at hx' hy'
      omega
    rw [hz]
    exact (h t ht).2.2.1
  have MRfull (hEq : M.card * R.card = 6) :
      ∀ y ∈ M, ∀ z ∈ R, 2*y-z ∈ L := by
    let f : ((ℤ × ℤ) × ℤ) → ℤ × ℤ := fun t => (t.1.2,t.2)
    have hinj : Set.InjOn f (T : Set ((ℤ × ℤ) × ℤ)) := by
      intro a ha b hb hab
      have h1 := (h a ha).2.2.2
      have h2 := (h b hb).2.2.2
      change a.1.1 + a.2 = 2*a.1.2 at h1
      change b.1.1 + b.2 = 2*b.1.2 at h2
      have hy := congrArg Prod.fst hab
      have hz := congrArg Prod.snd hab
      dsimp [f] at hy hz
      change a.1.2 = b.1.2 at hy
      change a.2 = b.2 at hz
      exact Prod.ext (Prod.ext (show a.1.1 = b.1.1 by omega) hy) hz
    have hsub : T.image f ⊆ M ×ˢ R := by
      intro p hp
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨(h t ht).2.1,(h t ht).2.2.1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_product, Finset.card_image_of_injOn hinj, hEq]
      exact hT)
    intro y hy z hz
    have hp : (y,z) ∈ T.image f := by
      rw [heq]
      exact Finset.mem_product.mpr ⟨hy,hz⟩
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hp
    have h1 := (h t ht).2.2.2
    have hy' := congrArg Prod.fst he
    have hz' := congrArg Prod.snd he
    have hx : 2*y-z = t.1.1 := by
      dsimp [f] at hy' hz'
      omega
    rw [hx]
    exact (h t ht).1
  rcases hcases with ⟨hl,hm,hr⟩ | ⟨hl,hm,hr⟩ | ⟨hl,hm,hr⟩
  · have hf := LMfull (by rw [hl,hm])
    have hh := affine_rectangle (X := L) (Y := M) (Z := R)
      (c := -1) (d := 2) (by omega) (by omega) (by decide) (by decide)
      (fun x hx y hy => by convert hf x hx y hy using 1; ring)
    omega
  · have hf := LMfull (by rw [hl,hm])
    have hh := affine_rectangle (X := M) (Y := L) (Z := R)
      (c := 2) (d := -1) (by omega) (by omega) (by decide) (by decide)
      (fun y hy x hx => by convert hf x hx y hy using 1; ring)
    omega
  · have hf := MRfull (by rw [hm,hr])
    have hh := affine_rectangle (X := R) (Y := M) (Z := L)
      (c := -1) (d := 2) (by omega) (by omega) (by decide) (by decide)
      (fun z hz y hy => by convert hf y hy z hz using 1; ring)
    omega

#print axioms affine_rectangle
#print axioms triples_bound
#print axioms no_six_arithmetic_triples
end Erdos650F3

/-
Verified standalone with Lean 4.35.0-rc2, mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55; strict check exit 0,
all three theorems standard axioms only. Repo pin 4.28.0 not tested.
Remaining: interval multiples and distinct selected-pair injection;
show any Hall-deficient nine-element set has an eight-point neighborhood
partitioned into three thirds with at least six distinct arithmetic triples
meeting all three thirds. Then no_six_arithmetic_triples gives contradiction.
Not a certificate of f₃ 9 = 9 yet.
-/

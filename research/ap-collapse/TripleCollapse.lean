import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

set_option warningAsError true
open scoped Pointwise
namespace Erdos650

/-- If all pairs of X and Y extend to an arithmetic progression with
third term in Z, the third set must have at least |X|+|Y|-1 points. -/
theorem ap_completion_card (X Y Z : Finset ℤ)
    (hx : X.Nonempty) (hy : Y.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y, 2*y-x ∈ Z) :
    X.card + Y.card ≤ Z.card + 1 := by
  let A := X.image (fun x => -x)
  let B := Y.image (fun y => 2*y)
  have hA : A.card = X.card :=
    Finset.card_image_of_injective _ (by intro a b hab; dsimp at hab; omega)
  have hB : B.card = Y.card :=
    Finset.card_image_of_injective _ (by intro a b hab; dsimp at hab; omega)
  have hsub : A+B ⊆ Z := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hb
    have hh := h x hx' y hy'
    convert hh using 1; omega
  have hcd := cauchy_davenport_of_isAddTorsionFree
    (hx.image (fun x => -x)) (hy.image (fun y => 2*y))
  change A.card + B.card - 1 ≤ (A+B).card at hcd
  rw [hA,hB] at hcd
  have hc := Finset.card_le_card hsub
  omega

/-- Every pair of coordinates determines the third. Six triples in
eight points would saturate an adjacent projection of size six. -/
theorem ap_triples_lt_six (L M R : Finset ℤ)
    (hcard : L.card + M.card + R.card ≤ 8)
    (l m r : Fin 6 → ℤ)
    (hl : ∀ i, l i ∈ L) (hm : ∀ i, m i ∈ M) (hr : ∀ i, r i ∈ R)
    (hap : ∀ i, l i + r i = 2 * m i)
    (hinj : Function.Injective (fun i => (l i, m i))) :
    False := by
  classical
  have hLM : Function.Injective (fun i => (l i,m i)) := hinj
  have hMR : Function.Injective (fun i => (r i,m i)) := by
    intro i j he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have h3 := hap i
    have h4 := hap j
    apply hinj
    exact Prod.ext (by dsimp at *; omega) h2
  have hLR : Function.Injective (fun i => (l i,r i)) := by
    intro i j he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have h3 := hap i
    have h4 := hap j
    apply hinj
    exact Prod.ext h1 (by dsimp at *; omega)
  have subLM : Finset.univ.image (fun i => (l i,m i)) ⊆ L ×ˢ M := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_product.mpr ⟨hl i,hm i⟩
  have subRM : Finset.univ.image (fun i => (r i,m i)) ⊆ R ×ˢ M := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_product.mpr ⟨hr i,hm i⟩
  have subLR : Finset.univ.image (fun i => (l i,r i)) ⊆ L ×ˢ R := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_product.mpr ⟨hl i,hr i⟩
  have cLM : (Finset.univ.image (fun i => (l i,m i))).card = 6 := by
    rw [Finset.card_image_of_injective _ hLM]
    simp
  have cRM : (Finset.univ.image (fun i => (r i,m i))).card = 6 := by
    rw [Finset.card_image_of_injective _ hMR]
    simp
  have cLR : (Finset.univ.image (fun i => (l i,r i))).card = 6 := by
    rw [Finset.card_image_of_injective _ hLR]
    simp
  have h1 := Finset.card_le_card subLM
  have h2 := Finset.card_le_card subRM
  have h3 := Finset.card_le_card subLR
  rw [cLM,Finset.card_product] at h1
  rw [cRM,Finset.card_product] at h2
  rw [cLR,Finset.card_product] at h3
  have hcases : (L.card*M.card=6 ∧ R.card ≤ 3) ∨
      (R.card*M.card=6 ∧ L.card ≤ 3) := by
    have hL : L.card ≤ 8 := by omega
    have hM : M.card ≤ 8 := by omega
    interval_cases L.card <;> interval_cases M.card <;> omega
  rcases hcases with ⟨he,hR⟩ | ⟨he,hL⟩
  · have heq := Finset.eq_of_subset_of_card_le subLM (by rw [cLM,Finset.card_product,he])
    have hcomp : ∀ x ∈ L, ∀ y ∈ M, 2*y-x ∈ R := by
      intro x hx y hy
      have hh : (x,y) ∈ L ×ˢ M := Finset.mem_product.mpr ⟨hx,hy⟩
      rw [← heq] at hh
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
      have hi1 := congrArg Prod.fst hi
      have hi2 := congrArg Prod.snd hi
      have he' := hap i
      have hz : 2*y-x = r i := by dsimp at *; omega
      rw [hz]
      exact hr i
    have hh := ap_completion_card L M R ⟨l 0,hl 0⟩ ⟨m 0,hm 0⟩ hcomp
    have hLc : L.card ≤ 8 := by omega
    interval_cases L.card <;> omega
  · have heq := Finset.eq_of_subset_of_card_le subRM (by rw [cRM,Finset.card_product,he])
    have hcomp : ∀ x ∈ R, ∀ y ∈ M, 2*y-x ∈ L := by
      intro x hx y hy
      have hh : (x,y) ∈ R ×ˢ M := Finset.mem_product.mpr ⟨hx,hy⟩
      rw [← heq] at hh
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
      have hi1 := congrArg Prod.fst hi
      have hi2 := congrArg Prod.snd hi
      have he' := hap i
      have hz : 2*y-x = l i := by dsimp at *; omega
      rw [hz]
      exact hl i
    have hh := ap_completion_card R M L ⟨r 0,hr 0⟩ ⟨m 0,hm 0⟩ hcomp
    have hRc : R.card ≤ 8 := by omega
    interval_cases R.card <;> omega

#print axioms ap_completion_card
#print axioms ap_triples_lt_six
end Erdos650

/-
Local replay: Lean 4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Warnings as errors; exit 0; both declarations use only standard axioms.
Repository-pinned Lean 4.28.0 compatibility requires CI.
This proves the complete finite AP projection contradiction, not f3 9 = 9.
Remaining exact bridge in research/f3-nine-650:
  from S.card=9 and (gamma3 N x S).card=8, construct six distinct
  good divisor APs with one coordinate in each third, then prove the
  three Finset cards sum to at most eight.
  The selected-pair bound still needs certification for actual multiples.
-/

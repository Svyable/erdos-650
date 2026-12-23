import Cuts
noncomputable section
open Finset
namespace Phase
variable {ι : Type} (x N : ℝ) (p d : ι → ℝ)

theorem two_cuts (hd : Function.Injective d) (h : ∀ i, 0 < d i ∧ d i ≤ N)
    (U : Finset ι) :
    8 * U.card ≤ (U.biUnion (menu x N p d)).card ^ 2 + 4 := by
  let A := U.biUnion (menu x N p d)
  let L := A.filter (· ≤ x+N)
  let B := A.filter (fun y => ¬ y ≤ x+N)
  let M := B.filter (· ≤ x+2*N)
  let R := B.filter (fun y => ¬ y ≤ x+2*N)
  have count : L.card + M.card + R.card = A.card := by
    have t : L.card + B.card = A.card := card_filter_add_card_filter_not _
    have u : M.card + R.card = B.card := card_filter_add_card_filter_not _
    omega
  have left : U.card ≤ L.card * M.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (edge p d (x+N)) _ (edge_inj p d hd _).injOn
    intro i hi
    obtain ⟨a,b⟩ := h i
    obtain ⟨l,r,_⟩ := cross (p i) (d i) (x+N) a
    let e := edge p d (x+N) i
    have v : e.1 ≤ x+N := l
    have w : x+N < e.2 := r
    have z : e.2 ≤ x+2*N := by change prev _ _ _ + _ ≤ _; linarith
    have first : e.1 ∈ A := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
      ⟨by simp [e],show e.1 < x+3*N by linarith⟩⟩
    have second : e.2 ∈ A := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
      ⟨by simp [e],show e.2 < x+3*N by linarith⟩⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨first,v⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨second,not_le.mpr w⟩,z⟩⟩
  let V := U.filter (fun i => d i < N)
  have one : U.card ≤ V.card + 1 := by
    have z : (U.filter (fun i => ¬ d i < N)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact hd (((h i).2.antisymm (not_lt.mp (mem_filter.mp hi).2)).trans
        ((h j).2.antisymm (not_lt.mp (mem_filter.mp hj).2)).symm)
    have t := card_filter_add_card_filter_not (s := U) (fun i => d i < N)
    dsimp [V]
    omega
  have right : V.card ≤ M.card * R.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (edge p d (x+2*N)) _ (edge_inj p d hd _).injOn
    intro i hi
    obtain ⟨ui,b⟩ := mem_filter.mp hi
    obtain ⟨l,r,_⟩ := cross (p i) (d i) (x+2*N) (h i).1
    let e := edge p d (x+2*N) i
    have v : e.1 ≤ x+2*N := l
    have w : x+2*N < e.2 := r
    have z : x+N < e.1 := by change _ < prev _ _ _; linarith
    have t : e.2 < x+3*N := by change prev _ _ _ + _ < _; linarith
    have first : e.1 ∈ A := mem_biUnion.mpr ⟨i,ui,mem_filter.mpr
      ⟨by simp [e],show e.1 < x+3*N by linarith⟩⟩
    have second : e.2 ∈ A := mem_biUnion.mpr ⟨i,ui,mem_filter.mpr ⟨by simp [e],t⟩⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨first,not_le.mpr z⟩,v⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨second,not_le.mpr (by change x+N < e.2; linarith)⟩,
        not_le.mpr w⟩⟩
  change 8 * U.card ≤ A.card ^ 2 + 4
  rw [← count]
  have am (l m r : ℕ) : 4*(l*m+m*r) ≤ (l+m+r)^2 := by
    suffices (4:ℤ)*(l*m+m*r) ≤ ((l:ℤ)+m+r)^2 by exact_mod_cast this
    nlinarith [sq_nonneg ((l : ℤ) + r - m)]
  have := am L.card M.card R.card
  omega

theorem through_nine (m : ℕ) (hm : m ≤ 9) : Good m := by
  intro x N _ p d hd h
  suffices hh : ∃ f, Function.Injective f ∧ ∀ i, f i ∈ menu x N p d i by
    obtain ⟨f,hf,mem⟩ := hh
    exact ⟨f,hf,fun i => sound x N p d h i _ (mem i)⟩
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro U
  have b := two_cuts x N p d hd h U
  have u : U.card ≤ m := by simpa using card_le_univ U
  by_contra! lt
  generalize (U.biUnion (menu x N p d)).card = n at b lt
  have : n ≤ 8 := by omega
  interval_cases n <;> norm_num at b <;> omega

end Phase
#print axioms Phase.two_cuts
#print axioms Phase.through_nine

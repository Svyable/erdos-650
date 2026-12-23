import Lower

noncomputable section
open Finset
namespace Phase

/-- A small set covering *every* eligible point of a subfamily. -/
def Obstruction (m : ℕ) : Prop :=
  ∃ (x N : ℝ) (p d : Fin m → ℝ) (U : Finset (Fin m)) (A : Finset ℝ),
    0 < N ∧ Function.Injective d ∧ (∀ i, 0 < d i ∧ d i ≤ N) ∧
    10 ≤ U.card ∧ A.card + 1 = U.card ∧ 8 * U.card ≤ A.card ^ 2 + 4 ∧
    ∀ i ∈ U, ∀ y, x < y → y < x + 3*N → Hit (p i) (d i) y → y ∈ A

theorem exact_obstruction (m : ℕ) : ¬ Good m ↔ Obstruction m := by
  classical
  constructor
  · intro bad
    by_contra no
    apply bad
    intro x N hN p d hd h
    let ok (i : Fin m) (y : ℝ) := x < y ∧ y < x+3*N ∧ Hit (p i) (d i) y
    have witnesses (U : Finset (Fin m)) :
        ∃ A : Finset ℝ, U.card ≤ A.card ∧ ∀ y ∈ A, ∃ i ∈ U, ok i y := by
      let B := U.biUnion (menu x N p d)
      have inside : ∀ y ∈ B, ∃ i ∈ U, ok i y := by
        intro y hy
        obtain ⟨i,hi,t⟩ := mem_biUnion.mp hy
        exact ⟨i,hi,sound x N p d h i y t⟩
      have bound := two_cuts x N p d hd h U
      change 8 * U.card ≤ B.card ^ 2 + 4 at bound
      by_cases le : U.card ≤ B.card
      · exact ⟨B,le,inside⟩
      have big : 10 ≤ U.card := by
        by_contra! v
        generalize B.card = n at le bound
        have : n ≤ 8 := by omega
        interval_cases n <;> norm_num at bound <;> omega
      suffices extend : ∀ t : ℕ, B.card ≤ t → t ≤ U.card →
          ∃ A : Finset ℝ, A.card = t ∧ ∀ y ∈ A, ∃ i ∈ U, ok i y by
        obtain ⟨A,e,v⟩ := extend U.card (by omega) le_rfl
        exact ⟨A,e.ge,v⟩
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => ⟨B,rfl,inside⟩
      | succ t ht ih =>
        intro lt
        obtain ⟨A,sz,sub⟩ := ih (by omega)
        have extra : ∃ y, y ∉ A ∧ ∃ i ∈ U, ok i y := by
          by_contra! none
          obtain ⟨V,hV,v⟩ := exists_subset_card_eq (show t+1 ≤ U.card from lt)
          have sq : 8 * V.card ≤ A.card ^ 2 + 4 := by
            have : B.card ^ 2 ≤ A.card ^ 2 := Nat.pow_le_pow_left (by omega) _
            omega
          have large : 10 ≤ V.card := by
            by_contra! q
            have l : A.card ≤ 8 := by omega
            generalize A.card = a at l sq sz
            interval_cases a <;> norm_num at sq <;> omega
          apply no
          refine ⟨x,N,p,d,V,A,hN,hd,h,large,by omega,sq,?_⟩
          intro i hi y a b c
          by_contra hy
          exact none y hy i (hV hi) ⟨a,b,c⟩
        obtain ⟨y,hy,w⟩ := extra
        refine ⟨insert y A,by rw [card_insert_of_notMem hy,sz],?_⟩
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact w
        · exact sub z hz
    choose W size sub using witnesses
    let S := univ.biUnion W
    let T (i : Fin m) := S.filter (ok i)
    have hall (U : Finset (Fin m)) : U.card ≤ (U.biUnion T).card := by
      apply (size U).trans
      apply card_le_card
      intro y hy
      obtain ⟨i,hi,v⟩ := sub U y hy
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_biUnion.mpr ⟨U,mem_univ _,hy⟩,v⟩⟩
    obtain ⟨f,inj,v⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
    exact ⟨f,inj,fun i => (mem_filter.mp (v i)).2⟩
  · rintro ⟨x,N,p,d,U,A,hN,hd,h,_,sz,_,cover⟩ good
    obtain ⟨f,inj,hf⟩ := good x N hN p d hd h
    have le : U.card ≤ A.card :=
      card_le_card_of_injOn f (fun i hi => cover i hi _ (hf i).1 (hf i).2.1 (hf i).2.2) inj.injOn
    omega
end Phase
#print axioms Phase.exact_obstruction

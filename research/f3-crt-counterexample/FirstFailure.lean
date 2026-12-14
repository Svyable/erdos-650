import OuterSlots
import FinalGadgets
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! The one outstanding graph exclusion is an explicit premise. -/
set_option autoImplicit false
namespace FirstFailure
open Finset Erdos650Three

def Excluded : Prop := ∀ (o N : ℤ) (D : Pool), D.card ≤ 16 → Circuit o N D → False

theorem full (h : Excluded) {m : ℕ} (hm : m ≤ 16) : Good m m := by
  classical
  intro N A sub size x hx
  let k := ⌊x⌋₊
  let t : A → Pool := fun a => hits k N (a.val : ℤ)
  have hall (U : Finset A) : U.card ≤ (U.biUnion t).card := by
    let f : A → ℤ := fun a => a.val
    have inj : Function.Injective f := by
      intro a b e
      apply Subtype.ext
      change (a.val : ℤ) = b.val at e
      exact_mod_cast e
    let D := U.image f
    have sz : D.card = U.card := card_image_of_injective _ inj
    have le : U.card ≤ m := by
      have c := card_le_univ U
      simpa [size] using c
    have bd (d : ℤ) (hd : d ∈ D) : 0 < d ∧ d ≤ (N : ℤ) := by
      obtain ⟨a,_,rfl⟩ := mem_image.mp hd
      obtain ⟨p,b⟩ := mem_Icc.mp (sub a.property)
      change 0 < (a.val : ℤ) ∧ (a.val : ℤ) ≤ N
      omega
    have cov : marks k N D ⊆ U.biUnion t := by
      intro z hz
      obtain ⟨d,hd,w⟩ := mem_biUnion.mp hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
      exact mem_biUnion.mpr ⟨a,ha,w⟩
    by_contra! lt
    have bad : (marks k N D).card < D.card := by have := card_le_card cov; omega
    obtain ⟨o,M,B,cap,c⟩ := extractCircuit bd bad
    exact h o M B (by omega) c
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let e : Fin m ≃ A := (Fintype.equivFinOfCardEq (show Fintype.card A = m by simpa using size)).symm
  have spec (i : Fin m) : 0 < g (e i) ∧ g (e i) < 3*(N : ℤ) ∧
      ((e i).val : ℤ) ∣ (k : ℤ)+g (e i) := hit.mp (hg (e i))
  let b := fun i => ((k : ℤ)+g (e i)).toNat
  have eq (i : Fin m) : (b i : ℤ) = (k : ℤ)+g (e i) :=
    Int.toNat_of_nonneg (by have := (spec i).1; omega)
  refine ⟨fun i => (e i).val,b,Subtype.val_injective.comp e.injective,?_,
    fun i => (e i).property,?_,?_⟩
  · intro i j hbij
    apply e.injective
    apply inj
    have := eq i
    have := eq j
    omega
  · intro i
    have lo : k+1 ≤ b i := by have := (spec i).1; have := eq i; omega
    have hi : b i < k+3*N := by have := (spec i).2.1; have := eq i; omega
    have l : (k : ℝ)+1 ≤ (b i : ℝ) := by exact_mod_cast lo
    have u : (b i : ℝ) < (k : ℝ)+3*(N : ℝ) := by exact_mod_cast hi
    have v : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
    exact ⟨lt_of_lt_of_le (Nat.lt_floor_add_one x) l,by linarith⟩
  · intro i
    have v : ((e i).val : ℤ) ∣ (b i : ℤ) := by rw [eq]; exact (spec i).2.2
    exact_mod_cast v

lemma bound {m r : ℕ} (g : Good m r) : r ≤ m := by
  obtain ⟨a,_,inj,_,ha,_,_⟩ :=
    g m (Finset.Icc 1 m) (fun _ h => h) (by simp) 1 (by norm_num)
  have sub : univ.image a ⊆ Icc 1 m := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ha i
  have c := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at c
  simpa using c

lemma lower {m r : ℕ} (g : Good m r) : r ≤ f3 m :=
  le_csSup (s := {j : ℕ | Good m j}) ⟨m, fun _ h => bound h⟩ g

theorem apex (h : Excluded) :
    (∀ m ≤ 16, f3 m = m) ∧ f3 17 = 16 ∧ IsLeast {m : ℕ | f3 m < m} 17 := by
  have eq (m : ℕ) (hm : m ≤ 16) : f3 m = m := by
    have g := full h hm
    exact le_antisymm (csSup_le (s := {j : ℕ | Good m j}) ⟨m,g⟩
      (fun _ hj => bound hj)) (lower g)
  have g : Good 17 16 := by
    intro N A sub sz x hx
    obtain ⟨B,s,c⟩ := exists_subset_card_eq (show 16 ≤ A.card by omega)
    obtain ⟨a,b,u,v,w,y,z⟩ := full h (le_refl 16) N B (s.trans sub) c x hx
    exact ⟨a,b,u,v,fun i => s (w i),y,z⟩
  refine ⟨eq,le_antisymm f3_seventeen_le_sixteen (lower g),f3_seventeen_lt,?_⟩
  intro m hm
  change f3 m < m at hm
  by_contra! a
  exact hm.ne (eq m (by omega))

end FirstFailure
#print axioms FirstFailure.full
#print axioms FirstFailure.apex

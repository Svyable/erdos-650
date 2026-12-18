import FinalGadgets
import PacketWindow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The only open premise is PacketSixteen.Coverage. This file consumes
the actual merged upper obstruction and the pinned definition of Good. -/
set_option autoImplicit false
namespace SixteenApex
open Erdos650Three Finset

theorem good_zero (m : ℕ) : Good m 0 := by
  intro N A _ _ x _
  exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem good_le {m r : ℕ} (h : Good m r) : r ≤ m := by
  obtain ⟨a, _b, ha, _hb, ham, _hwin, _hdvd⟩ :=
    h m (Finset.Icc 1 m) (fun _ hh => hh) (by simp) 1 (by norm_num)
  have hsub : Finset.univ.image a ⊆ Finset.Icc 1 m := by
    intro v hv
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hv
    exact ham i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin] at hcard
  simpa using hcard

theorem f3_le (m : ℕ) : Erdos650Three.f3 m ≤ m := by
  unfold Erdos650Three.f3
  exact csSup_le ⟨0, good_zero m⟩ (fun _r hr => good_le hr)


private theorem good_of_integer_matching {m : ℕ}
    (matchInt : ∀ (k N : ℤ) (D : Finset ℤ), D.card = m →
      (∀ a ∈ D, 0 < a ∧ a ≤ N) →
      ∃ f : D → ℤ, Function.Injective f ∧
        ∀ a : D, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a) :
    Good m m := by
  classical
  intro N A hA size x hx
  let D : Finset ℤ := A.image (fun a : ℕ => (a : ℤ))
  have castInj : Function.Injective (fun a : ℕ => (a : ℤ)) := by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    omega
  have ds : D.card = m := (card_image_of_injective _ castInj).trans size
  have bd (a : ℤ) (ha : a ∈ D) : 0 < a ∧ a ≤ (N : ℤ) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨l,r⟩ := mem_Icc.mp (hA hv)
    omega
  let k : ℤ := ⌊x⌋
  have lo : (k : ℝ) ≤ x := Int.floor_le x
  have hi : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have kp : 1 ≤ k := Int.le_floor.mpr (by simpa using hx)
  obtain ⟨f,inj,hf⟩ := matchInt k N D ds bd
  let e : Fin m ≃ D := (Fintype.equivFinOfCardEq (show Fintype.card D = m by rw [Fintype.card_coe,ds])).symm
  have pos (i : Fin m) := (bd _ (e i).property).1
  have fp (i : Fin m) : 0 < f (e i) := by have := (hf (e i)).1; omega
  refine ⟨fun i => (e i).val.toNat,fun i => (f (e i)).toNat,?_,?_,?_,?_,?_⟩
  · intro i j he
    apply e.injective
    apply Subtype.ext
    have := pos i
    have := pos j
    dsimp only at he
    omega
  · intro i j he
    apply e.injective
    apply inj
    have := fp i
    have := fp j
    dsimp only at he
    omega
  · intro i
    obtain ⟨v,hv,eq⟩ := mem_image.mp (e i).property
    change (e i).val.toNat ∈ A
    change (v : ℤ) = (e i).val at eq
    rw [←eq,Int.toNat_natCast]
    exact hv
  · intro i
    have p := fp i
    obtain ⟨l,r,_⟩ := hf (e i)
    have left : (k : ℝ)+1 ≤ ((f (e i)).toNat : ℝ) := by
      exact_mod_cast (show k+1 ≤ ((f (e i)).toNat : ℤ) by omega)
    have right : ((f (e i)).toNat : ℝ) < (k : ℝ)+3*N := by
      exact_mod_cast (show ((f (e i)).toNat : ℤ) < k+3*N by omega)
    exact ⟨hi.trans_le left,right.trans_le (by linarith)⟩
  · intro i
    have p := pos i
    have q := fp i
    have dvd : (((e i).val.toNat : ℕ) : ℤ) ∣ (((f (e i)).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg p.le,Int.toNat_of_nonneg q.le]
      exact (hf (e i)).2.2
    exact_mod_cast dvd

theorem good_of_coverage (cover : PacketSixteen.Coverage) {m : ℕ} (hm : m ≤ 16) :
    Good m m :=
  good_of_integer_matching (fun k N D ds bd =>
    PacketSixteen.matching_of_coverage cover k N D (by omega) bd)

theorem good_of_model_coverage {M m : ℕ} (hM : M ≤ 16)
    (cover : PacketSixteen.ModelCoverage M) (hm : m ≤ M) : Good m m :=
  good_of_integer_matching (fun k N D ds bd =>
    PacketSixteen.matching_of_model_coverage hM cover k N D (by omega) bd)

theorem exact_of_model_coverage {M m : ℕ} (hM : M ≤ 16)
    (cover : PacketSixteen.ModelCoverage M) (hm : m ≤ M) : f3 m = m := by
  refine le_antisymm (f3_le m) ?_
  exact le_csSup (show BddAbove {r : ℕ | Good m r} from
    ⟨m,fun _ hr => good_le hr⟩) (good_of_model_coverage hM cover hm)

theorem first_failure_of_model_coverage (cover : PacketSixteen.ModelCoverage 16) :
    IsLeast {m : ℕ | f3 m < m} 17 := by
  refine ⟨f3_seventeen_lt,?_⟩
  intro m h
  change f3 m < m at h
  by_contra! low
  exact h.ne (exact_of_model_coverage (by decide) cover (by omega))

theorem exact_of_coverage (cover : PacketSixteen.Coverage) {m : ℕ} (hm : m ≤ 16) :
    f3 m = m := by
  refine le_antisymm (f3_le m) ?_
  exact le_csSup (show BddAbove {r : ℕ | Good m r} from
    ⟨m,fun _ hr => good_le hr⟩) (good_of_coverage cover hm)

theorem first_failure_of_coverage (cover : PacketSixteen.Coverage) :
    IsLeast {m : ℕ | f3 m < m} 17 := by
  refine ⟨f3_seventeen_lt,?_⟩
  intro m h
  change f3 m < m at h
  by_contra! low
  exact h.ne (exact_of_coverage cover (by omega))

end SixteenApex
#print axioms SixteenApex.good_of_coverage
#print axioms SixteenApex.exact_of_coverage
#print axioms SixteenApex.first_failure_of_coverage
#print axioms SixteenApex.good_of_model_coverage
#print axioms SixteenApex.exact_of_model_coverage
#print axioms SixteenApex.first_failure_of_model_coverage

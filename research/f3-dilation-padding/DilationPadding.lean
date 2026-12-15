/-
  Erdős 650, open 3N window: dilation/padding downward implication.

  Question audited: does `f3 16 = 16` imply `f3 m = m` for every `m ≤ 16`,
  under the exact `f3` definitions already in this repository?

  Answer: yes.  In fact the implication is uniform in the top size:

      Good M M  →  m ≤ M  →  Good m m,
      f3 M = M  →  m ≤ M  →  f3 m = m.

  Why naive padding alone is NOT the proof: given `A ⊆ [1,N]`, `|A| = m < M`,
  there may be no room to add `M - m` distinct padding labels inside `[1,N]`
  (e.g. `A = {1,2}`, `N = 2`), and enlarging `N` to make room widens the
  window from `(x, x+3N)` to `(x, x+3N')`, so a matching for the padded set
  need not restrict to a matching in the original window.

  The repair is dilation first.  Dilate every original label by `D = M`:
  `a ↦ M*a`.  The dilated labels lie in `[1, M*N]`, and there is room to pad
  inside `[1, M*N]` because `M*N ≥ M` (for `m ≥ 1` we have `N ≥ 1`).
  Apply `Good M M` to the padded dilated set at the dilated offset `M*x`
  with window `(M*x, M*x + 3*(M*N))`.  The resulting label map is injective
  from `Fin M` into an `M`-element set, hence hits every dilated label.
  For a dilated label `M*a`, its matched value `b'` is divisible by `M*a`,
  in particular by `M`, so `b' = M*b` with `a ∣ b`; dividing the strict
  window inequalities by `M > 0` gives `x < b < x + 3*N`.  Padding labels
  are simply discarded; injectivity of the restricted value map is inherited.

  Definitions below are copied verbatim (statement text) from the three
  exact forms present on main:
  * `Erdos650Three.Good` / `Erdos650Three.f3`
    (`research/f3-triangles/F3Nine.lean`, also pinned in
    `research/f3-two-cut/PinnedDefinitions.lean`);
  * `Erdos650.f3` (`research/f3/F3Nine.lean`, copied in
    `research/f3-ten-missing-pairs/F3Nine.lean`);
  * `Erdos650Ten.HasMatching` / `Erdos650Ten.fScale`
    (`research/f3-two-cut/TenHall.lean`), used at scale `3`.
  The three are proved equal here, and the implication is proved for each.
  No claim `f3 16 = 16` itself is made: it is the hypothesis.
-/
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

set_option warningAsError true
set_option autoImplicit false

namespace Erdos650Three

def Good (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
  ∀ x : ℝ, 1 ≤ x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
    (∀ i, a i ∣ b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Good m r}

end Erdos650Three

namespace Erdos650

noncomputable def f3 (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m →
    ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
      (∀ i, a i ∣ b i)}

end Erdos650

namespace Erdos650Ten

def HasMatching (A : Finset ℕ) (x L : ℝ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, x < (b i : ℝ) ∧ (b i : ℝ) < x + L) ∧
    (∀ i, a i ∣ b i)

noncomputable def fScale (c : ℝ) (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (c * (N : ℝ)) r}

end Erdos650Ten

namespace Erdos650Dilation

open Erdos650Three

/-- The inline `Erdos650.f3` is definitionally the canonical `Good`-based `f3`. -/
theorem erdos650_f3_eq (m : ℕ) : Erdos650.f3 m = Erdos650Three.f3 m := rfl

/-- The scale-3 `fScale` form is the canonical `Good`-based `f3`. -/
theorem fScale_three_eq (m : ℕ) : Erdos650Ten.fScale 3 m = Erdos650Three.f3 m := by
  unfold Erdos650Ten.fScale Erdos650Three.f3
  congr 1
  ext r
  constructor
  · intro h N A hA hcard x hx
    obtain ⟨a, b, ha, hb, ham, hwin, hdvd⟩ :=
      h N A hcard (fun a ha => Finset.mem_Icc.mp (hA ha)) x hx
    exact ⟨a, b, ha, hb, ham, fun i => Set.mem_Ioo.mpr (hwin i), hdvd⟩
  · intro h N A hcard hA x hx
    obtain ⟨a, b, ha, hb, ham, hwin, hdvd⟩ :=
      h N A (fun a ha => Finset.mem_Icc.mpr (hA a ha)) hcard x hx
    exact ⟨a, b, ha, hb, ham, fun i => Set.mem_Ioo.mp (hwin i), hdvd⟩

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

/-- From `f3 M = M`, extract the perfect matching property `Good M M`.
    This uses that the admissible set is nonempty (`0`) and bounded (`≤ M`),
    so its supremum in `ℕ` is attained. -/
theorem good_self_of_f3_eq {M : ℕ} (h : Erdos650Three.f3 M = M) : Good M M := by
  have hmem : sSup {r : ℕ | Good M r} ∈ {r : ℕ | Good M r} :=
    Nat.sSup_mem ⟨0, good_zero M⟩ ⟨M, fun _r hr => good_le hr⟩
  have hgood : Good M (sSup {r : ℕ | Good M r}) := hmem
  unfold Erdos650Three.f3 at h
  rw [h] at hgood
  exact hgood

/-- **Dilation/padding, downward.**  A perfect matching property at size `M`
    implies it at every smaller size `m ≤ M`.  Dilate labels by `M`, pad
    inside `[1, M*N]`, match at offset `M*x`, restrict to dilated labels,
    divide matched values by `M`. -/
theorem good_downward {M m : ℕ} (hm : m ≤ M) (hM : Good M M) : Good m m := by
  classical
  intro N A hA hcard x hx
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hMpos : 0 < M := lt_of_lt_of_le hmpos hm
  -- `N ≥ 1`, since `A` is nonempty and `A ⊆ [1, N]`.
  have hN : 1 ≤ N := by
    have hne : A.Nonempty := Finset.nonempty_of_ne_empty (by
      intro hempty
      rw [hempty] at hcard
      simp at hcard
      omega)
    obtain ⟨a, ha⟩ := hne
    exact (Finset.mem_Icc.mp (hA ha)).1.trans (Finset.mem_Icc.mp (hA ha)).2
  -- Dilated labels.
  set B : Finset ℕ := A.image (fun a => M * a) with hBdef
  have hBcard : B.card = m := by
    rw [hBdef, Finset.card_image_of_injective _ (fun a b hab =>
      Nat.eq_of_mul_eq_mul_left hMpos hab), hcard]
  have hBsub : B ⊆ Finset.Icc 1 (M * N) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp (hA ha)
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hMpos ha1, Nat.mul_le_mul_left M haN⟩
  -- Room for padding inside `[1, M*N]`: `M*N ≥ M`.
  have hroom : M - m ≤ (Finset.Icc 1 (M * N) \ B).card := by
    rw [Finset.card_sdiff_of_subset hBsub, Nat.card_Icc]
    have hMN : M ≤ M * N := Nat.le_mul_of_pos_right M hN
    simp only [Nat.add_sub_cancel]
    omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hroom
  set A' : Finset ℕ := B ∪ P with hA'def
  have hdisj : Disjoint B P := by
    rw [Finset.disjoint_left]
    intro v hvB hvP
    exact (Finset.mem_sdiff.mp (hPsub hvP)).2 hvB
  have hA'card : A'.card = M := by
    rw [hA'def, Finset.card_union_of_disjoint hdisj, hBcard, hPcard]
    omega
  have hA'sub : A' ⊆ Finset.Icc 1 (M * N) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hBsub hv
    · exact (Finset.mem_sdiff.mp (hPsub hv)).1
  -- Match the padded dilated set at the dilated offset.
  have hx' : (1 : ℝ) ≤ (M : ℝ) * x := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
    calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (M : ℝ) * x := mul_le_mul hM1 hx (by norm_num) (by linarith)
  obtain ⟨a', b', ha'inj, hb'inj, ha'mem, hb'win, hdvd'⟩ :=
    hM (M * N) A' hA'sub hA'card ((M : ℝ) * x) hx'
  -- `a'` hits every label of `A'`: injective `Fin M → A'`, `|A'| = M`.
  have hsurj : ∀ y ∈ A', ∃ i, a' i = y := by
    have himg_sub : Finset.univ.image a' ⊆ A' := by
      intro v hv
      obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hv
      exact ha'mem i
    have himg_card : (Finset.univ.image a').card = A'.card := by
      rw [Finset.card_image_of_injective _ ha'inj, Finset.card_univ,
        Fintype.card_fin, hA'card]
    have himg_eq : Finset.univ.image a' = A' :=
      Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
    intro y hy
    have : y ∈ Finset.univ.image a' := himg_eq.symm ▸ hy
    obtain ⟨i, _hi, hi⟩ := Finset.mem_image.mp this
    exact ⟨i, hi⟩
  -- Enumerate `A`, and pick for each `a ∈ A` the index matched to `M * a`.
  let e : Fin m ≃ A :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  have hchoice : ∀ i : Fin m, ∃ j : Fin M, a' j = M * (e i).val := by
    intro i
    apply hsurj
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(e i).val, (e i).property, rfl⟩
  choose idx hidx using hchoice
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have h1 : M * (e i).val = M * (e j).val := by rw [← hidx i, ← hidx j, hij]
    have h2 : (e i).val = (e j).val := Nat.eq_of_mul_eq_mul_left hMpos h1
    exact e.injective (Subtype.ext h2)
  -- Matched values for dilated labels are divisible by `M`; divide them out.
  have hMdvd : ∀ i : Fin m, M ∣ b' (idx i) := by
    intro i
    have h1 : M * (e i).val ∣ b' (idx i) := by
      rw [← hidx i]; exact hdvd' (idx i)
    exact dvd_trans ⟨(e i).val, rfl⟩ h1
  refine ⟨fun i => (e i).val, fun i => b' (idx i) / M, ?_, ?_,
    fun i => (e i).property, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro i j hij
    apply hidx_inj
    apply hb'inj
    have hi := Nat.mul_div_cancel' (hMdvd i)
    have hj := Nat.mul_div_cancel' (hMdvd j)
    have hij' : b' (idx i) / M = b' (idx j) / M := hij
    rw [← hi, ← hj, hij']
  · intro i
    obtain ⟨hlo, hhi⟩ := hb'win (idx i)
    have hcast : ((b' (idx i) : ℕ) : ℝ) = (M : ℝ) * ((b' (idx i) / M : ℕ) : ℝ) := by
      have h' : ((b' (idx i) : ℕ) : ℝ) = ((M * (b' (idx i) / M) : ℕ) : ℝ) := by
        rw [Nat.mul_div_cancel' (hMdvd i)]
      push_cast at h'
      exact h'
    have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    constructor
    · rw [hcast] at hlo
      exact lt_of_mul_lt_mul_left hlo (le_of_lt hMreal)
    · rw [hcast] at hhi
      have hhi' : (M : ℝ) * ((b' (idx i) / M : ℕ) : ℝ)
          < (M : ℝ) * (x + 3 * (N : ℝ)) := by
        have hN' : ((M * N : ℕ) : ℝ) = (M : ℝ) * (N : ℝ) := by push_cast; ring
        rw [hN'] at hhi
        linarith [hhi]
      exact lt_of_mul_lt_mul_left hhi' (le_of_lt hMreal)
  · intro i
    have h1 : M * (e i).val ∣ b' (idx i) := by
      rw [← hidx i]; exact hdvd' (idx i)
    have h2 : M * (e i).val ∣ M * (b' (idx i) / M) := by
      rwa [Nat.mul_div_cancel' (hMdvd i)]
    exact (Nat.mul_dvd_mul_iff_left hMpos).mp h2

/-- **`f3` downward, uniform form.** -/
theorem f3_eq_of_le_of_f3_eq {M m : ℕ} (hm : m ≤ M)
    (h : Erdos650Three.f3 M = M) : Erdos650Three.f3 m = m := by
  apply le_antisymm (f3_le m)
  unfold Erdos650Three.f3
  exact le_csSup ⟨m, fun _r hr => good_le hr⟩
    (good_downward hm (good_self_of_f3_eq h))

/-- **The audited implication, canonical definition:**
    `f3 16 = 16` implies `f3 m = m` for every `m ≤ 16`. -/
theorem f3_eq_of_le_sixteen_of_f3_sixteen
    (h : Erdos650Three.f3 16 = 16) {m : ℕ} (hm : m ≤ 16) :
    Erdos650Three.f3 m = m :=
  f3_eq_of_le_of_f3_eq hm h

/-- Same implication for the inline `Erdos650.f3` definition. -/
theorem erdos650_f3_eq_of_le_sixteen_of_f3_sixteen
    (h : Erdos650.f3 16 = 16) {m : ℕ} (hm : m ≤ 16) :
    Erdos650.f3 m = m := by
  rw [erdos650_f3_eq] at h ⊢
  exact f3_eq_of_le_sixteen_of_f3_sixteen h hm

/-- Same implication for the scale form `Erdos650Ten.fScale 3`. -/
theorem fScale_three_eq_of_le_sixteen_of_f3_sixteen
    (h : Erdos650Ten.fScale 3 16 = 16) {m : ℕ} (hm : m ≤ 16) :
    Erdos650Ten.fScale 3 m = m := by
  rw [fScale_three_eq] at h ⊢
  exact f3_eq_of_le_sixteen_of_f3_sixteen h hm

#print axioms good_downward
#print axioms f3_eq_of_le_of_f3_eq
#print axioms f3_eq_of_le_sixteen_of_f3_sixteen
#print axioms erdos650_f3_eq_of_le_sixteen_of_f3_sixteen
#print axioms fScale_three_eq_of_le_sixteen_of_f3_sixteen

end Erdos650Dilation

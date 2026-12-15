import PinnedDefinitions
import LowerDirections
import HallDeficiency

namespace Erdos650Projection

open Erdos650Three

noncomputable def kitActualMenu (N : ℕ) (x : ℝ) (a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (⌈x + 3 * (N : ℝ)⌉₊ + 1)).filter
    (fun b => (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) ∧ a ∣ b)

theorem mem_kitActualMenu {N : ℕ} {x : ℝ} {a b : ℕ} :
    b ∈ kitActualMenu N x a ↔
      (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) ∧ a ∣ b := by
  classical
  unfold kitActualMenu
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    have hc : (b : ℝ) ≤ (⌈x + 3 * (N : ℝ)⌉₊ : ℝ) :=
      le_trans (le_of_lt h.1.2) (Nat.le_ceil _)
    exact Nat.lt_succ_of_le (by exact_mod_cast hc)

/-- Lower bound on the number of actual marks in a finite 3-AP kit. -/
def KitCostLower (K : ℕ → ℕ) : Prop :=
  ∀ (D A : Finset ℕ) (p : ℕ → ℕ),
    (∀ d ∈ D, 0 < d ∧ p d ∈ A ∧ (p d + d) ∈ A ∧ (p d + 2*d) ∈ A) →
    K D.card ≤ A.card

/-- A subadditive 3-AP kit cost bounded by identity with additive slack
`c` transfers to the strict-window problem with loss at most `c+1`.
The extra one accounts for the maximum label at the boundary. -/
theorem good_of_kit_cost (K : ℕ → ℕ) (hK : KitCostLower K)
    (hadd : ∀ a b, K (a+b) ≤ K a + K b) (c : ℕ) (hid : ∀ a, K a ≤ a+c)
    (m : ℕ) : Good m (K m - (c+1)) := by
  classical
  intro N A hAN hAc x hx
  let t (a : A) := kitActualMenu N x a
  let r := K m - (c+1)
  have hrm : r ≤ m := by have hm := hid m; dsimp [r]; omega
  have hhall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card + (m-r) := by
    intro s
    let S := s.image Subtype.val
    let T := s.biUnion t
    let S' := S.erase N
    have hs : S.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hsm : s.card ≤ m := by
      simpa [hAc] using Finset.card_le_univ s
    have hle : S'.card ≤ S.card := Finset.card_le_card (Finset.erase_subset _ _)
    have hlo : S.card ≤ S'.card + 1 := by
      by_cases hm : N ∈ S
      · simpa [S'] using (Finset.card_erase_add_one hm).symm.le
      · simp [S', Finset.erase_eq_of_notMem hm]
    have har : ∀ a ∈ S', 0 < a ∧ a < N := by
      intro a ha
      obtain ⟨han, has⟩ := Finset.mem_erase.mp ha
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp has
      obtain ⟨hpos,hle'⟩ := Finset.mem_Icc.mp (hAN b.property)
      exact ⟨by omega, lt_of_le_of_ne hle' han⟩
    have hcover : ∀ a ∈ S', ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) →
        a ∣ b → b ∈ T := by
      intro a ha b hb hd
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ha).2
      exact Finset.mem_biUnion.mpr ⟨u, hu, mem_kitActualMenu.mpr ⟨hb,hd⟩⟩
    have hx0 : 0 ≤ x := by linarith
    have hKB : K S'.card ≤ T.card := by
      apply hK S' T (Lower.first x)
      intro a ha
      obtain ⟨hp, hl⟩ := har a ha
      have hrow (j : ℕ) (hj : j < 3) : (Lower.first x a+j*a) ∈ T := by
        obtain ⟨hm, hd⟩ := Lower.first_three_mem hx0 hp hl j hj
        exact hcover a ha _ hm hd
      exact ⟨hp, by simpa using hrow 0 (by decide), by simpa using hrow 1 (by decide),
        hrow 2 (by decide)⟩
    have hsum : S'.card + (m-S'.card) = m := by omega
    have hbridge : K m ≤ K S'.card + K (m-S'.card) := by
      simpa only [hsum] using hadd S'.card (m-S'.card)
    have htail := hid (m-S'.card)
    change s.card ≤ T.card + (m-r)
    omega
  obtain ⟨s, hs, g, hginj, hg⟩ := hall_deficiency_matching t (m-r) hhall
  have hsr : r ≤ s.card := by
    simp [hAc] at hs
    omega
  have hsr' : r ≤ Fintype.card s := by simpa using hsr
  let e : Fin r ↪ s := (Fin.castLEEmb hsr').trans (Fintype.equivFin s).symm.toEmbedding
  refine ⟨fun i => ((e i : A) : ℕ), fun i => g (e i), ?_, hginj.comp e.injective, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  · intro i
    exact (e i : A).property
  · intro i
    exact (mem_kitActualMenu.mp (hg (e i))).1
  · intro i
    exact (mem_kitActualMenu.mp (hg (e i))).2

theorem f3_lower_of_kit_cost (K : ℕ → ℕ) (hK : KitCostLower K)
    (hadd : ∀ a b, K (a+b) ≤ K a + K b) (c : ℕ) (hid : ∀ a, K a ≤ a+c)
    (m : ℕ) : K m - (c+1) ≤ f3 m := by
  apply le_csSup
  · refine ⟨m, ?_⟩
    intro r hr
    have hr' : Good m r := hr
    obtain ⟨a, b, ha, hb, hm, hi, hd⟩ :=
      hr' m (Finset.Icc 1 m) (by rfl) (by simp) 1 (by norm_num)
    let a' : Fin r → (Finset.Icc 1 m : Finset ℕ) := fun i => ⟨a i, hm i⟩
    have ha' : Function.Injective a' := fun i j hij => ha (congrArg Subtype.val hij)
    have hc := Fintype.card_le_of_injective a' ha'
    simpa using hc
  · exact good_of_kit_cost K hK hadd c hid m

#print axioms good_of_kit_cost
#print axioms f3_lower_of_kit_cost

end Erdos650Projection

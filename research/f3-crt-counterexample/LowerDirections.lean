import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos650Three.Lower

noncomputable def first (x : ℝ) (a : ℕ) : ℕ := (⌊x/(a:ℝ)⌋₊ + 1) * a

theorem first_bounds {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 0 < a) :
    x < (first x a : ℝ) ∧ (first x a : ℝ) ≤ x + a := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have h0 : (0 : ℝ) ≤ x/a := div_nonneg hx haR.le
  have hf := (div_lt_iff₀ haR).mp (Nat.lt_floor_add_one (x/(a:ℝ)))
  have hg := (le_div_iff₀ haR).mp (Nat.floor_le h0)
  unfold first
  push_cast
  constructor
  · exact hf
  · nlinarith

theorem first_dvd (x : ℝ) (a : ℕ) : a ∣ first x a := by
  unfold first
  exact dvd_mul_left _ _

theorem first_three_mem {x : ℝ} (hx : 0 ≤ x) {a N : ℕ}
    (ha : 0 < a) (hN : a < N) :
    ∀ k : ℕ, k < 3 →
    ((first x a + k*a : ℕ) : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) ∧
      a ∣ first x a+k*a := by
  intro k hk
  have hb := first_bounds hx ha
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hNR : (a : ℝ) < N := by exact_mod_cast hN
  have hkr : (k : ℝ) ≤ 2 := by
    have : k ≤ 2 := by omega
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ k := by positivity
  refine ⟨⟨?_,?_⟩,dvd_add (first_dvd x a) (dvd_mul_left _ _)⟩
  · push_cast
    nlinarith [mul_nonneg hk0 haR.le]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right hkr haR.le]

theorem largestLabel_third_iff {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 0 < N) :
    ((first x N + 2*N : ℕ) : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) ↔
      (⌊x/(N:ℝ)⌋₊ : ℝ) < x/(N:ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hb := (first_bounds hx hN).1
  change x < _ ∧ _ < _ ↔ _
  push_cast
  constructor
  · intro h
    apply (lt_div_iff₀ hNp).2
    unfold first at h
    push_cast at h
    nlinarith [h.2]
  · intro h
    refine ⟨?_,?_⟩
    · linarith
    · have hh := (lt_div_iff₀ hNp).mp h
      unfold first
      push_cast
      nlinarith

theorem largestLabel_exact_two {N q : ℕ} (hN : 0 < N) (b : ℕ) :
    ((b : ℝ) ∈ Set.Ioo ((q*N : ℕ) : ℝ) ((q*N : ℕ)+(3*(N:ℝ)))) ∧ N ∣ b ↔
    b = (q+1)*N ∨ b = (q+2)*N := by
  have hr : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨⟨hl,hu⟩, ⟨k,rfl⟩⟩
    push_cast at hl hu
    have hlt : (q : ℝ) < k := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_right hn hr.le
      linarith
    have hgt : (k : ℝ) < q+3 := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_right hn hr.le
      nlinarith
    have hlt' : q < k := by exact_mod_cast hlt
    have hgt' : k < q+3 := by exact_mod_cast hgt
    rcases (show k=q+1 ∨ k=q+2 by omega) with rfl | rfl <;>
      simp [Nat.mul_comm]
  · rintro (rfl|rfl)
    all_goals
      refine ⟨⟨?_,?_⟩, dvd_mul_left _ _⟩ <;> push_cast <;> nlinarith

noncomputable def projPair (x : ℝ) (a : ℕ) : ℤ × ℤ :=
   ((first x a : ℤ)+2*(a:ℤ), (first x a : ℤ))

theorem projPair_diff (x : ℝ) (a : ℕ) :
    (projPair x a).1 - (projPair x a).2 = 2*(a:ℤ) := by
  unfold projPair
  dsimp
  omega

/-- A real open window yields a genuine sum-difference family: three small
projections and one injective direction. The mark cover may be arbitrarily large. -/
theorem actual_projection_family
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) :
    ∃ G : Finset (ℤ × ℤ), G.card = A.card ∧
      (G.image Prod.fst).card ≤ T.card ∧
      (G.image Prod.snd).card ≤ T.card ∧
      (G.image (fun p => p.1+p.2)).card ≤ T.card ∧
      Set.InjOn (fun p : ℤ×ℤ => p.1-p.2) (G : Set (ℤ×ℤ)) := by
  have hm : ∀ a ∈ A, ∀ k : ℕ, k < 3 → first x a + k*a ∈ T := by
    intro a ha k hk
    obtain ⟨hp,hl⟩ := hA a ha
    exact cover a ha _ (first_three_mem hx hp hl k hk).1 (first_three_mem hx hp hl k hk).2
  let G := A.image (projPair x)
  have hGin : Function.Injective (projPair x) := by
    intro a b h
    have he := congrArg (fun p : ℤ×ℤ => p.1-p.2) h
    change (projPair x a).1-(projPair x a).2 = (projPair x b).1-(projPair x b).2 at he
    rw [projPair_diff,projPair_diff] at he
    omega
  refine ⟨G, Finset.card_image_of_injective _ hGin, ?_, ?_, ?_, ?_⟩
  · have hs : G.image Prod.fst ⊆ T.image (fun n : ℕ => (n:ℤ)) := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨first x a + 2*a, hm a ha 2 (by decide), by simp [projPair]⟩
    exact (Finset.card_le_card hs).trans Finset.card_image_le
  · have hs : G.image Prod.snd ⊆ T.image (fun n : ℕ => (n:ℤ)) := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨first x a, by simpa using hm a ha 0 (by decide), rfl⟩
    exact (Finset.card_le_card hs).trans Finset.card_image_le
  · have hs : G.image (fun p => p.1+p.2) ⊆ T.image (fun n : ℕ => 2*(n:ℤ)) := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_image.mpr ⟨first x a+a, by simpa using hm a ha 1 (by decide), ?_⟩
      simp only [projPair, Nat.cast_add]
      omega
    exact (Finset.card_le_card hs).trans Finset.card_image_le
  · intro p hp q hq h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (show p ∈ G from hp)
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (show q ∈ G from hq)
    change (projPair x a).1-(projPair x a).2 = (projPair x b).1-(projPair x b).2 at h
    rw [projPair_diff,projPair_diff] at h
    have : a = b := by omega
    rw [this]

/-- The Katz–Tao three-projection bound in integral-exponent form. -/
def SumDifferenceBound : Prop :=
  ∀ (G : Finset (ℤ×ℤ)) (B : ℕ),
    (G.image Prod.fst).card ≤ B →
    (G.image Prod.snd).card ≤ B →
    (G.image (fun p => p.1+p.2)).card ≤ B →
    Set.InjOn (fun p : ℤ×ℤ => p.1-p.2) (G : Set (ℤ×ℤ)) →
    G.card ^ 6 ≤ B ^ 11

theorem actual_card_exponent_of_sumDifferenceBound
    (hKT : SumDifferenceBound)
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) :
    A.card ^ 6 ≤ T.card ^ 11 := by
  obtain ⟨G,hG,hf,hs,hSum,hInj⟩ := actual_projection_family x hx N A T hA cover
  rw [← hG]
  exact hKT G T.card hf hs hSum hInj

#print axioms actual_projection_family
#print axioms actual_card_exponent_of_sumDifferenceBound
#print axioms first_three_mem
#print axioms largestLabel_third_iff
#print axioms largestLabel_exact_two
end Erdos650Three.Lower

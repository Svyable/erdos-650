import FiniteMatchingExponent
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Exact transport of the four finite projections. Only the finite
configuration is encoded. The integer map need not be additive globally. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Erdos650Three
open Finset Real

variable {V : Type*} [AddCommGroup V]

/-- A single functional avoids all the forbidden hyperplanes. -/
private theorem avoid [Module ℚ V] (S : Finset V) :
    ∃ f : V →ₗ[ℚ] ℚ, ∀ v ∈ S, v ≠ 0 → f v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert v S _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases z : v = 0
    · subst v
      exact ⟨f,fun w hw ne => hf w ((mem_insert.mp hw).resolve_left ne) ne⟩
    let b := Module.Basis.ofVectorSpace ℚ V
    obtain ⟨i,hi⟩ : ∃ i, b.repr v i ≠ 0 := by
      by_contra! e
      exact z (b.repr.injective (by rw [map_zero]; exact Finsupp.ext e))
    let g := b.coord i
    have gv : g v ≠ 0 := hi
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert v S).image (fun w => -(f w) / g w))
    refine ⟨f+t • g,?_⟩
    intro w hw ne bad
    change f w + t * g w = 0 at bad
    by_cases zero : g w = 0
    · have mem := (mem_insert.mp hw).resolve_left (by intro h; subst w; contradiction)
      exact hf w mem ne (by simpa [zero] using bad)
    apply ht
    exact mem_image.mpr ⟨w,hw,(div_eq_iff zero).mpr (by linarith)⟩

theorem integer_model [Module ℚ V] (S : Finset V) :
    ∃ f : V → ℤ, Set.InjOn f S ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a+b=c → f a + f b = f c := by
  classical
  obtain ⟨g,hg⟩ := avoid ((S ×ˢ S).image (fun p => p.1-p.2))
  let D := ∏ x ∈ S, (g x).den
  have pos : (0:ℚ) < D := by
    exact_mod_cast (show 0 < D from prod_pos (fun _ _ => Rat.den_pos _))
  have lift (x : V) (hx : x ∈ S) : ∃ z : ℤ, (z:ℚ) = D * g x := by
    obtain ⟨k,hk⟩ := dvd_prod_of_mem (fun i => (g i).den) hx
    refine ⟨(k:ℤ) * (g x).num,?_⟩
    unfold D
    rw [hk]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  choose! f hf using lift
  refine ⟨f,?_,?_⟩
  · intro a ha b hb e
    have eq : (D:ℚ)*g a = D*g b := by rw [← hf a ha,← hf b hb,e]
    by_contra n
    have h := hg (a-b) (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩) (sub_ne_zero.mpr n)
    exact h (by rw [map_sub, mul_left_cancel₀ pos.ne' eq, sub_self])
  · intro a ha b hb c hc e
    have t : (f a:ℚ) + f b = f c := by
      rw [hf a ha,hf b hb,hf c hc,← mul_add,← map_add,e]
    exact_mod_cast t

/-- The complete finite size profile, in the order x, y, x+y, x-y. -/
noncomputable def sizes (G : Finset (V × V)) : ℕ × ℕ × ℕ × ℕ := by
  classical
  exact ((G.image Prod.fst).card,(G.image Prod.snd).card,
    (G.image fun p => p.1+p.2).card,(G.image fun p => p.1-p.2).card)

theorem sizes_transport {W : Type*} [AddCommGroup W] (G : Finset (V × V))
    (f : V → W) (S : Finset V) (inj : Set.InjOn f S)
    (add : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a+b=c → f a + f b = f c)
    (cover : ∀ p ∈ G, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1+p.2 ∈ S ∧ p.1-p.2 ∈ S) :
    ∃ H : Finset (W × W), sizes H = sizes G := by
  classical
  let F := fun p : V × V => (f p.1,f p.2)
  have eq (u : V × V → V) (v : W × W → W)
      (hu : ∀ p ∈ G, u p ∈ S) (hv : ∀ p ∈ G, v (F p) = f (u p)) :
      ((G.image F).image v).card = (G.image u).card := by
    have e : (G.image F).image v = (G.image u).image f := by
      rw [image_image,image_image]
      exact image_congr hv
    rw [e]
    apply card_image_of_injOn
    apply inj.mono
    exact fun _ h => by obtain ⟨p,hp,rfl⟩ := mem_image.mp h; exact hu p hp
  refine ⟨G.image F,?_⟩
  unfold sizes
  refine Prod.ext (eq Prod.fst Prod.fst (fun p hp => (cover p hp).1) (fun _ _ => rfl))
    (Prod.ext (eq Prod.snd Prod.snd (fun p hp => (cover p hp).2.1) (fun _ _ => rfl))
      (Prod.ext (eq (fun p => p.1+p.2) (fun p => p.1+p.2) (fun p hp => (cover p hp).2.2.1) ?_)
        (eq (fun p => p.1-p.2) (fun p => p.1-p.2) (fun p hp => (cover p hp).2.2.2) ?_)))
  · intro p hp
    obtain ⟨a,b,c,_⟩ := cover p hp
    exact (add _ a _ b _ c rfl)
  · intro p hp
    obtain ⟨a,b,_,d⟩ := cover p hp
    exact sub_eq_iff_eq_add.mpr (add _ d _ b _ a (sub_add_cancel _ _)).symm

theorem encode_sizes [Module ℚ V] (G : Finset (V × V)) :
    ∃ H : Finset (ℤ × ℤ), sizes H = sizes G := by
  classical
  let S := G.image Prod.fst ∪ G.image Prod.snd ∪
    G.image (fun p => p.1+p.2) ∪ G.image (fun p => p.1-p.2)
  obtain ⟨f,inj,add⟩ := integer_model S
  apply sizes_transport G f S inj add
  intro p hp
  simp only [S,mem_union]
  exact ⟨.inl (.inl (.inl (mem_image.mpr ⟨p,hp,rfl⟩))),
    .inl (.inl (.inr (mem_image.mpr ⟨p,hp,rfl⟩))),
    .inl (.inr (mem_image.mpr ⟨p,hp,rfl⟩)),.inr (mem_image.mpr ⟨p,hp,rfl⟩)⟩

theorem realize_sizes [Module ℚ V] [Nontrivial V] (G : Finset (ℤ × ℤ)) :
    ∃ H : Finset (V × V), sizes H = sizes G := by
  classical
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  let f := fun i : ℤ => (i:ℚ) • v
  have inj : Function.Injective f := by
    intro i j h
    have e : (i:ℚ) = j := by
      by_contra n
      exact smul_ne_zero (sub_ne_zero.mpr n) hv (by rw [sub_smul]; exact sub_eq_zero.mpr h)
    exact_mod_cast e
  let S := G.image Prod.fst ∪ G.image Prod.snd ∪
    G.image (fun p => p.1+p.2) ∪ G.image (fun p => p.1-p.2)
  apply sizes_transport G f S inj.injOn
  · rintro a _ b _ _ _ rfl
    simp [f,add_smul]
  intro p hp
  simp only [S,mem_union]
  exact ⟨.inl (.inl (.inl (mem_image.mpr ⟨p,hp,rfl⟩))),
    .inl (.inl (.inr (mem_image.mpr ⟨p,hp,rfl⟩))),
    .inl (.inr (mem_image.mpr ⟨p,hp,rfl⟩)),.inr (mem_image.mpr ⟨p,hp,rfl⟩)⟩

/-- Every finite profile occurs over exactly the same alphabets of sizes,
even for an infinite-dimensional nonzero rational vector space. -/
theorem profile_universality (V : Type*) [AddCommGroup V] [Module ℚ V] [Nontrivial V] :
    Set.range (sizes (V:=V)) = Set.range (sizes (V:=ℤ)) := by
  ext p
  constructor
  · rintro ⟨G,rfl⟩
    exact encode_sizes G
  · rintro ⟨G,rfl⟩
    exact realize_sizes G

/-- Standard sum-difference normalization, expressed in logs. Taking
r equal to the largest input projection gives the strongest test.
Zero and one differences impose no restriction on a positive exponent. -/
def SumDiff (V : Type*) [AddCommGroup V] (c : ℝ) : Prop :=
  0 < c ∧ ∀ p ∈ Set.range (sizes (V:=V)), ∀ r : ℕ,
    2 ≤ p.2.2.2 → p.1 ≤ r → p.2.1 ≤ r → p.2.2.1 ≤ r →
    log p.2.2.2 ≤ c * log r

/-- The real input formulation, with the four cardinalities written out. -/
theorem real_form (c : ℝ) :
    SumDiff ℝ c ↔ 0 < c ∧ ∀ G : Finset (ℝ × ℝ), ∀ r : ℕ,
      2 ≤ (G.image (fun p => p.1-p.2)).card →
      (G.image Prod.fst).card ≤ r → (G.image Prod.snd).card ≤ r →
      (G.image (fun p => p.1+p.2)).card ≤ r →
      log (G.image (fun p => p.1-p.2)).card ≤ c * log r := by
  have spec (G : Finset (ℝ × ℝ)) : sizes G =
      ((G.image Prod.fst).card,(G.image Prod.snd).card,
       (G.image fun p => p.1+p.2).card,(G.image fun p => p.1-p.2).card) := by
    unfold sizes
    congr 6
  refine and_congr_right fun _ => ?_
  constructor
  · intro h G
    have t := h _ ⟨G,rfl⟩
    rw [spec] at t
    exact t
  · rintro h _ ⟨G,rfl⟩
    rw [spec]
    exact h G

theorem sumDiff_iff (V : Type*) [AddCommGroup V] [Module ℚ V] [Nontrivial V]
    {c : ℝ} (hc : 0 < c) : SumDiff V c ↔ ProjectionBound (1/c) := by
  unfold SumDiff
  rw [profile_universality V, and_iff_right hc]
  have eq (d r : ℕ) (hd : 2 ≤ d) :
      log d ≤ c * log r ↔ 1/c ≤ log r / log d := by
    have hp : 0 < log d := log_pos (by exact_mod_cast (show 1 < d by omega))
    rw [div_le_div_iff₀ hc hp,one_mul,mul_comm c]
  have spec (G : Finset (ℤ × ℤ)) : sizes G =
      ((G.image Prod.fst).card,(G.image Prod.snd).card,
       (G.image fun p => p.1+p.2).card,(differences G).card) := by
    unfold sizes differences
    congr 6 <;> exact Subsingleton.elim _ _
  constructor
  · intro t G r hd a b s
    have q := t _ ⟨G,rfl⟩ r
    rw [spec] at q
    exact (eq _ _ hd).mp (q hd a b s)
  · rintro t _ ⟨G,rfl⟩ r hd a b s
    rw [spec] at hd a b s ⊢
    exact (eq _ _ hd).mpr (t G r hd a b s)

/-- A constant-one statement in both directions, with no limiting
error in the test on the matching side. -/
theorem real_sumDiff_iff_matching {c : ℝ} (hc : 0 < c) :
    SumDiff ℝ c ↔ ∀ m : ℕ, 2 ≤ m → 1/c ≤ log (f3 m) / log ((2*m-1 : ℕ) : ℝ) :=
  (sumDiff_iff ℝ hc).trans (projection_iff_signed_matching _)

theorem sumDiff_least (V : Type*) [AddCommGroup V] [Module ℚ V] [Nontrivial V] :
    IsLeast {c : ℝ | SumDiff V c} (1/kitExponent) := by
  have pos : 0 < kitExponent := lt_of_lt_of_le (by norm_num) kitExponent_ge
  constructor
  · apply (sumDiff_iff V (one_div_pos.mpr pos)).mpr
    rw [one_div_one_div]
    exact optimal_projection
  · intro c h
    have hc : 0 < c := h.1
    have t := projection_le ((sumDiff_iff V hc).mp h)
    rw [div_le_iff₀ hc] at t
    rw [div_le_iff₀ pos,mul_comm]
    exact t

theorem real_matching_duality :
    ∃ α : ℝ, 0 < α ∧
      Filter.Tendsto (fun m : ℕ => log (f3 m) / log m) Filter.atTop (nhds α) ∧
      IsLeast {c : ℝ | SumDiff ℝ c} (1/α) :=
  ⟨kitExponent,lt_of_lt_of_le (by norm_num) kitExponent_ge,f3_log_limit,sumDiff_least ℝ⟩

end Erdos650Three
#print axioms Erdos650Three.real_form
#print axioms Erdos650Three.integer_model
#print axioms Erdos650Three.profile_universality
#print axioms Erdos650Three.real_sumDiff_iff_matching
#print axioms Erdos650Three.sumDiff_least
#print axioms Erdos650Three.real_matching_duality

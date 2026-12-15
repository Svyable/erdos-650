import ProjectionExponent

/-!
# Exact transfer of three projections to torsion-free abelian groups

For a finite set of pairs in a torsion-free abelian group we preserve all
four cardinalities (two coordinates, sums and differences) over the integers.
This includes real pairs, without rounding or losses in the exponent.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

variable {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]

/-- On a finitely generated subgroup, a finite list of nonzero elements can
be kept nonzero by a single homomorphism into the integers. We use a total
function whose additivity is required only on the subgroup. -/
private theorem separate (S D : Finset A) :
    ∃ f : A → ℤ,
      (∀ x ∈ Submodule.span ℤ (S : Set A), ∀ y ∈ Submodule.span ℤ (S : Set A),
        f (x+y) = f x + f y) ∧
      ∀ x ∈ D, x ∈ Submodule.span ℤ (S : Set A) → x ≠ 0 → f x ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing D with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert a S _ ih =>
    rw [coe_insert]
    let H := Submodule.span ℤ (S : Set A)
    let K := Submodule.span ℤ (insert a (S : Set A))
    by_cases dep : ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ H
    · -- A single dilation takes the larger span into the old one.
      obtain ⟨q,hq,ha⟩ := dep
      have scale (x : A) (hx : x ∈ K) : q • x ∈ H := by
        obtain ⟨n,y,hy,rfl⟩ := Submodule.mem_span_insert.mp hx
        rw [smul_add,smul_comm q n]
        exact H.add_mem (H.smul_mem n ha) (H.smul_mem q hy)
      obtain ⟨g,hg,hsep⟩ := ih (D.image (q • ·))
      refine ⟨fun x => g (q • x),?_,?_⟩
      · intro x hx y hy
        dsimp only
        rw [smul_add]
        exact hg _ (scale x hx) _ (scale y hy)
      intro x hd hx hn
      refine hsep _ (mem_image_of_mem _ hd) (scale x hx) ?_
      exact (zsmul_right_injective hq).ne hn |>.trans_eq (smul_zero q)
    · -- A free new coordinate can be encoded above the old finite range.
      have coord (x : A) : ∃ n : ℤ, x ∈ K → x + n • a ∈ H := by
        by_cases hx : x ∈ K
        · obtain ⟨n,hn⟩ := Submodule.mem_span_insert'.mp hx
          exact ⟨n,fun _ => hn⟩
        exact ⟨0,fun h => (hx h).elim⟩
      choose n hn using coord
      let y (x : A) := x + n x • a
      have ny (x : A) (hx : x ∈ K) (z : A) (hz : z ∈ K) :
          n (x+z) = n x + n z ∧ y (x+z) = y x + y z := by
        have he : n (x+z) = n x + n z := by
          by_contra h
          refine dep ⟨n (x+z) - (n x + n z),sub_ne_zero.mpr h,?_⟩
          have hm := H.sub_mem (hn _ (K.add_mem hx hz)) (H.add_mem (hn _ hx) (hn _ hz))
          rw [add_add_add_comm x,add_sub_add_comm,sub_self,zero_add] at hm
          rwa [sub_smul,add_smul]
        exact ⟨he,by dsimp [y]; rw [he,add_smul,add_add_add_comm]⟩
      obtain ⟨g,hg,hsep⟩ := ih (D.image y)
      let B := D.sup (fun x => (g (y x)).natAbs) + 1
      refine ⟨fun x => g (y x) + (B : ℤ) * n x,?_,?_⟩
      · intro x hx z hz
        obtain ⟨he,hy⟩ := ny x hx z hz
        dsimp only
        rw [he,hy,hg _ (hn x hx) _ (hn z hz),mul_add,add_add_add_comm]
      intro x hd hx hne hzero
      dsimp only at hzero
      have hb : (g (y x)).natAbs < B :=
        Nat.lt_succ_of_le (le_sup (f := fun x => (g (y x)).natAbs) hd)
      have hx' : n x = 0 := by
        by_contra h
        have hmul : (B : ℤ) * n x = -g (y x) := by omega
        have hle := Nat.le_mul_of_pos_right B (Int.natAbs_pos.mpr h)
        have he := congrArg Int.natAbs hmul
        rw [Int.natAbs_mul, Int.natAbs_neg] at he
        change B * (n x).natAbs = _ at he
        omega
      have hy : y x = x := by simp [y,hx']
      apply hsep (y x) (mem_image_of_mem _ hd) (hn x hx) (by rwa [hy])
      simpa only [hx',mul_zero,add_zero] using hzero

/-- An additive integer model injective on any specified finite set. -/
theorem finite_integer_model (S : Finset A) :
    ∃ f : A → ℤ, Set.InjOn f (S : Set A) ∧
      ∀ x ∈ S, ∀ y ∈ S, f (x+y) = f x + f y ∧ f (x-y) = f x - f y := by
  classical
  obtain ⟨f,hf,hsep⟩ := separate S (image₂ (· - ·) S S)
  let H := Submodule.span ℤ (S : Set A)
  have mem (x : A) (hx : x ∈ S) : x ∈ H := Submodule.subset_span hx
  have sub (x : A) (hx : x ∈ S) (y : A) (hy : y ∈ S) : f (x-y) = f x - f y := by
    rw [eq_sub_iff_add_eq, ← hf _ (H.sub_mem (mem x hx) (mem y hy)) _ (mem y hy),
        sub_add_cancel]
  refine ⟨f,?_,fun x hx y hy => ⟨hf _ (mem x hx) _ (mem y hy),sub x hx y hy⟩⟩
  intro x hx y hy h
  by_contra hne
  apply hsep (x-y) (mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩)
    (H.sub_mem (mem x hx) (mem y hy)) (sub_ne_zero.mpr hne)
  rw [sub x hx y hy,h,sub_self]

variable {B : Type*} [AddCommGroup B] [DecidableEq B] [DecidableEq A]

/-- Two coordinate counts, sum count and difference count, in that order. -/
def projectionSizes {M : Type*} [AddCommGroup M] [DecidableEq M]
    (G : Finset (M × M)) : ℕ × ℕ × ℕ × ℕ :=
  ((G.image Prod.fst).card, (G.image Prod.snd).card,
    (G.image (fun z => z.1 + z.2)).card, (G.image (fun z => z.1 - z.2)).card)

omit [IsAddTorsionFree A] in
private theorem realize (G : Finset (A × A))
    (hm : ∀ S : Finset A, ∃ f : A → B, Set.InjOn f (S : Set A) ∧
      ∀ x ∈ S, ∀ y ∈ S, f (x+y) = f x + f y ∧ f (x-y) = f x - f y) :
    ∃ H : Finset (B × B), projectionSizes H = projectionSizes G := by
  let S := (G.image Prod.fst ∪ G.image Prod.snd) ∪
    (G.image (fun z => z.1 + z.2) ∪ G.image (fun z => z.1 - z.2))
  obtain ⟨f,hi,hf⟩ := hm S
  have hx (z : A × A) (hz : z ∈ G) : z.1 ∈ S :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem Prod.fst hz))
  have hy (z : A × A) (hz : z ∈ G) : z.2 ∈ S :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.snd hz))
  let T (z : A × A) := (f z.1, f z.2)
  have transfer (u : A × A → A) (v : B × B → B)
      (hu : ∀ z ∈ G, u z ∈ S) (hv : ∀ z ∈ G, v (T z) = f (u z)) :
      ((G.image T).image v).card = (G.image u).card := by
    have eq : (G.image T).image v = (G.image u).image f := by
      rw [image_image,image_image]
      exact image_congr hv
    rw [eq]
    exact card_image_of_injOn (hi.mono (show ↑(G.image u) ⊆ (S : Set A)
      from image_subset_iff.mpr hu))
  refine ⟨G.image T, ?_⟩
  unfold projectionSizes
  refine Prod.ext (transfer _ _ hx (fun _ _ => rfl)) (Prod.ext
    (transfer _ _ hy (fun _ _ => rfl)) (Prod.ext ?_ ?_))
  · exact transfer _ _ (fun z hz =>
      mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hz)))
      (fun z hz => (hf _ (hx z hz) _ (hy z hz)).1.symm)
  · exact transfer _ _ (fun z hz =>
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hz)))
      (fun z hz => (hf _ (hx z hz) _ (hy z hz)).2.symm)

/-- Exact transfer of all four sizes to the integers. -/
theorem realize_integer (G : Finset (A × A)) :
    ∃ H : Finset (ℤ × ℤ), projectionSizes H = projectionSizes G :=
  realize G finite_integer_model

theorem realize_from_integer (A : Type*) [AddCommGroup A] [IsAddTorsionFree A]
    [DecidableEq A] [Nontrivial A] (G : Finset (ℤ × ℤ)) :
    ∃ H : Finset (A × A), projectionSizes H = projectionSizes G := by
  obtain ⟨a,ha⟩ := exists_ne (0 : A)
  apply realize
  intro S
  refine ⟨fun n => n • a,Set.injOn_of_injective (smul_left_injective ℤ ha),?_⟩
  exact fun x _ y _ => ⟨add_smul x y a,sub_smul x y a⟩

/-- The three-projection inequality for one ambient abelian group. -/
def GroupProjectionBound (M : Type*) [AddCommGroup M] [DecidableEq M] (x : ℝ) : Prop :=
  ∀ (G : Finset (M × M)) (r : ℕ), 2 ≤ (G.image (fun z => z.1 - z.2)).card →
    (G.image Prod.fst).card ≤ r →
    (G.image Prod.snd).card ≤ r →
    (G.image (fun z => z.1 + z.2)).card ≤ r →
    x ≤ log r / log (G.image (fun z => z.1 - z.2)).card

omit [IsAddTorsionFree A] in
private theorem transfer_bound {x : ℝ}
    (h : ∀ G : Finset (A × A), ∃ H : Finset (B × B), projectionSizes H = projectionSizes G)
    (hb : GroupProjectionBound B x) : GroupProjectionBound A x := by
  intro G r
  obtain ⟨H,he⟩ := h G
  simp only [projectionSizes, Prod.mk.injEq] at he
  rw [← he.1,← he.2.1,← he.2.2.1,← he.2.2.2]
  exact hb H r

/-- The optimal exponent is independent of the nontrivial torsion-free
abelian group used as the ambient space. The bound holds at the optimum. -/
theorem group_projection_iff (M : Type*) [AddCommGroup M] [DecidableEq M]
    [IsAddTorsionFree M] [Nontrivial M] (x : ℝ) :
    GroupProjectionBound M x ↔ x ≤ kitExponent := by
  rw [← projection_iff]
  exact ⟨transfer_bound (realize_from_integer M),transfer_bound realize_integer⟩

theorem real_projection_iff (x : ℝ) :
    GroupProjectionBound ℝ x ↔ ProjectionBound x := by
  rw [group_projection_iff,projection_iff]

/-- The actual matching exponent equals the best uniform exponent for
real pairs. The same exponent works on every nontrivial torsion-free
abelian group, even if the group has infinite rank. -/
theorem matching_group_projection :
    ∃ α : ℝ, Filter.Tendsto (fun m : ℕ => log (f3 m) / log m) Filter.atTop (nhds α) ∧
      IsGreatest {x | GroupProjectionBound ℝ x} α ∧
      (∀ (M : Type*) [AddCommGroup M] [DecidableEq M] [IsAddTorsionFree M] [Nontrivial M],
        IsGreatest {x | GroupProjectionBound M x} α) ∧
      6/11 ≤ α ∧ α ≤ log 6 / log 20 ∧ α < 3/5 := by
  refine ⟨kitExponent,f3_log_limit,?_,?_,f3_growth.2⟩
  · exact ⟨(group_projection_iff ℝ _).mpr le_rfl, fun _ hx => (group_projection_iff ℝ _).mp hx⟩
  intro M _ _ _ _
  exact ⟨(group_projection_iff M _).mpr le_rfl, fun _ hx => (group_projection_iff M _).mp hx⟩

end Erdos650Three
#print axioms Erdos650Three.finite_integer_model
#print axioms Erdos650Three.realize_integer
#print axioms Erdos650Three.realize_from_integer
#print axioms Erdos650Three.group_projection_iff
#print axioms Erdos650Three.real_projection_iff
#print axioms Erdos650Three.matching_group_projection

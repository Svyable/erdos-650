import KitDigits

/-!
# The optimal three-projection exponent is the open 3N matching exponent

The statement uses arbitrary finite sets of signed pairs. Repeated differences
are allowed and counted once. Restricting to two or more distinct differences
merely avoids division by the logarithm of one.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

def differences (G : Finset (ℤ × ℤ)) := G.image (fun z => z.1 - z.2)

/-- For m distinct differences and all three projections of size ≤ r,
the exact uniform inequality is m^x ≤ r, expressed logarithmically. -/
def ProjectionBound (x : ℝ) : Prop :=
  ∀ (G : Finset (ℤ × ℤ)) (r : ℕ), 2 ≤ (differences G).card →
    (G.image Prod.fst).card ≤ r →
    (G.image Prod.snd).card ≤ r →
    (G.image (fun z => z.1 + z.2)).card ≤ r →
    x ≤ log r / log (differences G).card

/-- A signed pair contributes the progression 2y, x+y, 2x.
Two independent shifts make all starts and gaps nonnegative. -/
theorem digitKit_of_projections (G : Finset (ℤ × ℤ)) (r : ℕ)
    (h : (differences G).Nonempty)
    (hx : (G.image Prod.fst).card ≤ r)
    (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1 + z.2)).card ≤ r) :
    Nonempty (DigitKit r (differences G).card) := by
  classical
  let Y := G.image Prod.snd
  have hg : G.Nonempty := Finset.Nonempty.of_image h
  let a := Y.min' (hg.image Prod.snd)
  let b := (differences G).min' h
  let g (w : ℤ) := (w-b).toNat
  let E := (differences G).image g
  let U := Y.image (fun y => (2*(y-a)).toNat)
  let V := (G.image (fun z => z.1 + z.2)).image (fun s => (s-2*a-b).toNat)
  let W := (G.image Prod.fst).image (fun x => (2*(x-a-b)).toNat)
  have he : E.card = (differences G).card := by
    apply card_image_of_injOn
    intro u hu v hv huv
    have hu' : b ≤ u := min'_le _ _ hu
    have hv' : b ≤ v := min'_le _ _ hv
    dsimp only [g] at huv
    omega
  have witness (d : ℕ) (hd : d ∈ E) :
      ∃ s : ℕ, s ∈ U ∧ s+d ∈ V ∧ s+2*d ∈ W := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    have hgap : b ≤ w := min'_le _ _ hw
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
    have hY : y ∈ Y := mem_image.mpr ⟨(x,y),hxy,rfl⟩
    have hal : a ≤ y := min'_le _ _ hY
    refine ⟨(2*(y-a)).toNat,mem_image.mpr ⟨y,hY,rfl⟩,?_,?_⟩
    · refine mem_image.mpr ⟨x+y,mem_image.mpr ⟨(x,y),hxy,rfl⟩,?_⟩
      dsimp [g] at *
      omega
    · refine mem_image.mpr ⟨x,mem_image.mpr ⟨(x,y),hxy,rfl⟩,?_⟩
      dsimp [g] at *
      omega
  have all (d : ℕ) : ∃ s : ℕ, d ∈ E → s ∈ U ∧ s+d ∈ V ∧ s+2*d ∈ W := by
    by_cases hd : d ∈ E
    · obtain ⟨s,hs'⟩ := witness d hd
      exact ⟨s,fun _ => hs'⟩
    exact ⟨0,fun h' => (hd h').elim⟩
  choose start hstart using all
  exact ⟨⟨E.sup id + 1, Nat.succ_pos _, U, V, W, E, start,
    card_image_le.trans hy,card_image_le.trans hs,card_image_le.trans hx,he,
    fun d hd => ⟨Nat.lt_succ_of_le (le_sup (f := id) hd), hstart d hd⟩⟩⟩

theorem optimal_projection : ProjectionBound kitExponent := by
  intro G r hm hx hy hs
  have h : (differences G).Nonempty := card_pos.mp (by omega)
  obtain ⟨H⟩ := digitKit_of_projections G r h hx hy hs
  have hg : G.Nonempty := Finset.Nonempty.of_image h
  exact H.exponent ((card_pos.mpr (hg.image Prod.fst)).trans_le hx) hm

theorem projection_le {x : ℝ} (h : ProjectionBound x) : x ≤ kitExponent := by
  unfold kitExponent
  refine le_csInf ⟨_,2,le_rfl,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  obtain ⟨A,⟨D,p,hD,hp⟩,ha⟩ := K_hit n
  let pair (d : ℕ) : ℤ × ℤ := ((p d : ℤ)+2*(d:ℤ), (p d : ℤ))
  let G := D.image pair
  have hg : (differences G).card = n := by
    unfold differences G
    rw [image_image,card_image_of_injective, hD]
    intro a b he
    dsimp [pair] at he
    omega
  suffices x ≤ log (K n) / log (differences G).card by simpa only [hg] using this
  apply h G (K n) (by omega)
  · have hu : G.image Prod.fst ⊆ A.image Nat.cast := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨_,(hp d hd).2.2.2,by simp [pair]⟩
    exact (card_le_card hu).trans (card_image_le.trans ha.le)
  · have hu : G.image Prod.snd ⊆ A.image Nat.cast := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨_,(hp d hd).2.1,rfl⟩
    exact (card_le_card hu).trans (card_image_le.trans ha.le)
  · have hu : G.image (fun z => z.1+z.2) ⊆ A.image (fun a : ℕ => 2*(a:ℤ)) := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨_,(hp d hd).2.2.1,by dsimp [pair]; ring⟩
    exact (card_le_card hu).trans (card_image_le.trans ha.le)

/-- A variational characterization with no unspecified constants or losses. -/
theorem projection_iff (x : ℝ) : ProjectionBound x ↔ x ≤ kitExponent := by
  refine ⟨projection_le, fun hx G r hm ha hb hc => ?_⟩
  exact hx.trans (optimal_projection G r hm ha hb hc)

theorem matching_projection :
    ∃ α : ℝ, Filter.Tendsto (fun m : ℕ => log (f3 m) / log m) Filter.atTop (nhds α) ∧
      IsGreatest {x | ProjectionBound x} α ∧ 6/11 ≤ α ∧ α ≤ log 6 / log 20 ∧ α < 3/5 :=
  ⟨kitExponent,f3_log_limit,⟨optimal_projection,fun _ hx => projection_le hx⟩,f3_growth.2⟩

end Erdos650Three
#print axioms Erdos650Three.digitKit_of_projections
#print axioms Erdos650Three.optimal_projection
#print axioms Erdos650Three.projection_iff
#print axioms Erdos650Three.matching_projection

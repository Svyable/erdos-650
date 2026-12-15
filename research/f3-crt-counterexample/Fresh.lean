import ProjectionExponent

/-!
# Extending a finite three-projection pattern

If the number of differences exceeds the coordinate budget, some sum
differs from the largest first coordinate plus the smallest second
coordinate. A smaller sum extends the upper extreme of the differences.
A larger sum extends the lower extreme after swapping coordinates.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset

/-- After possibly interchanging coordinates, a fresh difference can be
added without enlarging the first coordinate or the sum projection. -/
theorem fresh_pair (G : Finset (ℤ × ℤ)) (r : ℕ)
    (hm : r < (differences G).card)
    (hx : (G.image Prod.fst).card ≤ r)
    (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1 + z.2)).card ≤ r) :
    ∃ H : Finset (ℤ × ℤ), (differences H).card = (differences G).card ∧
      (H.image Prod.fst).card ≤ r ∧ (H.image Prod.snd).card ≤ r ∧
      (H.image (fun z => z.1 + z.2)).card ≤ r ∧
      ∃ a b : ℤ, a ∈ H.image Prod.fst ∧ a+b ∈ H.image (fun z => z.1+z.2) ∧
        a-b ∉ differences H := by
  have hg : G.Nonempty := Finset.Nonempty.of_image
    (show (differences G).Nonempty from card_pos.mp (by omega))
  let x := (G.image Prod.fst).max' (hg.image Prod.fst)
  let y := (G.image Prod.snd).min' (hg.image Prod.snd)
  have hi (z : ℤ × ℤ) (hz : z ∈ G) : z.1 ≤ x :=
    le_max' _ _ (mem_image_of_mem Prod.fst hz)
  have lo (z : ℤ × ℤ) (hz : z ∈ G) : y ≤ z.2 :=
    min'_le _ _ (mem_image_of_mem Prod.snd hz)
  have ne : ∃ z ∈ G, z.1+z.2 ≠ x+y := by
    by_contra! he
    have sub : differences G ⊆ (G.image Prod.fst).image (fun u => 2*u-(x+y)) := by
      intro d hd
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
      exact mem_image.mpr ⟨z.1,mem_image_of_mem Prod.fst hz,by have := he z hz; omega⟩
    exact hm.not_ge ((card_le_card sub).trans (card_image_le.trans hx))
  obtain ⟨z,hz,hn⟩ := ne
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨G,rfl,hx,hy,hs,x,z.1+z.2-x,max'_mem _ _,?_,?_⟩
    · exact mem_image.mpr ⟨z,hz,by omega⟩
    intro hd
    obtain ⟨w,hw,he⟩ := mem_image.mp hd
    have := hi w hw
    have := lo w hw
    omega
  let H := G.image Prod.swap
  have hd : differences H = (differences G).image (fun d => -d) := by
    unfold differences H
    rw [image_image,image_image]
    apply image_congr
    intro w _
    exact (neg_sub w.1 w.2).symm
  have hf : H.image Prod.fst = G.image Prod.snd := by
    unfold H
    rw [image_image]
    rfl
  have he : H.image Prod.snd = G.image Prod.fst := by
    unfold H
    rw [image_image]
    rfl
  have ha : H.image (fun w => w.1 + w.2) = G.image (fun w => w.1 + w.2) := by
    unfold H
    rw [image_image]
    exact image_congr (fun w _ => add_comm w.2 w.1)
  refine ⟨H,?_,by rwa [hf],by rwa [he],by rwa [ha],y,z.1+z.2-y,?_,?_,?_⟩
  · rw [hd,card_image_of_injective _ (by intro a b h; exact neg_injective h)]
  · rw [hf]
    exact min'_mem _ _
  · rw [ha]
    exact mem_image.mpr ⟨z,hz,by omega⟩
  rw [hd]
  intro hm'
  obtain ⟨d,hd',hneg⟩ := mem_image.mp hm'
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd'
  have := hi w hw
  have := lo w hw
  omega

end Erdos650Three
#print axioms Erdos650Three.fresh_pair

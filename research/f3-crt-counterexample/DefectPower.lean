import ProjectionExponent

/-!
# Tensor products and one exceptional position

The scalar encoding only needs to separate the differences. Starting from
one extra difference whose first entry and sum already occur, we place its
pair in any one of n+1 positions. The first and sum projections stay within
the original pure powers. Interchanging the roles of the endpoints in a
second copy distributes the cost of the exceptional position evenly.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset

private abbrev Board := Finset (ℤ × ℤ)
private abbrev sums (G : Board) := G.image (fun z => z.1 + z.2)
private def code (B : ℤ) (p : ℤ × ℤ) := p.1 + B * p.2
private def joinDigits (B : ℤ) (X Y : Finset ℤ) := (X ×ˢ Y).image (code B)
private def joinPairs (B : ℤ) (G F : Board) : Board :=
  (G ×ˢ F).image (fun z => (z.1.1 + B * z.2.1, z.1.2 + B * z.2.2))

private def separates (B : ℤ) (D : Finset ℤ) :=
  ∀ u v : ℤ × ℤ, u.1 ∈ D → v.1 ∈ D → code B u = code B v → u = v

private theorem radix (D : Finset ℤ) : ∃ B : ℤ, separates B D := by
  let E := insert (0 : ℤ) D
  have hn : E.Nonempty := ⟨0,mem_insert_self _ _⟩
  let B := E.max' hn - E.min' hn + 1
  have mono (u v : ℤ × ℤ) (hu : u.1 ∈ D) (hv : v.1 ∈ D)
      (h : u.2 < v.2) : code B u < code B v := by
    have h₁ := le_max' E u.1 (mem_insert_of_mem hu)
    have h₂ := min'_le E v.1 (mem_insert_of_mem hv)
    have h₃ := min'_le E u.1 (mem_insert_of_mem hu)
    have hB : 0 ≤ B := by unfold B; omega
    have step := mul_le_mul_of_nonneg_left (show u.2 + 1 ≤ v.2 by omega) hB
    rw [mul_add,mul_one] at step
    have hwidth : u.1 < v.1 + B := by unfold B; omega
    unfold code
    omega
  refine ⟨B, ?_⟩
  intro u v hu hv he
  rcases lt_trichotomy u.2 v.2 with h|h|h
  · exact ((mono u v hu hv h).ne he).elim
  · unfold code at he
    rw [h] at he
    exact Prod.ext (add_right_cancel he) h
  · exact ((mono v u hv hu h).ne he.symm).elim

private theorem joined (B : ℤ) (G F : Board) (f : ℤ × ℤ → ℤ)
    (h : ∀ u v : ℤ × ℤ, f (u.1+B*v.1, u.2+B*v.2) = f u + B*f v) :
    (joinPairs B G F).image f = joinDigits B (G.image f) (F.image f) := by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    exact mem_image.mpr ⟨(f u,f v),mem_product.mpr ⟨mem_image.mpr ⟨u,hu,rfl⟩,
      mem_image.mpr ⟨v,hv,rfl⟩⟩, (h u v).symm⟩
  · intro hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    change a ∈ G.image f at ha
    change b ∈ F.image f at hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩, h u v⟩

private theorem joinedX (B : ℤ) (G F : Board) :
    (joinPairs B G F).image Prod.fst = joinDigits B (G.image Prod.fst) (F.image Prod.fst) :=
  joined B G F Prod.fst (fun _ _ => rfl)

private theorem joinedY (B : ℤ) (G F : Board) :
    (joinPairs B G F).image Prod.snd = joinDigits B (G.image Prod.snd) (F.image Prod.snd) :=
  joined B G F Prod.snd (fun _ _ => rfl)

private theorem joinedS (B : ℤ) (G F : Board) :
    sums (joinPairs B G F) = joinDigits B (sums G) (sums F) :=
  joined B G F (fun z => z.1+z.2) (by intros; dsimp; ring)

private theorem joinedD (B : ℤ) (G F : Board) :
    differences (joinPairs B G F) = joinDigits B (differences G) (differences F) :=
  joined B G F (fun z => z.1-z.2) (by intros; dsimp; ring)

private theorem digit_bound (B : ℤ) (X Y : Finset ℤ) :
    (joinDigits B X Y).card ≤ X.card * Y.card :=
  card_image_le.trans (card_product X Y).le

private theorem digit_exact {B : ℤ} {D : Finset ℤ} (hB : separates B D)
    (X Y : Finset ℤ) (hx : X ⊆ D) : (joinDigits B X Y).card = X.card * Y.card := by
  unfold joinDigits
  rw [card_image_of_injOn,card_product]
  intro u hu v hv he
  exact hB u v (hx (mem_product.mp hu).1) (hx (mem_product.mp hv).1) he

/-- Tensor two arbitrary finite sets of integer pairs without losing differences. -/
theorem projection_tensor (G F : Finset (ℤ × ℤ)) :
    ∃ H : Finset (ℤ × ℤ), (differences H).card = (differences G).card*(differences F).card ∧
      (H.image Prod.fst).card ≤ (G.image Prod.fst).card*(F.image Prod.fst).card ∧
      (H.image Prod.snd).card ≤ (G.image Prod.snd).card*(F.image Prod.snd).card ∧
      (H.image (fun z => z.1 + z.2)).card ≤
        (G.image (fun z => z.1 + z.2)).card*(F.image (fun z => z.1 + z.2)).card := by
  obtain ⟨B,hB⟩ := radix (differences G)
  refine ⟨joinPairs B G F, ?_, ?_, ?_, ?_⟩
  · rw [joinedD]
    exact digit_exact hB _ _ (Subset.refl _)
  · rw [joinedX]; exact digit_bound _ _ _
  · rw [joinedY]; exact digit_bound _ _ _
  · change (sums (joinPairs B G F)).card ≤ _
    rw [joinedS]; exact digit_bound _ _ _

/-- Tensor with the transpose. Both endpoints now have the same budget. -/
theorem projection_square (G : Finset (ℤ × ℤ)) :
    ∃ H : Finset (ℤ × ℤ), (differences H).card = (differences G).card^2 ∧
      (H.image Prod.fst).card ≤ (G.image Prod.fst).card*(G.image Prod.snd).card ∧
      (H.image Prod.snd).card ≤ (G.image Prod.fst).card*(G.image Prod.snd).card ∧
      (H.image (fun z => z.1 + z.2)).card ≤ (G.image (fun z => z.1 + z.2)).card^2 := by
  let F := G.image Prod.swap
  have hd : (differences F).card = (differences G).card := by
    have he : differences F = (differences G).image Neg.neg := by
      unfold differences F
      rw [image_image,image_image]
      apply image_congr
      intro z _
      exact (neg_sub _ _).symm
    rw [he,card_image_of_injective _ neg_injective]
  have hx : F.image Prod.fst = G.image Prod.snd :=
    show (G.image Prod.swap).image Prod.fst = G.image (Prod.fst ∘ Prod.swap) from image_image
  have hy : F.image Prod.snd = G.image Prod.fst :=
    show (G.image Prod.swap).image Prod.snd = G.image (Prod.snd ∘ Prod.swap) from image_image
  have hs : sums F = sums G := by
    unfold sums F
    rw [image_image]
    apply image_congr
    intro z _
    exact add_comm _ _
  obtain ⟨H,h₁,h₂,h₃,h₄⟩ := projection_tensor G F
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · rw [pow_two, h₁, hd]
  · rwa [hx] at h₂
  · rwa [hy,mul_comm] at h₃
  · change (sums H).card ≤ (sums G).card * (sums F).card at h₄
    rw [hs, ← pow_two] at h₄
    exact h₄

private theorem join_mono (B : ℤ) {X Y X' Y' : Finset ℤ} (hx : X ⊆ X') (hy : Y ⊆ Y') :
    joinDigits B X Y ⊆ joinDigits B X' Y' :=
  image_subset_image (product_subset_product hx hy)

private theorem defect_count {B e : ℤ} {D : Finset ℤ} (he : e ∉ D)
    (hB : separates B (insert e D)) (X Y : Finset ℤ) :
    (joinDigits B D X ∪ joinDigits B {e} Y).card = D.card * X.card + Y.card := by
  have h₁ : D ⊆ insert e D := subset_insert _ _
  have h₂ : {e} ⊆ insert e D := singleton_subset_iff.mpr (mem_insert_self _ _)
  have hdis : Disjoint (joinDigits B D X) (joinDigits B {e} Y) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,hvu⟩ := mem_image.mp hz'
    have hud := (mem_product.mp hu).1
    have hve := (mem_product.mp hv).1
    have hvu' := hB v u (h₂ hve) (h₁ hud) hvu
    rw [hvu'] at hve
    exact he ((mem_singleton.mp hve) ▸ hud)
  rw [card_union_of_disjoint hdis, digit_exact hB D X h₁, digit_exact hB {e} Y h₂,
      card_singleton, one_mul]

/-- Simultaneously construct the pure power P and the one-defect power H.
The first and sum projections of H are subsets of their counterparts in P. -/
private theorem defect_stage (G : Board) (r : ℕ)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (sums G).card ≤ r) (a b : ℤ) (ha : a ∈ G.image Prod.fst)
    (hab : a+b ∈ sums G) (hd : a-b ∉ differences G) (n : ℕ) :
    ∃ P H : Board,
      (differences P).card = (differences G).card^(n+1) ∧
      (P.image Prod.fst).card ≤ r^(n+1) ∧
      (P.image Prod.snd).card ≤ r^(n+1) ∧
      (sums P).card ≤ r^(n+1) ∧
      (differences H).card = (n+1)*(differences G).card^n ∧
      H.image Prod.fst ⊆ P.image Prod.fst ∧
      (H.image Prod.snd).card ≤ (n+1)*r^n ∧
      sums H ⊆ sums P := by
  induction n with
  | zero =>
    refine ⟨G,{(a,b)},by simp,by simpa using hx,by simpa using hy,
      by simpa using hs,?_,?_,?_,?_⟩
    · simp [differences]
    · simpa using ha
    · simp
    · simpa [sums] using hab
  | succ n ih =>
    obtain ⟨P,H,hP,hxP,hyP,hsP,hH,hxH,hyH,hsH⟩ := ih
    let E : Board := {(a,b)}
    obtain ⟨B,hB⟩ := radix (insert (a-b) (differences G))
    refine ⟨joinPairs B G P, joinPairs B G H ∪ joinPairs B E P,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [joinedD, digit_exact hB _ _ (subset_insert _ _), hP, pow_succ' _ (n+1)]
    · rw [joinedX, pow_succ' _ (n+1)]
      exact (digit_bound _ _ _).trans (Nat.mul_le_mul hx hxP)
    · rw [joinedY, pow_succ' _ (n+1)]
      exact (digit_bound _ _ _).trans (Nat.mul_le_mul hy hyP)
    · rw [joinedS, pow_succ' _ (n+1)]
      exact (digit_bound _ _ _).trans (Nat.mul_le_mul hs hsP)
    · have hE : differences E = {a-b} := by simp [differences,E]
      rw [show differences (joinPairs B G H ∪ joinPairs B E P) =
        differences (joinPairs B G H) ∪ differences (joinPairs B E P) from image_union _ _,
        joinedD, joinedD, hE, defect_count hd hB, hH, hP]
      ring
    · rw [image_union, joinedX, joinedX, joinedX]
      exact union_subset (join_mono B (Subset.refl _) hxH)
        (join_mono B (by simpa [E] using ha) (Subset.refl _))
    · rw [image_union, joinedY, joinedY]
      have hE : (E.image Prod.snd).card = 1 := by simp [E]
      refine (card_union_le _ _).trans ((Nat.add_le_add
        ((digit_bound _ _ _).trans (Nat.mul_le_mul hy hyH))
        ((digit_bound _ _ _).trans (Nat.mul_le_mul hE.le hyP))).trans ?_)
      exact le_of_eq (by ring)
    · rw [show sums (joinPairs B G H ∪ joinPairs B E P) =
        sums (joinPairs B G H) ∪ sums (joinPairs B E P) from image_union _ _,
        joinedS, joinedS, joinedS]
      exact union_subset (join_mono B (Subset.refl _) hsH)
        (join_mono B (by simpa [E,sums] using hab) (Subset.refl _))

/-- An extra difference can be placed at any one of n+1 positions while
increasing only the second projection budget. -/
theorem defect_power (G : Finset (ℤ × ℤ)) (r : ℕ) (_hm : 2 ≤ (differences G).card)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1 + z.2)).card ≤ r) (a b : ℤ)
    (ha : a ∈ G.image Prod.fst) (hab : a+b ∈ G.image (fun z => z.1 + z.2))
    (hd : a-b ∉ differences G) (n : ℕ) :
    ∃ H : Finset (ℤ × ℤ), (differences H).card = (n+1)*(differences G).card^n ∧
      (H.image Prod.fst).card ≤ r^(n+1) ∧
      (H.image Prod.snd).card ≤ (n+1)*r^n ∧
      (H.image (fun z => z.1 + z.2)).card ≤ r^(n+1) := by
  obtain ⟨P,H,_,hxP,_,hsP,hH,hxH,hyH,hsH⟩ := defect_stage G r hx hy hs a b ha hab hd n
  exact ⟨H,hH,(card_le_card hxH).trans hxP,hyH,(card_le_card hsH).trans hsP⟩

end Erdos650Three

#print axioms Erdos650Three.projection_tensor
#print axioms Erdos650Three.projection_square
#print axioms Erdos650Three.defect_power

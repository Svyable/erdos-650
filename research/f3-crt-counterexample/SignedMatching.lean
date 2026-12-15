import KatzTao
import KitLowerApex

/-!
# Signed differences in strict open 3N windows

A nonempty set containing progressions of d distinct positive differences
yields 2d+1 signed differences, including the diagonal. The resulting
bound for every neighborhood passes to matchings without additive loss.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Erdos650Projection

/-- Use both orientations and a diagonal pair. -/
theorem signed_progression_bound (D T : Finset ℕ) (p : ℕ → ℕ) (ht : T.Nonempty)
    (hp : ∀ a ∈ D, 0 < a ∧ p a ∈ T ∧ p a + a ∈ T ∧ p a + 2*a ∈ T) :
    (2*D.card+1)^6 ≤ T.card^11 := by
  obtain ⟨t,ht⟩ := ht
  let P := D.image (fun a : ℕ => (a : ℤ))
  let Q := D.image (fun a : ℕ => -(a : ℤ))
  let E := insert (0 : ℤ) (P ∪ Q)
  have hP : ∀ z ∈ P, 0 < z := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact_mod_cast (hp a ha).1
  have hQ : ∀ z ∈ Q, z < 0 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have := (hp a ha).1
    omega
  have hd : Disjoint P Q := disjoint_left.mpr fun z hz h => lt_asymm (hP z hz) (hQ z h)
  have he0 : (0 : ℤ) ∉ P ∪ Q := by
    intro h
    rcases mem_union.mp h with h | h
    · exact lt_irrefl _ (hP _ h)
    · exact lt_irrefl _ (hQ _ h)
  have he : E.card = 2*D.card+1 := by
    have hc : P.card = D.card := card_image_of_injective _ (by intro a b h; dsimp at h; omega)
    have hc' : Q.card = D.card := card_image_of_injective _ (by intro a b h; dsimp at h; omega)
    rw [show E = insert 0 (P ∪ Q) from rfl,card_insert_of_notMem he0,
      card_union_of_disjoint hd,hc,hc']
    omega
  let c (z : ℤ) : ℤ := if z = 0 then t else (p z.natAbs : ℤ) + z.natAbs
  let edge (z : ℤ) := (c z + z, c z - z)
  let G := E.image edge
  have hdiff (z : ℤ) : (edge z).1 - (edge z).2 = 2*z := by dsimp [edge]; omega
  have hg : G.card = 2*D.card+1 := by
    refine (card_image_of_injective _ ?_).trans he
    intro a b h
    have := congrArg (fun e : ℤ × ℤ => e.1 - e.2) h
    change (edge a).1 - (edge a).2 = (edge b).1 - (edge b).2 at this
    rw [hdiff,hdiff] at this
    omega
  let U := T.image (fun a : ℕ => (a : ℤ))
  let W := T.image (fun a : ℕ => 2*(a : ℤ))
  have hmem (z : ℤ) (hz : z ∈ E) :
      (edge z).1 ∈ U ∧ (edge z).2 ∈ U ∧ (edge z).1 + (edge z).2 ∈ W := by
    rcases mem_insert.mp hz with rfl | hz
    · simp only [edge,c,↓reduceIte,add_zero,sub_zero]
      exact ⟨mem_image.mpr ⟨t,ht,rfl⟩,mem_image.mpr ⟨t,ht,rfl⟩,mem_image.mpr ⟨t,ht,by omega⟩⟩
    rcases mem_union.mp hz with h | h
    · have ne := (hP z h).ne'
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨_,h1,h2,h3⟩ := hp a ha
      simp only [edge,c,ne,↓reduceIte,Int.natAbs_natCast]
      exact ⟨mem_image.mpr ⟨_,h3,by omega⟩,mem_image.mpr ⟨_,h1,by omega⟩,
        mem_image.mpr ⟨_,h2,by omega⟩⟩
    · have ne := (hQ z h).ne
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨_,h1,h2,h3⟩ := hp a ha
      simp only [edge,c,ne,↓reduceIte,Int.natAbs_neg,Int.natAbs_natCast]
      exact ⟨mem_image.mpr ⟨_,h1,by omega⟩,mem_image.mpr ⟨_,h3,by omega⟩,
        mem_image.mpr ⟨_,h2,by omega⟩⟩
  rw [← hg]
  apply Lower.KT.sumDifferenceBound
  · refine (card_le_card (t := U) ?_).trans card_image_le
    intro x hx
    obtain ⟨_,hp',rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp'
    exact (hmem z hz).1
  · refine (card_le_card (t := U) ?_).trans card_image_le
    intro x hx
    obtain ⟨_,hp',rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp'
    exact (hmem z hz).2.1
  · refine (card_le_card (t := W) ?_).trans card_image_le
    intro x hx
    obtain ⟨_,hp',rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp'
    exact (hmem z hz).2.2
  · intro a ha b hb h
    obtain ⟨u,_,rfl⟩ := mem_image.mp (show a ∈ G from ha)
    obtain ⟨v,_,rfl⟩ := mem_image.mp (show b ∈ G from hb)
    change (edge u).1 - (edge u).2 = (edge v).1 - (edge v).2 at h
    rw [hdiff,hdiff] at h
    exact congrArg edge (by omega)

private lemma diagonal (m : ℕ) : (2*m-1)^6 ≤ m^11 := by
  by_cases h : 3 ≤ m
  · calc
      _ ≤ (2*m)^6 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = m^6 * 2^6 := by ring
      _ ≤ m^6 * m^5 := Nat.mul_le_mul_left _ (le_trans (by decide : 2^6 ≤ 3^5)
        (Nat.pow_le_pow_left h _))
      _ = m^11 := by ring
  · rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> decide

/-- Passing from a neighborhood of s labels to a full matching with m−s
additional slots preserves the power bound. -/
private lemma extend {s m t : ℕ} (hs : s ≤ m) (ht : (2*s-1)^6 ≤ t^11) :
    (2*m-1)^6 ≤ (t + (m-s))^11 := by
  by_cases h : s ≤ t
  · exact (diagonal m).trans (Nat.pow_le_pow_left (by omega) _)
  have hp : 0 < t := by
    by_contra! hn
    have hp : 0 < (2*s-1)^6 := Nat.pow_pos (by omega)
    rw [show t = 0 by omega] at ht
    norm_num at ht
    omega
  let k := m-s
  have hstep : 2*m-1 = 2*s-1 + 2*k := by dsimp [k]; omega
  have hr : (2*m-1)*t ≤ (2*s-1)*(t+k) := by
    rw [hstep,add_mul,mul_add,show 2*k*t = 2*t*k by ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 2*t ≤ 2*s-1 by omega)) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 6) hp)
  calc
    (2*m-1)^6*t^6 = ((2*m-1)*t)^6 := (mul_pow _ _ _).symm
    _ ≤ ((2*s-1)*(t+k))^6 := Nat.pow_le_pow_left hr _
    _ = (2*s-1)^6*(t+k)^6 := mul_pow _ _ _
    _ ≤ t^11*(t+k)^6 := Nat.mul_le_mul_right _ ht
    _ = (t^6*(t+k)^6)*t^5 := by ring
    _ ≤ (t^6*(t+k)^6)*(t+k)^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    _ = (t+k)^11*t^6 := by ring


/-- Least integer r with r^11 at least (2m−1)^6. -/
noncomputable def signedRank (m : ℕ) : ℕ := sInf {r : ℕ | (2*m-1)^6 ≤ r^11}

theorem good_signedRank (m : ℕ) : Good m (signedRank m) := by
  classical
  intro N A hAN hAc x hx
  let t (a : A) := kitActualMenu N x a
  let r := signedRank m
  have hrm : r ≤ m := Nat.sInf_le (s := {u : ℕ | (2*m-1)^6 ≤ u^11}) (diagonal m)
  have hhall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card + (m-r) := by
    intro s
    by_cases sn : s.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp sn]
      simp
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

    have tne : T.Nonempty := by
      obtain ⟨a,ha⟩ := sn
      obtain ⟨hp,hl⟩ := mem_Icc.mp (hAN a.property)
      have hp' : 0 < a.val := hp
      obtain ⟨h₁,h₂⟩ := Lower.first_bounds hx0 hp'
      have h₃ : (a.val : ℝ) ≤ N := by exact_mod_cast hl
      have h₄ : 0 < (a.val : ℝ) := by exact_mod_cast hp'
      exact ⟨Lower.first x a, mem_biUnion.mpr ⟨a,ha,
        mem_kitActualMenu.mpr ⟨⟨h₁,by linarith⟩,Lower.first_dvd x a⟩⟩⟩
    have hKB : (2*S'.card+1)^6 ≤ T.card^11 := by
      apply signed_progression_bound S' T (Lower.first x) tne
      intro a ha
      obtain ⟨hp, hl⟩ := har a ha
      have hrow (j : ℕ) (hj : j < 3) : (Lower.first x a+j*a) ∈ T := by
        obtain ⟨hm, hd⟩ := Lower.first_three_mem hx0 hp hl j hj
        exact hcover a ha _ hm hd
      exact ⟨hp, by simpa using hrow 0 (by decide), by simpa using hrow 1 (by decide),
        hrow 2 (by decide)⟩

    have bound : (2*s.card-1)^6 ≤ T.card^11 :=
      (Nat.pow_le_pow_left (by omega : 2*s.card-1 ≤ 2*S'.card+1) 6).trans hKB
    have hr : r ≤ T.card+(m-s.card) :=
      Nat.sInf_le (s := {u : ℕ | (2*m-1)^6 ≤ u^11}) (extend hsm bound)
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


/-- The factor 2 accounts for the two orientations, the subtraction of
one for the possibly exceptional label N and the added diagonal. -/
theorem f3_signed_power (m : ℕ) : (2*m-1)^6 ≤ (f3 m)^11 := by
  have hex : {r : ℕ | (2*m-1)^6 ≤ r^11}.Nonempty := ⟨m,diagonal m⟩
  have h : (2*m-1)^6 ≤ (signedRank m)^11 := Nat.sInf_mem hex
  refine h.trans (Nat.pow_le_pow_left ?_ 11)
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

  · exact good_signedRank m

end Erdos650Three
#print axioms Erdos650Three.signed_progression_bound
#print axioms Erdos650Three.good_signedRank
#print axioms Erdos650Three.f3_signed_power

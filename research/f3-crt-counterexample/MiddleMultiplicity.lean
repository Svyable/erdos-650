import SingleMiddle
import FiveTerms

/-! The two consecutive triples of a label with exactly two middle hits
use opposite halves. Three or more hits pay the signed five-term cost. -/
set_option autoImplicit false
namespace Erdos650Three
open Real Finset Lower

private theorem double_mean {u v x y t : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu' : u ≤ x^2) (hv' : v ≤ y^2) (hs : 2*x+2*y ≤ t) :
    (35934/10000:ℝ)^44 * max ((u*v)^6*(v*v)^5) ((u*v)^10*(v*v)) ≤ t^44 := by
  rcases hx.eq_or_lt with e|hx
  · have hz : u = 0 := by nlinarith
    simpa [hz] using (show 0 ≤ t^44 by positivity)
  rcases hy.eq_or_lt with e|hy
  · have hz : v = 0 := by nlinarith
    simpa [hz] using (show 0 ≤ t^44 by positivity)
  have ht : 0 < t := by linarith
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · calc
      _ ≤ ((44/6:ℝ)^12*(44/16)^32) * ((x^2*y^2)^6*(y^2*y^2)^5) := by
        apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
        gcongr
      _ = (44/6*x)^12 * (44/16*y)^32 := by ring
      _ ≤ t^(12+32) := projection_weighted 12 32 (by positivity) (by positivity) ht
        (by norm_num; linarith)
      _ = _ := rfl
  · calc
      _ ≤ ((44/10:ℝ)^20*(44/12)^24) * ((x^2*y^2)^10*(y^2*y^2)) := by
        apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
        gcongr
      _ = (44/10*x)^20 * (44/12*y)^24 := by ring
      _ ≤ t^(20+24) := projection_weighted 20 24 (by positivity) (by positivity) ht
        (by norm_num; linarith)
      _ = _ := rfl

theorem double_profile {m l a b r : ℕ} (hm : 0 < m)
    (h : WindowBound m l b a) (g : WindowBound m a r b) :
    35934/10000 * (m:ℝ)^kitExponent ≤ ((l+a+b+r:ℕ):ℝ) := by
  have f := h.mul g
  have p := f.mul f.swap
  rw [mul_comm (b*r) (l*a)] at p
  have w := balanced_projection p (by positivity)
  rw [show l*a*(b*r) = l*r*(a*b) by ring] at w
  have h₂ := double_mean (u := (l:ℝ)*r) (v := (a:ℝ)*b) (x := ((l:ℝ)+r)/2)
    (y := ((a:ℝ)+b)/2) (t := ((l+a+b+r:ℕ):ℝ)) (by positivity) (by positivity)
    (by positivity) (by positivity) (by nlinarith [sq_nonneg ((l:ℝ)-r)])
    (by nlinarith [sq_nonneg ((a:ℝ)-b)]) (by push_cast; linarith)
  push_cast at w
  have h₃ := (mul_le_mul_of_nonneg_left w
    (show (0:ℝ) ≤ (35934/10000)^44 by positivity)).trans h₂
  simp only [Real.mul_rpow (by positivity : (0:ℝ) ≤ (m:ℝ)*m) (by positivity : (0:ℝ) ≤ (m:ℝ)*m),
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg m)] at h₃
  apply le_of_pow_le_pow_left₀ (n := 44) (by decide) (by positivity)
  convert h₃ using 1
  ring

noncomputable def doubles (x : ℝ) (N : ℕ) (A : Finset ℕ) :=
  A.filter fun d => (first (x+N) d:ℝ)+d ≤ x+2*N ∧ x+2*N < (first (x+N) d:ℝ)+2*d

noncomputable def triples (x : ℝ) (N : ℕ) (A : Finset ℕ) :=
  A.filter fun d => (first (x+N) d:ℝ)+2*d ≤ x+2*N

theorem count_split (x : ℝ) (N : ℕ) (A : Finset ℕ) :
    (singles x N A).card + (doubles x N A).card + (triples x N A).card = A.card := by
  let B := A.filter fun d => (first (x+N) d:ℝ)+d ≤ x+2*N
  have h : B.card + (singles x N A).card = A.card := by
    simpa only [B,singles,not_le] using card_filter_add_card_filter_not
      (s := A) (fun d => (first (x+N) d:ℝ)+d ≤ x+2*N)
  have e : triples x N A = B.filter (fun d => (first (x+N) d:ℝ)+2*d ≤ x+2*N) := by
    ext d
    simp only [triples,B,mem_filter]
    exact ⟨fun ⟨hd,he⟩ => ⟨⟨hd,by linarith [Nat.cast_nonneg (α := ℝ) d]⟩,he⟩,
      fun ⟨⟨hd,_⟩,he⟩ => ⟨hd,he⟩⟩
  have h' : (triples x N A).card + (doubles x N A).card = B.card := by
    rw [e]
    simpa only [doubles,B,filter_filter,not_le] using card_filter_add_card_filter_not
      (s := B) (fun d => (first (x+N) d:ℝ)+2*d ≤ x+2*N)
  omega

theorem double_geometry
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T)
    :
    ∃ l u v r, T.card = l+u+v+r ∧ centerSize x N T = u+v ∧
      WindowBound (doubles x N A).card l v u ∧ WindowBound (doubles x N A).card u r v := by
  let L := T.filter fun b : ℕ => (b:ℝ) ≤ x+N
  let P := T.filter fun b : ℕ => x+N < (b:ℝ)
  let U := P.filter fun b : ℕ => (b:ℝ) ≤ x+3*(N:ℝ)/2
  let Q := P.filter fun b : ℕ => x+3*(N:ℝ)/2 < (b:ℝ)
  let V := Q.filter fun b : ℕ => (b:ℝ) ≤ x+2*N
  let R := Q.filter fun b : ℕ => x+2*N < (b:ℝ)
  have hL : L.card + P.card = T.card := by
    simpa only [L,P,not_le] using card_filter_add_card_filter_not
      (s := T) (fun b : ℕ => (b:ℝ) ≤ x+N)
  have hU : U.card + Q.card = P.card := by
    simpa only [U,Q,not_le] using card_filter_add_card_filter_not
      (s := P) (fun b : ℕ => (b:ℝ) ≤ x+3*(N:ℝ)/2)
  have hV : V.card + R.card = Q.card := by
    simpa only [V,R,not_le] using card_filter_add_card_filter_not
      (s := Q) (fun b : ℕ => (b:ℝ) ≤ x+2*N)
  have rows (d : ℕ) (hd : d ∈ doubles x N A) :
      ∃ z : ℕ, d ≤ z ∧ z-d ∈ L ∧ z ∈ U ∧ z+d ∈ V ∧ z+d+d ∈ R := by
    obtain ⟨ha,hu,hr⟩ := mem_filter.mp hd
    let z := first (x+N) d
    obtain ⟨hl,hf⟩ := first_bounds (x := x+N) (by positivity) (hA d ha).1
    have hdn : (d:ℝ) < N := by exact_mod_cast (hA d ha).2
    have hp : (0:ℝ) < d := by exact_mod_cast (hA d ha).1
    have hz : d ≤ z := by exact_mod_cast (show (d:ℝ) ≤ z by unfold z; linarith)
    have hz0 : d ∣ z := first_dvd _ _
    have hz1 := dvd_add hz0 (dvd_refl d)
    have h₀ : z-d ∈ T := cover d ha _ (by rw [Nat.cast_sub hz]; unfold z; exact ⟨by linarith,by linarith⟩) (Nat.dvd_sub hz0 (dvd_refl d))
    have h₁ : z ∈ T := cover d ha _ (by unfold z; exact ⟨by linarith,by linarith⟩) hz0
    have h₂ : z+d ∈ T := cover d ha _ (by rw [Nat.cast_add]; unfold z; exact ⟨by linarith,by linarith⟩) hz1
    have h₃ : z+d+d ∈ T := cover d ha _ (by push_cast; unfold z; exact ⟨by linarith,by linarith⟩) (dvd_add hz1 (dvd_refl d))
    refine ⟨z,hz,?_,?_,?_,?_⟩
    · exact mem_filter.mpr ⟨h₀,by rw [Nat.cast_sub hz]; unfold z; linarith⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,hl⟩,by unfold z; linarith⟩
    · simp only [V,Q,P,mem_filter,Nat.cast_add]
      exact ⟨⟨⟨h₂,by unfold z; linarith⟩,by unfold z; linarith⟩,hu⟩
    · simp only [R,Q,P,mem_filter,Nat.cast_add]
      exact ⟨⟨⟨h₃,by unfold z; linarith⟩,by unfold z; linarith⟩,by unfold z; linarith⟩
  have hR : R = T.filter fun b : ℕ => x+2*N < (b:ℝ) := by
    ext b
    simp only [R,Q,P,mem_filter]
    have hN := Nat.cast_nonneg (α := ℝ) N
    exact ⟨fun ⟨⟨⟨h,_⟩,_⟩,hb⟩ => ⟨h,hb⟩,fun ⟨h,hb⟩ => ⟨⟨⟨h,by linarith⟩,by linarith⟩,hb⟩⟩
  refine ⟨L.card,U.card,V.card,R.card,by omega,?_,?_,?_⟩
  · unfold centerSize
    rw [← hR]
    change P.card-R.card = _
    omega
  · apply bound_of_rows
    intro d hd
    obtain ⟨z,hz,hl,hu,hv,_⟩ := rows d hd
    exact ⟨z-d,z+d,z,hl,hv,hu,by omega,by omega⟩
  · apply bound_of_rows
    intro d hd
    obtain ⟨z,_,_,hu,hv,hr⟩ := rows d hd
    exact ⟨z,z+d+d,z+d,hu,hr,hv,by omega,by omega⟩

theorem double_bound
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) :
    35934/10000 * ((doubles x N A).card:ℝ)^kitExponent ≤ (T.card:ℝ) := by
  by_cases hn : (doubles x N A).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,
      Real.zero_rpow (by linarith [kitExponent_ge] : kitExponent ≠ 0),mul_zero]
    positivity
  obtain ⟨l,u,v,r,he,_,h,g⟩ := double_geometry x hx N A T hA cover
  rw [he]
  exact double_profile (card_pos.mpr hn) h g

/-- Pass from natural labels and marks to the signed five-term theorem. -/
theorem triple_bound
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) :
    729*(triples x N A).card^4 ≤ T.card^7 := by
  let L := (triples x N A).image (fun d : ℕ => (d:ℤ))
  let S := T.image (fun z : ℕ => (z:ℤ))
  have labels : ∀ d ∈ L, 0 < d ∧ (d:ℝ) < (N:ℝ) := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact_mod_cast hA a (mem_filter.mp ha).1
  have cov : ∀ d ∈ L, ∀ z : ℤ, d ∣ z → x < (z:ℝ) → (z:ℝ) < x+3*N → z ∈ S := by
    intro d hd z hz hl hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    have zn : 0 ≤ z := by exact_mod_cast (hx.trans hl.le)
    lift z to ℕ using zn
    exact mem_image.mpr ⟨z,cover a (mem_filter.mp ha).1 z
      (by push_cast at hl hr; exact ⟨hl,hr⟩)
      (by exact_mod_cast hz),rfl⟩
  have many : ∀ d ∈ L, 3 ≤ (hits x N S d).card := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    have hp := (hA a ha).1
    let z := first (x+N) a
    have hl : x+N < (z:ℝ) := (first_bounds (x := x+N) (by positivity) hp).1
    change (z:ℝ)+2*a ≤ x+2*N at hb
    have hN : (0:ℝ) < N := by exact_mod_cast hp.trans (hA a ha).2
    have hpos : (0:ℝ) < a := by exact_mod_cast hp
    have mem (b : ℕ) (hdv : a ∣ b) (h : x+N < (b:ℝ)) (hh : (b:ℝ) ≤ x+2*N) :
        (b:ℤ) ∈ hits x N S a := by
      have he := cover a ha b ⟨by linarith,by linarith⟩ hdv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨b,he,rfl⟩,
        by push_cast; exact ⟨h,hh⟩⟩,by exact_mod_cast hdv⟩
    have hz : a ∣ z := first_dvd _ _
    have hz' := dvd_add hz (dvd_refl a)
    let F : Finset ℤ := {↑z,↑(z+a),↑(z+a+a)}
    have sub : F ⊆ hits x N S a := by
      intro v hv
      simp only [F,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact mem z hz hl (by linarith)
      · exact mem _ hz' (by push_cast; linarith) (by push_cast; linarith)
      · exact mem _ (dvd_add hz' (dvd_refl a)) (by push_cast; linarith) (by push_cast; linarith)
    have size : F.card = 3 := by
      unfold F
      rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
    exact size.symm.le.trans (card_le_card sub)
  have h := middle_hits_bound x N L S labels cov many
  have h' := (Nat.le_add_right _ _).trans h
  simpa only [L,S,card_image_of_injective _ (Nat.cast_injective (R := ℤ))] using h'

end Erdos650Three
#print axioms Erdos650Three.double_profile
#print axioms Erdos650Three.count_split
#print axioms Erdos650Three.double_bound
#print axioms Erdos650Three.triple_bound

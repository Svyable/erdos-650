import JointProfile
import LimitReduction

/-! The two classes share a middle density. Bound the two monomials for
each class by weighted AM-GM at their clipped stationary points. -/
set_option autoImplicit false
namespace Erdos650Three
open Real Finset Filter

private theorem tangent {x y K U V t : ℝ} (i j : ℕ) (hi : i ≠ 0) (hj : j ≠ 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hu : 0 < U) (hv : 0 < V)
    (hc : K^(i+j) ≤ U^i*V^j)
    (hs : (i:ℝ)*(U*x)+j*(V*y) ≤ ((i:ℝ)+j)*t) :
    K^(i+j)*(x^i*y^j) ≤ t^(i+j) := by
  rcases hx.eq_or_lt with e|hx
  · rw [← e,zero_pow hi,zero_mul,mul_zero]
    positivity
  rcases hy.eq_or_lt with e|hy
  · rw [← e,zero_pow hj,mul_zero,mul_zero]
    positivity
  have hip := Nat.pos_of_ne_zero hi
  have hjp := Nat.pos_of_ne_zero hj
  have hp : 0 < t := by
    rcases ht.eq_or_lt with e|h
    · rw [← e, mul_zero] at hs
      exact False.elim ((not_lt.mpr hs) (by positivity))
    exact h
  calc
    _ ≤ (U^i*V^j)*(x^i*y^j) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (U*x)^i*(V*y)^j := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := projection_weighted i j (by positivity) (by positivity) hp hs

private theorem combine {s d t : ℕ} {x y S D p : ℝ}
    (h : Paired s d x y) (hs : 0 ≤ S) (hd : 0 ≤ D) (hp : 0 < p) (hp' : p < 1)
    (ns : (224/100:ℝ)^16*(1/p)^9 ≤ S^16)
    (nd : (224/100:ℝ)^16*(1/(1-p))^9 ≤ D^16)
    (s₁ : S^22*(x^12*(2*y)^10) ≤ (t:ℝ)^22)
    (s₂ : S^22*(x^20*(2*y)^2) ≤ (t:ℝ)^22)
    (d₁ : D^44*(x^12*y^32) ≤ (t:ℝ)^44)
    (d₂ : D^44*(x^20*y^24) ≤ (t:ℝ)^44) :
    224/100 * ((s+d:ℕ):ℝ)^kitExponent ≤ (t:ℝ) := by
  have fs : S*(s:ℝ)^kitExponent ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 22) (by decide) (by positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ S^22)).trans ?_
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le s₁ s₂
  have fd : D*(d:ℝ)^kitExponent ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 44) (by decide) (by positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ D^44)).trans ?_
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le d₁ d₂
  by_contra! bad
  have h₁ := share hs (by norm_num) ((one_le_div hp).mpr hp'.le) ns fs bad
  have h₂ := share hd (by norm_num) ((one_le_div (sub_pos.mpr hp')).mpr (by linarith)) nd fd bad
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ hp] at h₁
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (sub_pos.mpr hp')] at h₂
  push_cast at h₁ h₂
  linarith

set_option maxHeartbeats 1600000 in
theorem paired_estimate {s d t : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 2*x+2*y = (t:ℝ)) (h : Paired s d x y) :
    224/100 * ((s+d:ℕ):ℝ)^kitExponent ≤ (t:ℝ) := by
  have lo : 0 * (t:ℝ) ≤ 1000*(2*y) := by linarith
  rcases le_total (1000*(2*y)) (187*(t:ℝ)) with hi|nextLo
  · refine combine (S := (2546627/1000000)) (D := (5483719/1000000)) (p := (796237/1000000)) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · apply tangent (U := (2000/813)) (V := (1000/187)) 12 10
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (11/5)) (V := 11) 20 2
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (2000/813)) (V := (2000/187)) 12 32
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (2000/813)) (V := (2000/187)) 20 24
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
  have lo := nextLo
  rcases le_total (1000*(2*y)) (250*(t:ℝ)) with hi|nextLo
  · refine combine (S := (52799/20000)) (D := (2427653/500000)) (p := (373489/500000)) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · apply tangent (U := (8/3)) (V := 4) 12 10
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (2000/813)) (V := (1000/187)) 20 2
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (8/3)) (V := 8) 12 32
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (8/3)) (V := 8) 20 24
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
  have lo := nextLo
  rcases le_total (1000*(2*y)) (352*(t:ℝ)) with hi|nextLo
  · refine combine (S := (553359/200000)) (D := (861089/200000)) (p := (137397/200000)) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · apply tangent (U := (250/81)) (V := (125/44)) 12 10
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (8/3)) (V := 4) 20 2
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (250/81)) (V := (125/22)) 12 32
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (250/81)) (V := (125/22)) 20 24
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
  have lo := nextLo
  rcases le_total (1000*(2*y)) (525*(t:ℝ)) with hi|nextLo
  · refine combine (S := (1453453/500000)) (D := (1957469/500000)) (p := (629287/1000000)) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · apply tangent (U := (11/3)) (V := (11/5)) 12 10
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (250/81)) (V := (125/44)) 20 2
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (80/19)) (V := (80/21)) 12 32
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (80/19)) (V := (80/21)) 20 24
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
  have lo := nextLo
  rcases le_total (1000*(2*y)) (546*(t:ℝ)) with hi|nextLo
  · refine combine (S := (2935941/1000000)) (D := (1926029/500000)) (p := (309183/500000)) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · apply tangent (U := (80/19)) (V := (40/21)) 12 10
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (80/19)) (V := (40/21)) 20 2
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (1000/227)) (V := (1000/273)) 12 32
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (22/5)) (V := (11/3)) 20 24
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
  have lo := nextLo
  rcases le_total (1000*(2*y)) (562*(t:ℝ)) with hi|nextLo
  · refine combine (S := (1478041/500000)) (D := (952269/250000)) (p := (610789/1000000)) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · apply tangent (U := (1000/227)) (V := (500/273)) 12 10
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (1000/227)) (V := (500/273)) 20 2
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (1000/219)) (V := (1000/281)) 12 32
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (1000/227)) (V := (1000/273)) 20 24
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
  have lo := nextLo
  rcases le_total (1000*(2*y)) (577*(t:ℝ)) with hi|nextLo
  · refine combine (S := (185949/62500)) (D := (943121/250000)) (p := (120789/200000)) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · apply tangent (U := (1000/219)) (V := (500/281)) 12 10
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (1000/219)) (V := (500/281)) 20 2
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (2000/423)) (V := (2000/577)) 12 32
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (1000/219)) (V := (1000/281)) 20 24
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
  have lo := nextLo
  rcases le_total (1000*(2*y)) (595*(t:ℝ)) with hi|nextLo
  · refine combine (S := (2996187/1000000)) (D := (3733149/1000000)) (p := (59647/100000)) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · apply tangent (U := (2000/423)) (V := (1000/577)) 12 10
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (2000/423)) (V := (1000/577)) 20 2
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (400/81)) (V := (400/119)) 12 32
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (2000/423)) (V := (2000/577)) 20 24
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
  have lo := nextLo
  rcases le_total (1000*(2*y)) (624*(t:ℝ)) with hi|nextLo
  · refine combine (S := (75639/25000)) (D := (919993/250000)) (p := (117227/200000)) h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · apply tangent (U := (400/81)) (V := (200/119)) 12 10
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (400/81)) (V := (200/119)) 20 2
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (250/47)) (V := (125/39)) 12 32
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
    · apply tangent (U := (400/81)) (V := (400/119)) 20 24
        (by decide) (by decide) hx (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith only [lo,hi,he,hx,hy]
  have lo := nextLo
  have hi : 1000*(2*y) ≤ 1000*(t:ℝ) := by linarith
  refine combine (S := (3083271/1000000)) (D := (3593403/1000000)) (p := (567513/1000000)) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · apply tangent (U := (250/47)) (V := (125/78)) 12 10
      (by decide) (by decide) hx (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num
    linarith only [lo,hi,he,hx,hy]
  · apply tangent (U := (250/47)) (V := (125/78)) 20 2
      (by decide) (by decide) hx (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num
    linarith only [lo,hi,he,hx,hy]
  · apply tangent (U := (22/3)) (V := (11/4)) 12 32
      (by decide) (by decide) hx (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num
    linarith only [lo,hi,he,hx,hy]
  · apply tangent (U := (250/47)) (V := (125/39)) 20 24
      (by decide) (by decide) hx (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num
    linarith only [lo,hi,he,hx,hy]

theorem two_hit_bound
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (ha : ∀ a ∈ A, 0 < a ∧ a < N)
    (cov : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T)
    (few : triples x N A = ∅) :
    224/100 * (A.card:ℝ)^kitExponent ≤ (T.card:ℝ) := by
  obtain ⟨u,v,hu,hv,he,h⟩ := paired_profile x hx N A T ha cov
  have hs := count_split x N A
  rw [few,card_empty,add_zero] at hs
  rw [← hs]
  exact paired_estimate hu hv he h

theorem uniform_width_limit (w : ℕ → ℝ) (hw : ∀ m, 3 ≤ w m)
    (c : ℝ) (hc : c < 224/100) :
    ∀ᶠ m : ℕ in atTop, c*(m:ℝ)^kitExponent ≤ (widthRank (w m) m:ℝ) := by
  have hs : ShortCover (224/100) := by
    apply Eventually.of_forall
    intro g x hx N B T ha cov he ht
    subst g
    exact two_hit_bound x (by linarith) N B T ha cov ht
  filter_upwards [limit_from_local (by norm_num) (by norm_num) hs c hc] with m hm
  exact hm.trans (by exact_mod_cast f3_le_widthRank (hw m) m)

end Erdos650Three
#print axioms Erdos650Three.paired_estimate
#print axioms Erdos650Three.two_hit_bound
#print axioms Erdos650Three.uniform_width_limit

import CommonDifferences
import WindowProjection
import WidthExponent

-- TensorProfile

/-!
# Products of arithmetic projection bounds

All four projections stay in the integers. A large radix separates the
differences, while collisions in either coordinate or the sum are harmless.
-/
set_option autoImplicit false
namespace Erdos650Three.Lower
open Finset

/-- Transposing a family negates all differences and leaves sums unchanged. -/
theorem WindowBound.swap {m a b c : ℕ} (h : WindowBound m a b c) :
    WindowBound m b a c := by
  obtain ⟨G,hm,ha,hb,hc,hi⟩ := h
  refine ⟨G.image Prod.swap, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ Prod.swap_injective, hm]
  · rw [image_image]
    exact hb
  · rw [image_image]
    exact ha
  · rw [image_image]
    have e : (fun p : ℤ × ℤ => p.swap.1 + p.swap.2) = (fun p => p.1 + p.2) :=
      funext fun p => Int.add_comm p.2 p.1
    change (G.image (fun p : ℤ × ℤ => p.swap.1 + p.swap.2)).card ≤ c
    rw [e]
    exact hc
  · intro p hp q hq eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show p ∈ G.image Prod.swap from hp)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show q ∈ G.image Prod.swap from hq)
    exact congrArg Prod.swap (hi hx hy (by dsimp at eq ⊢; omega))

/-- The anti-diagonal has constant sum and pairwise distinct differences. -/
theorem antiDiagonal (d : ℕ) : WindowBound d d d 1 := by
  let F (i : ℕ) : ℤ × ℤ := (i, -(i:ℤ))
  have hi : Set.InjOn ((fun p : ℤ × ℤ => p.1 - p.2) ∘ F) (↑(range d)) := by
    intro i _ j _ he
    dsimp [F] at he
    omega
  refine ⟨(range d).image F, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hi.of_comp,card_range]
  · rw [image_image]
    exact card_image_le.trans (card_range _).le
  · rw [image_image]
    exact card_image_le.trans (card_range _).le
  · rw [image_image]
    refine le_trans (card_le_card (t := {(0:ℤ)}) ?_) (card_singleton _).le
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [F]
  · rw [coe_image]
    exact hi.image_of_comp

/-- A horizontal segment has constant second projection and distinct differences. -/
theorem horizontal (d : ℕ) : WindowBound d d 1 d := by
  let F (i : ℕ) : ℤ × ℤ := (i, 0)
  have hi : Set.InjOn ((fun p : ℤ × ℤ => p.1 - p.2) ∘ F) (↑(range d)) := by
    intro i _ j _ he
    dsimp [F] at he
    omega
  refine ⟨(range d).image F, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hi.of_comp,card_range]
  · rw [image_image]
    exact card_image_le.trans (card_range _).le
  · rw [image_image]
    refine le_trans (card_le_card (t := {(0:ℤ)}) ?_) (card_singleton _).le
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [F]
  · rw [image_image]
    exact card_image_le.trans (card_range _).le
  · rw [coe_image]
    exact hi.image_of_comp

/-- A product multiplies the number of distinct differences exactly,
and multiplies the other three projection bounds separately. -/
theorem WindowBound.mul {m a b c n d e f : ℕ} (h : WindowBound m a b c)
    (h' : WindowBound n d e f) : WindowBound (m*n) (a*d) (b*e) (c*f) := by
  obtain ⟨G,hm,ha,hb,hc,hi⟩ := h
  obtain ⟨H,hn,hd,he,hf,hj⟩ := h'
  let D (p : ℤ × ℤ) := p.1 - p.2
  let gap (z : (ℤ × ℤ) × (ℤ × ℤ)) := (D z.1 - D z.2).natAbs
  let R : ℤ := (((G ×ˢ G).sup gap : ℕ) : ℤ) + 1
  have hR : 0 < R := by unfold R; omega
  let join (z : ℤ × ℤ) := z.1 + R*z.2
  let E (z : (ℤ × ℤ) × (ℤ × ℤ)) := (join (z.1.1,z.2.1),join (z.1.2,z.2.2))
  have rule (z : (ℤ × ℤ) × (ℤ × ℤ)) :
      (D ∘ E) z = D z.1 + R * D z.2 := by
    dsimp [E,D,join]
    rw [Int.mul_sub]
    omega
  have inj : Set.InjOn (D ∘ E) (↑(G ×ˢ H)) := by
    intro z hz w hw eq
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    obtain ⟨hw₁,hw₂⟩ := mem_product.mp hw
    rw [rule,rule] at eq
    have dv : R ∣ D z.1 - D w.1 := by
      refine ⟨D w.2 - D z.2, ?_⟩
      rw [Int.mul_sub]
      omega
    have lt : (D z.1 - D w.1).natAbs < R.natAbs := by
      have h₀ : (D z.1 - D w.1).natAbs ≤ (G ×ˢ G).sup gap :=
        le_sup (f := gap) (show (z.1,w.1) ∈ G ×ˢ G from mem_product.mpr ⟨hz₁,hw₁⟩)
      unfold R
      omega
    have e₁ := Int.sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv lt)
    rw [e₁] at eq
    have e₂ := Int.eq_of_mul_eq_mul_left hR.ne' (Int.add_left_cancel eq)
    exact Prod.ext (hi hz₁ hw₁ e₁) (hj hz₂ hw₂ e₂)
  have bound (P : ℤ × ℤ → ℤ) (u v : ℕ)
      (hu : (G.image P).card ≤ u) (hv : (H.image P).card ≤ v)
      (hp : ∀ z, P (E z) = join (P z.1,P z.2)) :
      ((G ×ˢ H).image E |>.image P).card ≤ u*v := by
    rw [image_image]
    have sub : (G ×ˢ H).image (fun z => P (E z)) ⊆
        ((G.image P) ×ˢ (H.image P)).image join := by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      obtain ⟨l,r⟩ := mem_product.mp hz
      exact mem_image.mpr ⟨_,mem_product.mpr ⟨mem_image_of_mem P l,mem_image_of_mem P r⟩,
        (hp z).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by
      rw [card_product]; exact Nat.mul_le_mul hu hv))
  refine ⟨(G ×ˢ H).image E, ?_, bound Prod.fst _ _ ha hd (fun _ => rfl),
    bound Prod.snd _ _ hb he (fun _ => rfl), bound (fun p => p.1+p.2) _ _ hc hf ?_, ?_⟩
  · rw [card_image_of_injOn inj.of_comp,card_product,hm,hn]
  · intro z
    dsimp [E,join]
    rw [Int.mul_add]
    omega
  · rw [coe_image]
    exact inj.image_of_comp

/-- Tensor powers can be formed at any natural multiplicity. -/
theorem WindowBound.pow {m a b c : ℕ} (h : WindowBound m a b c) (j : ℕ) :
    WindowBound (m^j) (a^j) (b^j) (c^j) := by
  induction j with
  | zero => simpa only [Nat.pow_zero] using antiDiagonal 1
  | succ j ih => simpa only [Nat.pow_succ] using ih.mul h

end Erdos650Three.Lower

#print axioms Erdos650Three.Lower.WindowBound.swap
#print axioms Erdos650Three.Lower.antiDiagonal
#print axioms Erdos650Three.Lower.WindowBound.mul
#print axioms Erdos650Three.Lower.horizontal
#print axioms Erdos650Three.Lower.WindowBound.pow

-- ProfileMean

/-!
# Optimizing the two projection profiles

Weighted arithmetic–geometric mean maximizes each monomial on the same
budget. The two rational tests round their common coefficient down.
-/

set_option autoImplicit false
namespace Erdos650Three.Lower
open Real

private lemma weighted {x y u : ℝ} (r s : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (h : (r : ℝ)*x + s*y ≤ ((r : ℝ)+s)*u) :
    x^r * y^s ≤ u^(r+s) := by
  have hx' := log_le_sub_one_of_pos (div_pos hx hu)
  have hy' := log_le_sub_one_of_pos (div_pos hy hu)
  rw [log_div hx.ne' hu.ne'] at hx'
  rw [log_div hy.ne' hu.ne'] at hy'
  have h' := (div_le_iff₀ hu).mpr h
  rw [add_div,mul_div_assoc,mul_div_assoc] at h'
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg s),h']

/-- Both projection profiles give the same uniform rational coefficient. -/
theorem profile_mean {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 4*a+b ≤ t^2) :
    (20597 / 10000 : ℝ)^22 * max (a^6*b^5) (a^10*b) ≤ t^22 := by
  rcases ha.eq_or_lt with h | ha
  · rw [← h]
    simpa using (show 0 ≤ t^22 by positivity)
  rcases hb.eq_or_lt with h | hb
  · rw [← h]
    simpa using (show 0 ≤ t^22 by positivity)
  have ht : 0 < t^2 := by linarith
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · calc
      _ ≤ ((44/6:ℝ)^6*(11/5)^5) * (a^6*b^5) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (44/6*a)^6 * (11/5*b)^5 := by ring
      _ ≤ (t^2)^(6+5) := weighted 6 5 (by positivity) (by positivity) ht (by norm_num; linarith)
      _ = t^22 := by ring
  · calc
      _ ≤ ((44/10:ℝ)^10*11) * (a^10*b) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (44/10*a)^10 * (11*b)^1 := by ring
      _ ≤ (t^2)^(10+1) := weighted 10 1 (by positivity) (by positivity) ht (by norm_num; linarith)
      _ = t^22 := by ring

end Erdos650Three.Lower
#print axioms Erdos650Three.Lower.profile_mean

-- BalancedProjection

/-!
# Balancing unequal projections without an entropy theorem

Let α be the exact open-window exponent. A profile with equal endpoint
budgets a and sum budget b has two possible bounds. Tensor with a large
anti-diagonal when a ≤ b and two perpendicular axes when b ≤ a. Repetition
removes the rounding loss, and the proved α ≥ 6/11 makes the final
inequalities integral in the three budgets.
-/

set_option autoImplicit false
namespace Erdos650Three.Lower
open Real Finset

private theorem profile_log {m a b r : ℕ} (h : WindowBound m a a b)
    (hm : 0 < m) (ha : a ≤ r) (hb : b ≤ r) :
    kitExponent * log m ≤ log r := by
  obtain ⟨G,hg,h₁,h₂,h₃,hi⟩ := h
  have hd : (differences G).card = m := (card_image_of_injOn hi).trans hg
  by_cases hm' : 2 ≤ m
  · have he := optimal_projection G r (by omega) (h₁.trans ha) (h₂.trans ha) (h₃.trans hb)
    rw [hd] at he
    exact (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < m by omega)))).mp he
  have hne : G.Nonempty := card_pos.mp (by omega)
  have hr := ((card_pos.mpr (hne.image Prod.fst)).trans_le h₁).trans_le ha
  rw [show m = 1 by omega,Nat.cast_one,log_one,mul_zero]
  exact log_nonneg (by exact_mod_cast hr)

private theorem amplify {m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b)
    (k : ℕ) (h : ∀ j d : ℕ, 0 < d → b^j ≤ a^j*d →
      kitExponent * log ((m^j*d^k : ℕ) : ℝ) ≤ log ((a^j*d^k : ℕ) : ℝ)) :
    11 * (kitExponent * log m) ≤ 11 * log a + 5*k*(log b - log a) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast (ha.trans_le hab)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra! hbad
  let E := 11 * (kitExponent * log m) - (11 * log a + 5*k*(log b - log a))
  have he : 0 < E := sub_pos.mpr hbad
  obtain ⟨j,hj⟩ := exists_nat_gt (5*k*log 2/E)
  let u := ((b : ℝ)/a)^j
  have hu : 1 ≤ u := one_le_pow₀ ((one_le_div ha').mpr (by exact_mod_cast hab))
  let d := ⌈u⌉₊
  have hd : u ≤ (d : ℝ) := Nat.le_ceil _
  have hd' : 1 ≤ (d : ℝ) := hu.trans hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hc : b^j ≤ a^j*d := by
    dsimp [u] at hd
    rw [div_pow] at hd
    have hbound := (div_le_iff₀ (by positivity : 0 < (a:ℝ)^j)).mp hd
    rw [mul_comm] at hbound
    exact_mod_cast hbound
  have hl : log d ≤ log 2 + j * (log b - log a) := by
    have hceil : (d : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
    have hlog := log_le_log hd0 (show (d:ℝ) ≤ 2*u by linarith)
    dsimp [u] at hlog
    rwa [log_mul (by norm_num) (by positivity),log_pow,log_div hb'.ne' ha'.ne'] at hlog
  have hh := h j d (by exact_mod_cast hd0) hc
  push_cast at hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at hh
  have hk := mul_nonneg (sub_nonneg.mpr kitExponent_ge)
    (mul_nonneg (Nat.cast_nonneg k) (log_nonneg hd'))
  have hupper := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)
  have hstrict := (div_lt_iff₀ he).mp hj
  dsimp [E] at hstrict
  linarith only [hstrict,hh,hk,hupper]

/-- A small sum projection gives a strict saving. -/
theorem thin_projection {m a b : ℕ} (h : WindowBound m a a b) (hm : 0 < m) (hab : b ≤ a) :
    ((m:ℝ) ^ kitExponent)^11 ≤ (a:ℝ)^10*b := by
  have hpos : 0 < a ∧ 0 < b := by
    obtain ⟨G,hg,h₁,_,h₃,_⟩ := h
    have hne : G.Nonempty := card_pos.mp (by omega)
    exact ⟨(card_pos.mpr (hne.image _)).trans_le h₁,(card_pos.mpr (hne.image _)).trans_le h₃⟩
  obtain ⟨ha,hb⟩ := hpos
  have hl := amplify hm hb hab 2 (by
    intro j d hd hc
    have ht := (h.pow j).mul ((horizontal d).mul (horizontal d).swap)
    rw [mul_one,one_mul,← sq] at ht
    apply profile_log ht (by positivity) _ le_rfl
    simpa only [mul_assoc,← sq] using Nat.mul_le_mul_right d hc)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_rpow (by positivity),log_mul (by positivity) (by positivity),log_pow]
  norm_num at hl ⊢
  linarith

/-- The asymmetric projection estimate at the optimal exponent. -/
theorem balanced_projection {m a b : ℕ} (h : WindowBound m a a b) (hm : 0 < m) :
    ((m:ℝ) ^ kitExponent)^11 ≤ max ((a:ℝ)^6*b^5) ((a:ℝ)^10*b) := by
  have hpos : 0 < a ∧ 0 < b := by
    obtain ⟨G,hg,h₁,_,h₃,_⟩ := h
    have hne : G.Nonempty := card_pos.mp (by omega)
    exact ⟨(card_pos.mpr (hne.image _)).trans_le h₁,(card_pos.mpr (hne.image _)).trans_le h₃⟩
  obtain ⟨ha,hb⟩ := hpos
  rcases le_total a b with hab | hab
  · have hl := amplify hm ha hab 1 (by
      intro j d hd hc
      have ht := (h.pow j).mul (antiDiagonal d)
      rw [mul_one] at ht
      rw [pow_one]
      exact profile_log ht (by positivity) le_rfl hc)
    apply le_max_of_le_left
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_rpow (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num at hl ⊢
    linarith
  · exact le_max_of_le_right (thin_projection h hm hab)

end Erdos650Three.Lower
#print axioms Erdos650Three.Lower.balanced_projection
#print axioms Erdos650Three.Lower.thin_projection

-- WindowMatching

/-!
# A finite lower coefficient at the exact matching exponent

Taking the smaller outer region costs at most (t²−k²)/4 in the product
of the endpoint projections, where k of the t marks lie in the middle.
The two asymmetric projection estimates then give a common coefficient.
-/

set_option autoImplicit false
namespace Erdos650Three
open Real Finset Erdos650Projection Lower

private theorem profile_rank {m l k r : ℕ}
    (h : WindowBound m l (k+r) k) (hm : 0 < m) (hl : l ≤ r) :
    20597 / 10000 * (m:ℝ) ^ kitExponent ≤ ((l+k+r : ℕ) : ℝ) := by
  have hp := h.mul h.swap
  rw [mul_comm (k+r) l] at hp
  have h₁ := balanced_projection hp (by positivity)
  have hs : 4 * ((l*(k+r) : ℕ) : ℝ) + ((k*k : ℕ) : ℝ) ≤ ((l+k+r : ℕ) : ℝ)^2 := by
    exact_mod_cast (show 4*(l*(k+r))+k*k ≤ (l+k+r)^2 by
      nlinarith [Nat.mul_le_mul_left k hl, Nat.mul_le_mul_left l hl,
        Nat.mul_le_mul_right r hl])
  have h₂ := profile_mean (by positivity) (by positivity) hs
  apply le_of_pow_le_pow_left₀ (n := 22) (by norm_num) (by positivity)
  have h₃ := (mul_le_mul_of_nonneg_left h₁
    (show (0:ℝ) ≤ (20597/10000)^22 by positivity)).trans h₂
  rw [Nat.cast_mul m m, Real.mul_rpow (by positivity) (by positivity)] at h₃
  convert h₃ using 1
  ring

/-- A bound on any family of labels strictly smaller than the window scale. -/
theorem neighborhood_bound
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) :
    20597 / 10000 * (A.card:ℝ) ^ kitExponent ≤ (T.card:ℝ) := by
  by_cases hn : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,
      Real.zero_rpow (by linarith [kitExponent_ge] : kitExponent ≠ 0),mul_zero]
    positivity
  have hpos := card_pos.mpr hn
  obtain ⟨a,ha⟩ := hn
  obtain ⟨l,k,r,he,hL,hR⟩ := window_projection x hx N A T hA cover
    ((hA a ha).1.trans (hA a ha).2)
  rcases le_total l r with h | h
  · rw [← he]
    exact profile_rank hL hpos h
  rw [show T.card = r+k+l by omega]
  exact profile_rank hR hpos h

private theorem extend_rank {c : ℝ} {s m t : ℕ} (hsm : s ≤ m) (ht : 0 < t) (hst : t < s)
    (h : c * ((s-1 : ℕ):ℝ) ^ kitExponent ≤ (t:ℝ)) :
    c * ((m-1 : ℕ):ℝ) ^ kitExponent ≤ ((t+(m-s) : ℕ):ℝ) := by
  let u := ((s-1 : ℕ):ℝ)
  let v := ((m-1 : ℕ):ℝ)
  have hu : 0 < u := by unfold u; exact_mod_cast (show 0 < s-1 by omega)
  have hv : u ≤ v := by unfold u v; exact_mod_cast (show s-1 ≤ m-1 by omega)
  have hr : 1 ≤ v/u := (one_le_div hu).mpr hv
  have hp : (v/u)^kitExponent ≤ v/u :=
    (rpow_le_rpow_of_exponent_le hr (by linarith [f3_growth.2.2.2] : kitExponent ≤ 1)).trans
      (rpow_one _).le
  have htt : (t:ℝ) ≤ u := by unfold u; exact_mod_cast (show t ≤ s-1 by omega)
  have hstep : v = u + ((m-s:ℕ):ℝ) := by
    unfold v u
    exact_mod_cast (show m-1 = s-1+(m-s) by omega)
  calc
    c * v ^ kitExponent
        = c * u ^ kitExponent * (v/u)^kitExponent := by
          rw [mul_assoc,← mul_rpow hu.le (by positivity),mul_div_cancel₀ _ hu.ne']
    _ ≤ (t:ℝ) * (v/u) := mul_le_mul h hp (by positivity) (by positivity)
    _ ≤ ((t+(m-s) : ℕ):ℝ) := by
      rw [Nat.cast_add,← mul_div_assoc,div_le_iff₀ hu,hstep]
      nlinarith [mul_le_mul_of_nonneg_right htt (Nat.cast_nonneg (m-s))]

/-- Hall's deficiency theorem converts a bound on every neighborhood into a
bound for the actual matching. The dummy-label step follows SignedMatching. -/
theorem hall_coefficient_large (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c)
    (localBound : ∀ (x : ℝ), 1 ≤ x → ∀ (N : ℕ) (A T : Finset ℕ),
      (∀ a ∈ A, 0 < a ∧ a < N) →
      (∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) →
      m ≤ A.card + f3 m → A.card ≤ m → T.card ≤ A.card → T.card ≤ f3 m →
      c * (A.card:ℝ)^kitExponent ≤ (T.card:ℝ)) :
    min (m:ℝ) (c * ((m-1 : ℕ):ℝ) ^ kitExponent) ≤ (f3 m:ℝ) := by
  classical
  by_contra! hbad
  obtain ⟨hsmall,hfail⟩ := lt_min_iff.mp hbad
  have hrm : f3 m + 1 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hsmall)
  have hgood : Good m (f3 m + 1) := by
    intro N A hAN hAc x hx
    let t (a : A) := kitActualMenu N x a
    let r := f3 m + 1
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
      change s.card ≤ T.card + (m-r)
      by_contra! hc
      have hdef : T.card < s.card := by omega
      have htpos := card_pos.mpr tne
      have he := localBound x hx N S' T har hcover (by dsimp [r] at hc; omega) (by omega) (by omega)
        (by dsimp [r] at hc; omega)
      have hbound := extend_rank hsm (card_pos.mpr tne) hdef
        ((mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
          (by exact_mod_cast (show s.card-1 ≤ S'.card by omega))
          (by linarith [kitExponent_ge] : 0 ≤ kitExponent)) hc0).trans he)
      have hlt : ((T.card+(m-s.card):ℕ):ℝ) < c * ((m-1:ℕ):ℝ)^kitExponent :=
        lt_of_le_of_lt (by exact_mod_cast (show T.card+(m-s.card) ≤ f3 m by dsimp [r] at hc; omega)) hfail
      exact (not_lt.mpr hbound) hlt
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
  have hle : f3 m + 1 ≤ f3 m := by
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
    · exact hgood
  omega

theorem hall_coefficient (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c)
    (localBound : ∀ (x : ℝ), 1 ≤ x → ∀ (N : ℕ) (A T : Finset ℕ),
      (∀ a ∈ A, 0 < a ∧ a < N) →
      (∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) →
      A.card ≤ m → T.card ≤ A.card → T.card ≤ f3 m →
      c * (A.card:ℝ)^kitExponent ≤ (T.card:ℝ)) :
    min (m:ℝ) (c * ((m-1 : ℕ):ℝ) ^ kitExponent) ≤ (f3 m:ℝ) :=
  hall_coefficient_large m hc0 fun x hx N A T ha cov _ => localBound x hx N A T ha cov

theorem f3_coefficient (m : ℕ) :
    min (m:ℝ) (20597 / 10000 * ((m-1 : ℕ):ℝ) ^ kitExponent) ≤ (f3 m:ℝ) :=
  hall_coefficient m (by norm_num) fun x hx N A T hA cover _ _ _ =>
    neighborhood_bound x (by linarith) N A T hA cover

end Erdos650Three

#print axioms Erdos650Three.neighborhood_bound
#print axioms Erdos650Three.f3_coefficient

-- StrictDifferences

/-!
# No nontrivial finite set attains the signed progression bound

For every nonzero signed gap, choose an ordered pair of endpoints.
All the midpoints avoid both extremes of the set. Place the diagonal
at an existing midpoint, keeping the same smaller sum budget.
-/

set_option autoImplicit false
namespace Erdos650Three
open Finset Real Erdos1097 Lower

private theorem interior_profile (A : Finset ℤ)
    (hA : (CommonDifferencesThreeTermAP A).Nonempty) :
    WindowBound ((CommonDifferencesThreeTermAP A).ncard + 1)
      A.card A.card (A.card - 2) := by
  classical
  obtain ⟨d₀,h₀,a₀,ha₀,b₀,hb₀,c₀,hc₀,h₁,h₂⟩ := hA
  have hn : A.Nonempty := ⟨b₀,hb₀⟩
  let l := A.min' hn
  let r := A.max' hn
  let M := (A.erase l).erase r
  have lower (x : ℤ) (hx : x ∈ A) : l ≤ x := A.min'_le x hx
  have upper (x : ℤ) (hx : x ∈ A) : x ≤ r := A.le_max' x hx
  have inner {d a b c : ℤ} (hd : d ≠ 0) (ha : a ∈ A) (hb : b ∈ A)
      (hc : c ∈ A) (h : b-a = d) (h' : c-b = d) : b ∈ M := by
    have := lower _ ha
    have := lower _ hc
    have := upper _ ha
    have := upper _ hc
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hb⟩⟩
  have hm := inner h₀ ha₀ hb₀ hc₀ h₁ h₂
  have hrl : r ≠ l := by
    have := (mem_erase.mp hm).1
    have := (mem_erase.mp (mem_erase.mp hm).2).1
    have := lower _ hb₀
    have := upper _ hb₀
    omega
  have hcM : M.card = A.card - 2 := by
    have hr : r ∈ A.erase l := mem_erase.mpr ⟨hrl,A.max'_mem hn⟩
    have hl : l ∈ A := A.min'_mem hn
    dsimp only [M]
    rw [card_erase_of_mem hr,card_erase_of_mem hl]
    omega
  have hf : (CommonDifferencesThreeTermAP A).Finite := by
    refine ((A ×ˢ A).image (fun p => p.2 - p.1)).finite_toSet.subset ?_
    rintro d ⟨_,a,ha,b,hb,_,_,h,_⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,h⟩
  let D := insert (0 : ℤ) hf.toFinset
  have hd : D.card = (CommonDifferencesThreeTermAP A).ncard + 1 := by
    have h : 0 ∉ hf.toFinset := fun hz => (hf.mem_toFinset.mp hz).1 rfl
    dsimp only [D]
    rw [card_insert_of_notMem h,Set.ncard_eq_toFinset_card _ hf]
  have rows (d : ℤ) (h : d ∈ D) :
      ∃ a b c : ℤ, a ∈ A ∧ b ∈ M ∧ c ∈ A ∧ b-a = d ∧ c-b = d := by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨b₀,b₀,b₀,hb₀,hm,hb₀,sub_self _,sub_self _⟩
    obtain ⟨he,a,ha,b,hb,c,hc,h,h'⟩ := hf.mem_toFinset.mp h
    exact ⟨a,b,c,ha,inner he ha hb hc h h',hc,h,h'⟩
  choose! a b c ha hb hc h₃ h₄ using rows
  let edge (d : ℤ) := (c d,a d)
  have diff (d : ℤ) (h : d ∈ D) : (edge d).1 - (edge d).2 = 2*d := by
    have := h₃ d h
    have := h₄ d h
    dsimp only [edge]
    omega
  have hi : Set.InjOn edge (↑D) := by
    intro u hu v hv he
    have h := diff u hu
    rw [he,diff v hv] at h
    omega
  refine ⟨D.image edge,(card_image_of_injOn hi).trans hd,?_,?_,?_,?_⟩
  · refine card_le_card (image_subset_iff.mpr ?_)
    intro p hp
    obtain ⟨d,h,rfl⟩ := mem_image.mp hp
    exact hc d h
  · refine card_le_card (image_subset_iff.mpr ?_)
    intro p hp
    obtain ⟨d,h,rfl⟩ := mem_image.mp hp
    exact ha d h
  · refine (card_le_card (t := M.image (fun z => 2*z))
      (image_subset_iff.mpr ?_)).trans (card_image_le.trans hcM.le)
    intro p hp
    obtain ⟨d,h,rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨_,hb d h,?_⟩
    have := h₃ d h
    have := h₄ d h
    dsimp only [edge]
    omega
  · intro p hp q hq he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (show p ∈ D.image edge from hp)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (show q ∈ D.image edge from hq)
    change (edge u).1 - (edge u).2 = (edge v).1 - (edge v).2 at he
    rw [diff u hu,diff v hv] at he
    exact congrArg edge (by omega)

/-- A quantitative deficit at the optimal exponent whenever a progression exists. -/
theorem common_differences_deficit (A : Finset ℤ)
    (hA : (CommonDifferencesThreeTermAP A).Nonempty) :
    (((CommonDifferencesThreeTermAP A).ncard + (1 : ℝ)) ^ kitExponent)^11 ≤
      (A.card : ℝ)^10 * ((A.card-2 : ℕ) : ℝ) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    thin_projection (interior_profile A hA) (Nat.succ_pos _) (Nat.sub_le _ _)

private theorem power_margin (a : ℝ) (ha : 2 ≤ a) :
    a^10 * (a-2) ≤ (a-2/11)^11 := by
  have ha' : 0 ≤ a := by linarith
  have hp : 0 ≤ a-2/11 := by linarith
  have aux (n : ℕ) :
      a^n * (a - ((n:ℝ)+1)*(2/11)) ≤ (a-2/11)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (a-2/11) (n+1),pow_succ a n,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hp)
      rw [mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha' n)
      linarith only [Nat.cast_nonneg (α := ℝ) n]
  simpa only [show ((10 : ℕ) : ℝ) + 1 = 11 by norm_num,
    show (11 : ℝ) * (2 / 11) = 2 by norm_num] using aux 10

/-- The loss in the number of points is bounded away from zero uniformly. -/
theorem common_differences_additive (A : Finset ℤ) (hA : 2 ≤ A.card) :
    ((CommonDifferencesThreeTermAP A).ncard + (1 : ℝ)) ^ kitExponent + 2/11 ≤
      (A.card : ℝ) := by
  have hp : (2 : ℝ) ≤ A.card := by exact_mod_cast hA
  by_cases h : (CommonDifferencesThreeTermAP A).Nonempty
  · have hu := common_differences_deficit A h
    rw [Nat.cast_sub hA,Nat.cast_ofNat] at hu
    apply (le_sub_iff_add_le).mp
    refine (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by decide : 11 ≠ 0)).mp ?_
    exact hu.trans (power_margin _ hp)
  rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty,Nat.cast_zero,zero_add,one_rpow]
  linarith

/-- No integer set of size at least two attains the signed endpoint bound. -/
theorem common_differences_strict (A : Finset ℤ) (hA : 2 ≤ A.card) :
    ((CommonDifferencesThreeTermAP A).ncard + (1 : ℝ)) ^ kitExponent < (A.card : ℝ) := by
  linarith only [common_differences_additive A hA]

end Erdos650Three
#print axioms Erdos650Three.common_differences_deficit
#print axioms Erdos650Three.common_differences_additive
#print axioms Erdos650Three.common_differences_strict

-- AllWidths

/-!
# The Big-O question for signed gaps is an explicit finite rank test
-/
set_option autoImplicit false
namespace Erdos650Three
open Real Filter Erdos1097

private theorem cap_inactive {m : ℕ} (hm : 4 ≤ m) :
    20597/10000 * ((m-1 : ℕ) : ℝ)^kitExponent ≤ (m:ℝ) := by
  let z := ((m-4 : ℕ) : ℝ)
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have he : (m : ℝ) = z+4 := by unfold z; exact_mod_cast (show m = m-4+4 by omega)
  have hf : ((m-1 : ℕ) : ℝ) = z+3 := by unfold z; exact_mod_cast (show m-1 = m-4+3 by omega)
  rw [hf,he]
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  have hx : kitExponent * (↑(5:ℕ) : ℝ) ≤ (↑(3:ℕ) : ℝ) := by
    norm_num
    linarith [f3_growth.2.2.2]
  have hv := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ z+3) hx
  rw [rpow_natCast] at hv
  apply le_trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ (20597/10000)^5))
  linarith only [show 0 ≤ z^5 by positivity,show 0 ≤ z^4 by positivity,
    show 0 ≤ z^3 by positivity,show 0 ≤ z^2 by positivity,hz]

/-- The coefficient bound applies even when the width changes with m. -/
theorem width_coefficient {w : ℝ} (hw : 3 ≤ w) {m : ℕ} (hm : 4 ≤ m) :
    20597/10000 * ((m-1 : ℕ):ℝ) ^ kitExponent ≤ (widthRank w m:ℝ) := by
  have h := f3_coefficient m
  rw [min_eq_right (cap_inactive hm)] at h
  exact h.trans (by exact_mod_cast f3_le_widthRank hw m)

/-- Arbitrary implied constants on the progression side correspond to
an explicit, uncapped test on every finite matching size from four on. -/
theorem common_differences_iff_width {c : ℝ} (hc : 0 < c)
    (w : ℕ → ℝ) (hw : ∀ m, w m ∈ Set.Ico (3:ℝ) 4) :
    (∃ C > (0 : ℝ), ∀ A : Finset ℤ,
      (CommonDifferencesThreeTermAP A).ncard ≤ C * (A.card : ℝ) ^ c) ↔
    ∀ m : ℕ, 4 ≤ m →
      20597/10000 * ((m-1 : ℕ):ℝ) ^ (1/c) ≤ (widthRank (w m) m:ℝ) := by
  rw [common_differences_iff_projection hc, projection_iff]
  constructor
  · intro h m hm
    exact le_trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m-1 by omega)) h)
        (by norm_num)) (width_coefficient (hw m).1 hm)
  intro h
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun m : ℕ => 1/c - (1/c * log 2)/log m) atTop (nhds (1/c)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := 1/c)).sub (hlog.const_div_atTop (1/c * log 2))
  apply le_of_tendsto_of_tendsto ht (width_log_limit w hw)
  filter_upwards [eventually_ge_atTop 4] with m hm
  have hp : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hhalf : (m:ℝ)/2 ≤ ((m-1 : ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show m ≤ (m-1)*2 by omega)
  have hu : ((m:ℝ)/2)^(1/c) ≤ (widthRank (w m) m:ℝ) := by
    apply le_trans _ (h m hm)
    exact (rpow_le_rpow (by positivity) hhalf (by positivity : 0 ≤ 1/c)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hv := log_le_log (by positivity) hu
  rw [log_rpow (by positivity),log_div (by positivity) (by norm_num),mul_sub] at hv
  have hv' := div_le_div_of_nonneg_right hv (log_pos hp).le
  rwa [sub_div,mul_div_cancel_right₀ _ (log_pos hp).ne'] at hv'

end Erdos650Three
#print axioms Erdos650Three.width_coefficient
#print axioms Erdos650Three.common_differences_iff_width

#print axioms Erdos650Three.hall_coefficient
#print axioms Erdos650Three.hall_coefficient_large

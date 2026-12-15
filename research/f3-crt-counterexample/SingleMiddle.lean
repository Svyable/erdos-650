import DirectionTransfer

/-! Single middle hits, the cost of discarding repeated hits, and an obstruction
to removing the cap at size five. -/
set_option autoImplicit false
namespace Erdos650Three
open Real Finset Erdos650Projection Lower

lemma projection_weighted {x y u : ℝ} (r s : ℕ)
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

private theorem single_mean {a x k t : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hk : 0 ≤ k) (hp : a ≤ x^2) (hs : 2*x+k ≤ t) :
    (25466/10000 : ℝ)^22 * max (a^6*(k*k)^5) (a^10*(k*k)) ≤ t^22 := by
  rcases hx.eq_or_lt with h | hx
  · have hz : a = 0 := by nlinarith
    simpa [hz] using (show 0 ≤ t^22 by positivity)
  rcases hk.eq_or_lt with h | hk
  · simpa [← h] using (show 0 ≤ t^22 by positivity)
  have ht : 0 < t := by linarith
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · calc
      _ ≤ ((44/12:ℝ)^12*(22/10)^10) * ((x^2)^6*(k*k)^5) := by
        apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
        gcongr
      _ = (44/12*x)^12 * (22/10*k)^10 := by ring
      _ ≤ t^(12+10) := projection_weighted 12 10 (by positivity) (by positivity) ht (by norm_num; linarith)
      _ = t^22 := by rfl
  · calc
      _ ≤ ((44/20:ℝ)^20*(22/2)^2) * ((x^2)^10*(k*k)^1) := by
        simp only [pow_one]
        apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
        gcongr
      _ = (44/20*x)^20 * (22/2*k)^2 := by ring
      _ ≤ t^(20+2) := projection_weighted 20 2 (by positivity) (by positivity) ht (by norm_num; linarith)
      _ = t^22 := by rfl

private theorem profile_rank {m l k r : ℕ}
    (h : WindowBound m l r k) (hm : 0 < m) :
    25466 / 10000 * (m:ℝ) ^ kitExponent ≤ ((l+k+r : ℕ) : ℝ) := by
  have hp := h.mul h.swap
  rw [mul_comm r l] at hp
  have h₁ := balanced_projection hp (by positivity)
  have h₂ := single_mean (a := (l:ℝ)*r) (x := ((l:ℝ)+r)/2)
    (k := (k:ℝ)) (t := ((l+k+r : ℕ):ℝ)) (by positivity) (by positivity) (by positivity)
    (by nlinarith [sq_nonneg ((l:ℝ)-r)]) (by push_cast; linarith)
  rw [Nat.cast_mul l r, Nat.cast_mul k k] at h₁
  apply le_of_pow_le_pow_left₀ (n := 22) (by norm_num) (by positivity)
  have h₃ := (mul_le_mul_of_nonneg_left h₁
    (show (0:ℝ) ≤ (25466/10000)^22 by positivity)).trans h₂
  rw [Nat.cast_mul m m, Real.mul_rpow (by positivity) (by positivity)] at h₃
  convert h₃ using 1
  ring

/-- Labels with just one hit in the half-open middle interval. -/
noncomputable def singles (x : ℝ) (N : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter fun a => x+2*N < (first (x+N) a : ℝ) + a

noncomputable def centerSize (x : ℝ) (N : ℕ) (T : Finset ℕ) :=
  (T.filter fun b : ℕ => x+N < (b:ℝ)).card -
    (T.filter fun b : ℕ => x+2*N < (b:ℝ)).card

theorem single_geometry
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T)
    (onlyOne : ∀ a ∈ A, x+2*N < (first (x+N) a : ℝ) + a)
    (hn : A.Nonempty) :
    ∃ l k r, T.card = l+k+r ∧ centerSize x N T = k ∧ WindowBound A.card l r k := by
  obtain ⟨a,ha⟩ := hn
  have hN := (hA a ha).1.trans (hA a ha).2
  let L := T.filter (fun b : ℕ => (b : ℝ) ≤ x+N)
  let P := T.filter (fun b : ℕ => x+N < (b : ℝ))
  let M := P.filter (fun b : ℕ => (b : ℝ) ≤ x+2*N)
  let R := T.filter (fun b : ℕ => x+2*N < (b : ℝ))
  have hL : L.card + P.card = T.card := by
    simpa only [L,P,not_le] using
      card_filter_add_card_filter_not (s := T) (fun b : ℕ => (b : ℝ) ≤ x+N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hP : M.card + R.card = P.card := by
    have hr : R = P.filter (fun b : ℕ => x+2*N < (b : ℝ)) := by
      ext b
      simp only [R,P,mem_filter]
      exact ⟨fun ⟨hb,h⟩ => ⟨⟨hb,by linarith⟩,h⟩,fun ⟨⟨hb,_⟩,h⟩ => ⟨hb,h⟩⟩
    rw [hr]
    simpa only [M,not_le] using
      card_filter_add_card_filter_not (s := P) (fun b : ℕ => (b : ℝ) ≤ x+2*N)
  have neighbors (a : ℕ) (ha : a ∈ A) (z : ℕ)
      (hl : x+N < (z : ℝ)) (hr : (z : ℝ) ≤ x+2*N) (hd : a ∣ z) :
      a ≤ z ∧ z ∈ M ∧ z-a ∈ T ∧ z+a ∈ T := by
    have hn : (a : ℝ) < N := by exact_mod_cast (hA a ha).2
    have hz : a ≤ z := by exact_mod_cast (show (a : ℝ) ≤ z by linarith)
    refine ⟨hz,mem_filter.mpr ⟨mem_filter.mpr ⟨cover a ha z ⟨by linarith,by linarith⟩ hd,hl⟩,hr⟩,
      cover a ha _ ?_ (Nat.dvd_sub hd (dvd_refl a)),cover a ha _ ?_ (dvd_add hd (dvd_refl a))⟩
    · rw [Nat.cast_sub hz]
      exact ⟨by linarith,by linarith⟩
    · rw [Nat.cast_add]
      exact ⟨by linarith,by linarith⟩
  have h : WindowBound A.card L.card R.card M.card := by
    apply Lower.bound_of_rows
    intro a ha
    let z := first (x+N) a
    obtain ⟨hl,hu⟩ := first_bounds (x := x+N) (by positivity) (hA a ha).1
    have hn : (a : ℝ) < N := by exact_mod_cast (hA a ha).2
    obtain ⟨hz,hm,h₁,h₂⟩ := neighbors a ha z hl (by dsimp [z]; linarith) (first_dvd _ _)
    refine ⟨z-a,z+a,z,mem_filter.mpr ⟨h₁,?_⟩,mem_filter.mpr ⟨h₂,?_⟩,hm,by omega,by omega⟩
    · rw [Nat.cast_sub hz]
      dsimp [z]
      linarith
    · rw [Nat.cast_add]
      exact onlyOne a ha
  exact ⟨L.card,M.card,R.card,by omega,show P.card-R.card = M.card by omega,h⟩

theorem single_bound
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T)
    (onlyOne : ∀ a ∈ A, x+2*N < (first (x+N) a : ℝ) + a) :
    25466 / 10000 * (A.card:ℝ) ^ kitExponent ≤ (T.card:ℝ) := by
  by_cases hn : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,
      Real.zero_rpow (by linarith [kitExponent_ge] : kitExponent ≠ 0),mul_zero]
    positivity
  obtain ⟨l,k,r,he,_,h⟩ := single_geometry x hx N A T hA cover onlyOne hn
  rw [he]
  exact profile_rank h (card_pos.mpr hn)

/-- Scaling by a retained fraction costs at most its inverse to the 3/5. -/
private theorem retain {a b t c r : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hr : 1 ≤ r) (hs : a ≤ r*b)
    (hnum : c^5*r^3 ≤ (25466/10000)^5)
    (ht : 25466/10000 * b^kitExponent ≤ t) : c*a^kitExponent ≤ t := by
  have hp : 0 ≤ kitExponent := by linarith [kitExponent_ge]
  have h : c*r^kitExponent ≤ 25466/10000 := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by norm_num)
    rw [mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ r)]
    have he : kitExponent * (↑(5:ℕ) : ℝ) ≤ (↑(3:ℕ) : ℝ) := by
      norm_num
      linarith [f3_growth.2.2.2]
    have hu := rpow_le_rpow_of_exponent_le hr he
    rw [rpow_natCast] at hu
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hnum
  calc
    _ ≤ c*(r*b)^kitExponent := mul_le_mul_of_nonneg_left (rpow_le_rpow ha hs hp) hc
    _ = c*r^kitExponent*b^kitExponent := by rw [mul_rpow (by linarith : 0 ≤ r) hb, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity)).trans ht

/-- An unconditional estimate after deleting repeated middle hits, and
two sufficient conditions on the observed number of single hits. -/
theorem middle_thresholds
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) :
    let s := (singles x N A).card
    25466/10000 * (s:ℝ)^kitExponent ≤ (T.card:ℝ) ∧
    (5*A.card ≤ 6*s → 227/100 * (A.card:ℝ)^kitExponent ≤ (T.card:ℝ)) ∧
    (36*A.card ≤ 37*s → 25039/10000 * (A.card:ℝ)^kitExponent ≤ (T.card:ℝ)) := by
  classical
  have hh := single_bound x hx N (singles x N A) T
    (fun a h => hA a (mem_filter.mp h).1)
    (fun a h => cover a (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨hh,fun h => retain (r := 6/5) (by positivity) (by positivity) (by norm_num)
    (by norm_num) ?_ (by norm_num) hh,fun h => retain (r := 37/36)
    (by positivity) (by positivity) (by norm_num) (by norm_num) ?_ (by norm_num) hh⟩
  · have hh' : 5*(A.card:ℝ) ≤ 6*((singles x N A).card:ℝ) := by exact_mod_cast h
    linarith
  · have hh' : 36*(A.card:ℝ) ≤ 37*((singles x N A).card:ℝ) := by exact_mod_cast h
    linarith

/-- A coefficient valid without a cap from size five must be below 2.35. -/
theorem coefficient_ceiling {c : ℝ}
    (h : ∀ m : ℕ, 5 ≤ m → c*((m-1:ℕ):ℝ)^kitExponent ≤ (f3 m:ℝ)) :
    c < 235/100 := by
  have hf : f3 5 ≤ 5 := by
    apply csSup_le
    · refine ⟨0, ?_⟩
      intro N A hA hm x hx
      refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro i; exact Fin.elim0 i
    intro r hr
    obtain ⟨a,_,ha,_,hm,_,_⟩ :=
      hr 5 (Finset.Icc 1 5) (by rfl) (by decide) 1 (by norm_num)
    let a' : Fin r → (Finset.Icc 1 5 : Finset ℕ) := fun i => ⟨a i, hm i⟩
    have hi : Function.Injective a' := fun i j hij => ha (congrArg Subtype.val hij)
    simpa using Fintype.card_le_of_injective a' hi
  have hu := h 5 le_rfl
  norm_num at hu
  have he : kitExponent * (↑(11:ℕ) : ℝ) ≥ (↑(6:ℕ) : ℝ) := by
    norm_num
    linarith [kitExponent_ge]
  have hp := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) he
  rw [rpow_natCast, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)] at hp
  by_contra! hc
  have ht : (235/100:ℝ)*4^kitExponent ≤ 5 :=
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans hu).trans (by exact_mod_cast hf)
  have hz := pow_le_pow_left₀ (by positivity) ht 11
  rw [mul_pow] at hz
  linarith only [hp,hz]

end Erdos650Three

#print axioms Erdos650Three.single_bound
#print axioms Erdos650Three.middle_thresholds
#print axioms Erdos650Three.coefficient_ceiling

namespace Erdos650Three
open Finset

/-- Any failed coefficient has an actual small neighborhood witness.
The two clauses force a positive proportion of labels with repeat hits. -/
theorem repeat_witness (m : ℕ) {c : ℝ}
    (hc : c = 227/100 ∨ c = 25039/10000)
    (fail : (f3 m:ℝ) < min (m:ℝ) (c*((m-1:ℕ):ℝ)^kitExponent)) :
    ∃ (x : ℝ) (N : ℕ) (A T : Finset ℕ), 1 ≤ x ∧
      (∀ a ∈ A, 0 < a ∧ a < N) ∧
      (∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T) ∧
      A.card ≤ m ∧ T.card ≤ A.card ∧ T.card ≤ f3 m ∧
      (T.card:ℝ) < c*(A.card:ℝ)^kitExponent ∧
      (c = 227/100 → 6*(singles x N A).card < 5*A.card) ∧
      (c = 25039/10000 → 37*(singles x N A).card < 36*A.card) := by
  by_contra h
  apply (not_le.mpr fail)
  apply hall_coefficient m (by rcases hc with rfl|rfl <;> norm_num)
  intro x hx N A T ha cover hm ht hf
  by_contra! bad
  have hp := middle_thresholds x (by linarith) N A T ha cover
  apply h
  refine ⟨x,N,A,T,hx,ha,cover,hm,ht,hf,bad,?_,?_⟩
  · intro he
    rw [he] at bad
    exact lt_of_not_ge fun hh => (not_le.mpr bad) (hp.2.1 hh)
  · intro he
    rw [he] at bad
    exact lt_of_not_ge fun hh => (not_le.mpr bad) (hp.2.2 hh)

end Erdos650Three
#print axioms Erdos650Three.repeat_witness

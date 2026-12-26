import KitGrowth

/-!
# From three finite digit inventories to an exponent bound

The classical construction of Katz and Tao uses three values per position
and six differences. The explicit witness here uses six values and twenty
differences. We only require the differences to fit into the radix.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

/-- A finite certificate with at most r values per position, and m gaps.
The gap digits must be smaller than the radix, but entries may carry. -/
structure DigitKit (r m : ℕ) where
  radix : ℕ
  pos : 0 < radix
  U : Finset ℕ
  V : Finset ℕ
  W : Finset ℕ
  gaps : Finset ℕ
  start : ℕ → ℕ
  first : U.card ≤ r
  middle : V.card ≤ r
  last : W.card ≤ r
  size : gaps.card = m
  valid : ∀ d ∈ gaps, d < radix ∧ start d ∈ U ∧
    start d + d ∈ V ∧ start d + 2*d ∈ W

variable {r m : ℕ}

theorem DigitKit.bandPowers (H : DigitKit r m) (k : ℕ) :
    ∃ (A B C D : Finset ℕ) (p : ℕ → ℕ), A.card ≤ H.U.card^k ∧ B.card ≤ H.V.card^k ∧ C.card ≤ H.W.card^k ∧
      D.card = m^k ∧ ∀ d ∈ D, p d ∈ A ∧ p d+d ∈ B ∧ p d+2*d ∈ C := by
  induction k with
  | zero =>
    refine ⟨{0},{0},{0},{0}, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | succ k ih =>
    obtain ⟨A,B,C,D,p,ha,hb,hc,hd,hp⟩ := ih
    let f (z : ℕ × ℕ) := z.1 + H.radix*z.2
    have bound (T S : Finset ℕ) (hs : S.card ≤ T.card^k) :
        ((T ×ˢ S).image f).card ≤ T.card^(k+1) := by
      refine card_image_le.trans ?_
      rw [card_product,pow_succ']
      exact Nat.mul_le_mul_left _ hs
    have recover (z : ℕ × ℕ) (hz : z ∈ H.gaps ×ˢ D) :
        f z % H.radix = z.1 ∧ f z / H.radix = z.2 := by
      have hz' := (H.valid _ (mem_product.mp hz).1).1
      dsimp [f]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz',
          Nat.add_mul_div_left _ _ H.pos, Nat.div_eq_of_lt hz', zero_add]
      exact ⟨rfl,rfl⟩
    have hi : Set.InjOn f (↑(H.gaps ×ˢ D)) := by
      intro v hv w hw h
      have h1 := recover v hv
      have h2 := recover w hw
      rw [h] at h1
      exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
    refine ⟨(H.U ×ˢ A).image f,(H.V ×ˢ B).image f,(H.W ×ˢ C).image f,(H.gaps ×ˢ D).image f,
      fun d => H.start (d%H.radix) + H.radix*p (d/H.radix), bound _ _ ha,
      bound _ _ hb,bound _ _ hc,?_,?_⟩
    · rw [card_image_of_injOn hi,card_product,hd,H.size,pow_succ']
    intro d h
    obtain ⟨⟨x,y⟩,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨_,x1,x2,x3⟩ := H.valid x hx
    obtain ⟨y1,y2,y3⟩ := hp y hy
    obtain ⟨h1,h2⟩ := recover _ hz
    simp only [h1,h2]
    exact ⟨mem_image.mpr ⟨(_, _),mem_product.mpr ⟨x1,y1⟩,rfl⟩,
      mem_image.mpr ⟨(_, _),mem_product.mpr ⟨x2,y2⟩,by dsimp [f]; ring⟩,
      mem_image.mpr ⟨(_, _),mem_product.mpr ⟨x3,y3⟩,by dsimp [f]; ring⟩⟩

theorem DigitKit.power (H : DigitKit r m) (k : ℕ) : K (m^k) ≤ 3 * r^k := by
  obtain ⟨A,B,C,D,p,ha,hb,hc,hd,hp⟩ := H.bandPowers k
  have hua := ha.trans (Nat.pow_le_pow_left H.first k)
  have hvb := hb.trans (Nat.pow_le_pow_left H.middle k)
  have hwc := hc.trans (Nat.pow_le_pow_left H.last k)
  let T := A ∪ (B.image (·+1)) ∪ (C.image (·+2))
  let E := D.image (·+1)
  have ht : T.card ≤ 3 * r^k := by
    have h1 := card_union_le A (B.image (·+1))
    have h2 := card_union_le (A ∪ B.image (·+1)) (C.image (·+2))
    have h3 : (B.image (·+1)).card ≤ B.card := card_image_le
    have h4 : (C.image (·+2)).card ≤ C.card := card_image_le
    dsimp [T]
    omega
  refine le_trans (K_le_of_kit ⟨E,fun d => p (d-1),?_,?_⟩) ht
  · rw [show E = D.image (·+1) by rfl,card_image_of_injective _ (by intro a b h; dsimp at h; omega),hd]
  intro d h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2,h3⟩ := hp u hu
  simp only [Nat.add_sub_cancel]
  exact ⟨Nat.succ_pos _,mem_union_left _ (mem_union_left _ h1),
    mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,h2,by omega⟩)),
    mem_union_right _ (mem_image.mpr ⟨_,h3,by omega⟩)⟩

theorem DigitKit.exponent (H : DigitKit r m) (hr : 0 < r) (hm : 2 ≤ m) :
    kitExponent ≤ log r / log m := by
  have hlog : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  apply (le_div_iff₀ hlog).mpr
  by_contra! ht
  have hd := sub_pos.mpr ht
  obtain ⟨k,hk⟩ := exists_nat_gt (log 3 / (kitExponent * log m - log r))
  have kpos : 0 < k := by
    have hk' : 0 < (k : ℝ) := lt_trans (div_pos (log_pos (by norm_num)) hd) hk
    exact_mod_cast hk'
  have hn : 2 ≤ m^k := hm.trans
    ((show m ≤ m^1 by simp).trans (Nat.pow_le_pow_right (by omega) kpos))
  have hp : 0 < log ((m^k : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < m^k from hn))
  have h1 := (le_div_iff₀ hp).mp (kitExponent_le_ratio hn)
  have h2 : log (K (m^k)) ≤ log (3 * (r : ℝ)^k) :=
    log_le_log (by exact_mod_cast (K_pos (show 0 < m^k by omega)))
      (by exact_mod_cast H.power k)
  push_cast at h1
  rw [log_pow] at h1
  rw [log_mul (by norm_num) (by positivity), log_pow] at h2
  have := (div_lt_iff₀ hd).mp hk
  linarith

private def twentyStart (d : ℕ) : ℕ :=
  if d = 1 ∨ d = 3 ∨ d = 9 then 20
  else if d = 2 ∨ d = 4 ∨ d = 5 ∨ d = 11 then 18
  else if d = 6 ∨ d = 7 ∨ d = 15 then 14
  else if d = 8 ∨ d = 16 ∨ d = 17 then 6
  else if d = 12 ∨ d = 18 ∨ d = 19 ∨ d = 21 then 2
  else 0

/-- Twenty gaps between one and twenty-two. The two missing gaps are 10 and 13. -/
def twenty : DigitKit 6 20 where
  radix := 23
  pos := by decide
  U := {0,2,6,14,18,20}
  V := {14,20,21,22,23,29}
  W := {22,26,28,38,40,44}
  gaps := {1,2,3,4,5,6,7,8,9,11,12,14,15,16,17,18,19,20,21,22}
  start := twentyStart
  first := by decide
  middle := by decide
  last := by decide
  size := by decide
  valid := by decide

theorem K_twenty_power (k : ℕ) : K (20^k) ≤ 3 * 6^k := twenty.power k

theorem kitExponent_le : kitExponent ≤ log 6 / log 20 := by
  simpa using twenty.exponent (by decide) (by decide)

theorem log_ratio_lt : log 6 / log 20 < 3 / 5 := by
  have h : log ((6 : ℝ)^5) < log ((20 : ℝ)^3) :=
    log_lt_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h
  apply (div_lt_iff₀ (log_pos (by norm_num : (1 : ℝ) < 20))).mpr
  norm_num at h
  linarith

/-- The matching exponent exists and is strictly below three fifths. -/
theorem f3_growth :
    Filter.Tendsto (fun m : ℕ => log (f3 m)/log m) Filter.atTop (nhds kitExponent) ∧
    6/11 ≤ kitExponent ∧ kitExponent ≤ log 6 / log 20 ∧ kitExponent < 3/5 :=
  ⟨f3_log_limit,kitExponent_ge,kitExponent_le,kitExponent_le.trans_lt log_ratio_lt⟩

end Erdos650Three
#print axioms Erdos650Three.DigitKit.power
#print axioms Erdos650Three.DigitKit.exponent
#print axioms Erdos650Three.K_twenty_power
#print axioms Erdos650Three.kitExponent_le
#print axioms Erdos650Three.log_ratio_lt
#print axioms Erdos650Three.f3_growth

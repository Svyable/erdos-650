import KatzTao
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# A five-term projection count

For each signed step choose one progression with successive points in
`O, M, M, M, T`. Two applications of the finite Cauchy–Schwarz count
`Lower.KT.pairs_bound` reduce the estimate to decoding three points.
The unrestricted bound allows arbitrary signed steps. For nonzero steps
two translated triples per step and the whole diagonal are excluded.
The last theorem applies the result to a window with real endpoints.
-/

set_option autoImplicit false

namespace Erdos650Three
open Finset Lower.KT

/-- Bound the number of distinct signed steps by the sizes of the position sets. -/
theorem five_terms_target (D O M T : Finset ℤ) (u : ℤ → ℤ)
    (h0 : ∀ d ∈ D, u d ∈ O)
    (h1 : ∀ d ∈ D, u d + d ∈ M)
    (h2 : ∀ d ∈ D, u d + 2 * d ∈ M)
    (h3 : ∀ d ∈ D, u d + 3 * d ∈ M)
    (h4 : ∀ d ∈ D, u d + 4 * d ∈ T)
    (C : Finset (ℤ × ℤ × ℤ))
    (accept : ∀ p ∈ M, ∀ q ∈ M, ∀ r ∈ T, ∀ e ∈ D,
      q + r - 2*p = 3*e → (p,q,r) ∈ C) :
    D.card ^ 4 ≤ O.card ^ 2 * M.card ^ 2 * C.card := by
  -- First pair steps with a common start.
  let V := pairs D u
  have hi : D.image u ⊆ O := image_subset_iff.mpr h0
  have hV : D.card ^ 2 ≤ O.card * V.card :=
    (pairs_bound D u).trans (Nat.mul_le_mul_right _ (card_le_card hi))
  -- Next match both positions one step from the start.
  let f := fun p : ℤ × ℤ => (u p.1 + p.1, u p.2 + p.2)
  let W := pairs V f
  have hf : V.image f ⊆ M ×ˢ M := by
    rw [image_subset_iff]
    intro p hp
    obtain ⟨⟨ha, hb⟩, _⟩ := mem_pairs.mp hp
    exact mem_product.mpr ⟨h1 _ ha, h1 _ hb⟩
  have hW : V.card ^ 2 ≤ M.card ^ 2 * W.card := by
    have b := card_le_card hf
    rw [card_product, ← sq] at b
    exact (pairs_bound V f).trans (Nat.mul_le_mul_right _ b)
  let enc := fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    (u p.1.1 + 2 * p.1.1, u p.1.2 + 3 * p.1.2, u p.2.1 + 4 * p.2.1)
  have hinj : W.card ≤ C.card := by
    apply card_le_card_of_injOn enc
    · rintro ⟨⟨a,b⟩,c,d⟩ hp
      simp only [Finset.mem_coe, W, V, mem_pairs, f, Prod.mk.injEq] at hp
      apply accept _ (h2 a hp.1.1.1.1) _ (h3 b hp.1.1.1.2)
        _ (h4 c hp.1.2.1.1) d hp.1.2.1.2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩ hp ⟨⟨A, B⟩, C, E⟩ hq eq
      simp only [Finset.mem_coe, W, V, mem_pairs, f, Prod.mk.injEq] at hp hq
      simp only [enc, Prod.mk.injEq] at eq ⊢
      -- The code (P, Q, R) recovers 3d = Q - 2P + R, then the start u d.
      have hd : d = E := by omega
      subst E
      omega
  calc
    D.card ^ 4 = (D.card ^ 2) ^ 2 := by ring
    _ ≤ (O.card * V.card) ^ 2 := Nat.pow_le_pow_left hV 2
    _ = O.card ^ 2 * V.card ^ 2 := mul_pow _ _ _
    _ ≤ O.card ^ 2 * (M.card ^ 2 * W.card) := Nat.mul_le_mul_left _ hW
    _ ≤ O.card ^ 2 * (M.card ^ 2 * C.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinj)
    _ = _ := by ring

theorem five_terms (D O M T : Finset ℤ) (u : ℤ → ℤ)
    (h0 : ∀ d ∈ D, u d ∈ O)
    (h1 : ∀ d ∈ D, u d + d ∈ M)
    (h2 : ∀ d ∈ D, u d + 2 * d ∈ M)
    (h3 : ∀ d ∈ D, u d + 3 * d ∈ M)
    (h4 : ∀ d ∈ D, u d + 4 * d ∈ T) :
    D.card ^ 4 ≤ O.card ^ 2 * M.card ^ 4 * T.card := by
  have b := five_terms_target D O M T u h0 h1 h2 h3 h4 (M ×ˢ (M ×ˢ T))
    (fun _ hp _ hq _ hr _ _ _ => mem_product.mpr ⟨hp,mem_product.mpr ⟨hq,hr⟩⟩)
  rw [card_product,card_product] at b
  exact b.trans_eq (by ring)

/-- The diagonal and two centered progressions per step are unavailable
to the decoder. Count both losses without assuming the starts are distinct. -/
theorem five_terms_defect (D O M T : Finset ℤ) (u : ℤ → ℤ)
    (h0 : ∀ d ∈ D, u d ∈ O)
    (h1 : ∀ d ∈ D, u d + d ∈ M)
    (h2 : ∀ d ∈ D, u d + 2 * d ∈ M)
    (h3 : ∀ d ∈ D, u d + 3 * d ∈ M)
    (h4 : ∀ d ∈ D, u d + 4 * d ∈ T)
    (nz : 0 ∉ D) (sub : M ⊆ T) :
    D.card ^ 4 + O.card ^ 2 * M.card ^ 2 * (M.card + 2 * D.card) ≤
      O.card ^ 2 * M.card ^ 4 * T.card := by
  let pool := M ×ˢ (M ×ˢ T)
  let holes := pool.filter fun z => z.2.1 + z.2.2 = 2*z.1
  have main := five_terms_target D O M T u h0 h1 h2 h3 h4 (pool \ holes) (by
    intro p hp q hq r hr e he eq
    apply mem_sdiff.mpr
    refine ⟨mem_product.mpr ⟨hp,mem_product.mpr ⟨hq,hr⟩⟩,?_⟩
    intro bad
    have zero : q + r = 2*p := (mem_filter.mp bad).2
    exact nz ((show e = 0 by omega) ▸ he))
  let diag := M.image (fun p => (p,p,p))
  have sd : diag ⊆ holes := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_product.mpr ⟨hp,sub hp⟩⟩,
      (two_mul p).symm⟩
  have dc : diag.card = M.card :=
    card_image_of_injective M (by intro a b h; exact congrArg Prod.fst h)
  let g : ℤ × Bool → ℤ × ℤ × ℤ := fun z =>
    let p := if z.2 then u z.1 + 2*z.1 else u z.1 + 3*z.1
    (p,p-z.1,p+z.1)
  have loss : (D ×ˢ (univ : Finset Bool)).card ≤ (holes \ diag).card := by
    apply card_le_card_of_injOn g
    · rintro ⟨d,b⟩ h
      have hd : d ∈ D := (mem_product.mp h).1
      have dn : d ≠ 0 := fun eq => nz (eq ▸ hd)
      let p := if b then u d + 2*d else u d + 3*d
      have pts : p ∈ M ∧ p-d ∈ M ∧ p+d ∈ T := by
        cases b
        · change u d + 3*d ∈ M ∧ u d + 3*d-d ∈ M ∧ u d + 3*d+d ∈ T
          rw [show u d + 3*d-d = u d + 2*d by omega, show u d + 3*d+d = u d + 4*d by omega]
          exact ⟨h3 d hd,h2 d hd,h4 d hd⟩
        · change u d + 2*d ∈ M ∧ u d + 2*d-d ∈ M ∧ u d + 2*d+d ∈ T
          rw [show u d + 2*d-d = u d + d by omega, show u d + 2*d+d = u d + 3*d by omega]
          exact ⟨h2 d hd,h1 d hd,sub (h3 d hd)⟩
      change (p,p-d,p+d) ∈ holes \ diag
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨pts.1,mem_product.mpr pts.2⟩,?_⟩,?_⟩
      · change p-d+(p+d) = 2*p
        omega
      · intro hh
        obtain ⟨x,_,eq⟩ := mem_image.mp hh
        simp only [Prod.mk.injEq] at eq
        omega
    · rintro ⟨d,b⟩ hd ⟨e,c⟩ _ eq
      have hn : d ≠ 0 := fun h => nz (h ▸ (mem_product.mp hd).1)
      simp only [g,Prod.mk.injEq] at eq
      have de : d = e := by omega
      subst e
      cases b <;> cases c <;> simp_all only [Bool.false_eq_true, if_true, if_false,
        Prod.mk.injEq, and_self] <;> omega
  rw [card_product,show (univ : Finset Bool).card = 2 by decide] at loss
  have dh := card_sdiff_add_card_eq_card sd
  have ph := card_sdiff_add_card_eq_card (show holes ⊆ pool from filter_subset _ _)
  have total : (pool \ holes).card + (M.card + 2 * D.card) ≤ pool.card := by omega
  calc
    _ ≤ O.card ^ 2 * M.card ^ 2 * (pool \ holes).card +
        O.card ^ 2 * M.card ^ 2 * (M.card + 2 * D.card) := Nat.add_le_add_right main _
    _ = O.card ^ 2 * M.card ^ 2 * ((pool \ holes).card + (M.card + 2 * D.card)) :=
      (mul_add _ _ _).symm
    _ ≤ O.card ^ 2 * M.card ^ 2 * pool.card := Nat.mul_le_mul_left _ total
    _ = _ := by simp only [pool, card_product]; ring

end Erdos650Three

#print axioms Erdos650Three.five_terms_target
#print axioms Erdos650Three.five_terms
#print axioms Erdos650Three.five_terms_defect

/-! Many middle multiples produce a pair of signed five-term progressions. -/
set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Three
open Finset

noncomputable def middle (x N : ℝ) (T : Finset ℤ) : Finset ℤ :=
  T.filter fun z => x + N < (z : ℝ) ∧ (z : ℝ) ≤ x + 2*N

noncomputable def outer (x N : ℝ) (T : Finset ℤ) : Finset ℤ :=
  T \ middle x N T

noncomputable def hits (x N : ℝ) (T : Finset ℤ) (d : ℤ) : Finset ℤ :=
  (middle x N T).filter fun z => d ∣ z

/-- The endpoints of at least three distinct multiples differ by at least two steps. -/
private lemma span_two {S : Finset ℤ} {d : ℤ} (hS : 3 ≤ S.card)
    (hm : ∀ z ∈ S, d ∣ z) :
    ∃ a ∈ S, ∃ b ∈ S, (∀ z ∈ S, a ≤ z ∧ z ≤ b) ∧ a + 2*d ≤ b := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := min'_mem _ _
  have hb : b ∈ S := max'_mem _ _
  have bounds : ∀ z ∈ S, a ≤ z ∧ z ≤ b :=
    fun z hz => ⟨min'_le S z hz,le_max' S z hz⟩
  refine ⟨a,ha,b,hb,bounds,?_⟩
  have pair : ({a,b} : Finset ℤ).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (pair.trans_lt hS)
  simp only [mem_insert,mem_singleton] at hz'
  have zb := bounds z hz
  have l := Int.le_of_dvd (by omega : 0 < z-a) (Int.dvd_sub (hm z hz) (hm a ha))
  have r := Int.le_of_dvd (by omega : 0 < b-z) (Int.dvd_sub (hm b hb) (hm z hz))
  omega

variable {x N : ℝ} {T : Finset ℤ} {d : ℤ}

/-- The predecessor and successor are strictly inside the full window,
including when a middle multiple coincides with its closed right endpoint. -/
private lemma neighbors (hd : 0 < d) (hn : (d : ℝ) < N)
    (cover : ∀ z : ℤ, d ∣ z → x < (z : ℝ) → (z : ℝ) < x+3*N → z ∈ T)
    {z : ℤ} (hz : z ∈ hits x N T d) : z-d ∈ T ∧ z+d ∈ T := by
  obtain ⟨hz,dz⟩ := mem_filter.mp hz
  obtain ⟨_,l,r⟩ := mem_filter.mp hz
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply cover _ (Int.dvd_sub dz (dvd_refl d)) <;> rw [Int.cast_sub] <;> linarith
  · apply cover _ (Int.dvd_add dz (dvd_refl d)) <;> rw [Int.cast_add] <;> linarith

private lemma between_hits (hn : (d : ℝ) < N) (hd : 0 < d)
    (cover : ∀ z : ℤ, d ∣ z → x < (z : ℝ) → (z : ℝ) < x+3*N → z ∈ T)
    {a b z : ℤ} (ha : a ∈ hits x N T d) (hb : b ∈ hits x N T d)
    (az : a ≤ z) (zb : z ≤ b) (dz : d ∣ z) : z ∈ hits x N T d := by
  have l := ((mem_filter.mp (mem_filter.mp ha).1).2.1).trans_le (Int.cast_le.mpr az)
  have r := (Int.cast_le.mpr zb).trans ((mem_filter.mp (mem_filter.mp hb).1).2.2)
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨cover z dz (by linarith) (by linarith),l,r⟩,dz⟩

/-- Both orientations use three middle terms and start outside the middle. -/
theorem signed_starts (hd : 0 < d) (hn : (d : ℝ) < N)
    (cover : ∀ z : ℤ, d ∣ z → x < (z : ℝ) → (z : ℝ) < x+3*N → z ∈ T)
    (many : 3 ≤ (hits x N T d).card) {e : ℤ} (he : e = d ∨ e = -d) :
    ∃ u ∈ outer x N T, u+e ∈ middle x N T ∧ u+2*e ∈ middle x N T ∧
      u+3*e ∈ middle x N T ∧ u+4*e ∈ T := by
  obtain ⟨a,ha,b,hb,bounds,gap⟩ := span_two many (d := d) (fun _ hz => (mem_filter.mp hz).2)
  have da := (mem_filter.mp ha).2
  have db := (mem_filter.mp hb).2
  rcases he with he | he <;> subst e
  · have out : a-d ∈ outer x N T := by
      refine mem_sdiff.mpr ⟨(neighbors hd hn cover ha).1,fun h => ?_⟩
      have h' := bounds (a-d) (mem_filter.mpr ⟨h,Int.dvd_sub da (dvd_refl d)⟩)
      omega
    have h₁ := between_hits hn hd cover ha hb (by omega : a ≤ a+d) (by omega)
      (Int.dvd_add da (dvd_refl d))
    have h₂ := between_hits hn hd cover ha hb (by omega : a ≤ a+d+d) (by omega)
      (Int.dvd_add (mem_filter.mp h₁).2 (dvd_refl d))
    refine ⟨a-d,out,?_,?_,?_,?_⟩
    · rw [show a-d+d = a by omega]; exact (mem_filter.mp ha).1
    · rw [show a-d+2*d = a+d by omega]; exact (mem_filter.mp h₁).1
    · rw [show a-d+3*d = a+d+d by omega]; exact (mem_filter.mp h₂).1
    · rw [show a-d+4*d = a+d+d+d by omega]; exact (neighbors hd hn cover h₂).2
  · have out : b+d ∈ outer x N T := by
      refine mem_sdiff.mpr ⟨(neighbors hd hn cover hb).2,fun h => ?_⟩
      have h' := bounds (b+d) (mem_filter.mpr ⟨h,Int.dvd_add db (dvd_refl d)⟩)
      omega
    have h₁ := between_hits hn hd cover ha hb (by omega : a ≤ b-d) (by omega)
      (Int.dvd_sub db (dvd_refl d))
    have h₂ := between_hits hn hd cover ha hb (by omega : a ≤ b-d-d) (by omega)
      (Int.dvd_sub (mem_filter.mp h₁).2 (dvd_refl d))
    refine ⟨b+d,out,?_,?_,?_,?_⟩
    · rw [show b+d+ -d = b by omega]; exact (mem_filter.mp hb).1
    · rw [show b+d+2*(-d) = b-d by omega]; exact (mem_filter.mp h₁).1
    · rw [show b+d+3*(-d) = b-d-d by omega]; exact (mem_filter.mp h₂).1
    · rw [show b+d+4*(-d) = b-d-d-d by omega]; exact (neighbors hd hn cover h₂).1

lemma partition (x N : ℝ) (T : Finset ℤ) :
    (outer x N T).card + (middle x N T).card = T.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

/-- T may contain extra points, for instance multiples of labels outside L.
The interval for the middle hits is open on the left and closed on the right. -/
theorem middle_hits_defect (x N : ℝ) (L T : Finset ℤ)
    (labels : ∀ d ∈ L, 0 < d ∧ (d : ℝ) < N)
    (cover : ∀ d ∈ L, ∀ z : ℤ, d ∣ z → x < (z : ℝ) → (z : ℝ) < x+3*N → z ∈ T)
    (many : ∀ d ∈ L, 3 ≤ (hits x N T d).card) :
    (2 * L.card) ^ 4 +
        (outer x N T).card ^ 2 * (middle x N T).card ^ 2 *
          ((middle x N T).card + 4 * L.card) ≤
      (outer x N T).card ^ 2 * (middle x N T).card ^ 4 * T.card := by
  let D := L ∪ L.image Neg.neg
  have dis : Disjoint L (L.image Neg.neg) := by
    apply disjoint_left.mpr
    intro z hz hh
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hh
    exact (not_lt_of_ge (neg_nonpos.mpr (labels d hd).1.le)) (labels _ hz).1
  have size : D.card = 2 * L.card := by
    rw [show D = L ∪ L.image Neg.neg from rfl,card_union_of_disjoint dis,
      card_image_of_injective L neg_injective,two_mul]
  have starts : ∀ e ∈ D, ∃ u ∈ outer x N T, u+e ∈ middle x N T ∧
      u+2*e ∈ middle x N T ∧ u+3*e ∈ middle x N T ∧ u+4*e ∈ T := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact signed_starts (labels e h).1 (labels e h).2 (cover e h) (many e h) (Or.inl rfl)
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact signed_starts (labels d hd).1 (labels d hd).2 (cover d hd) (many d hd) (Or.inr rfl)
  let u := fun e => if h : e ∈ D then Classical.choose (starts e h) else (0 : ℤ)
  have hu (e : ℤ) (h : e ∈ D) : u e ∈ outer x N T ∧ u e+e ∈ middle x N T ∧
      u e+2*e ∈ middle x N T ∧ u e+3*e ∈ middle x N T ∧ u e+4*e ∈ T := by
    simpa only [u,dif_pos h] using Classical.choose_spec (starts e h)
  have nz : 0 ∉ D := by
    intro h
    rcases mem_union.mp h with z | z
    · exact lt_irrefl _ (labels _ z).1
    · obtain ⟨d,hd,e⟩ := mem_image.mp z
      have := (labels _ hd).1
      omega
  rw [show 4 * L.card = 2 * (2 * L.card) by omega, ← size]
  exact five_terms_defect D (outer x N T) (middle x N T) T u
    (fun e h => (hu e h).1) (fun e h => (hu e h).2.1)
    (fun e h => (hu e h).2.2.1) (fun e h => (hu e h).2.2.2.1)
    (fun e h => (hu e h).2.2.2.2) nz (filter_subset _ _)

/-- Polynomial form of the optimization in the five-term argument.
The partition has o outer points and k middle points. -/
lemma opt_product {o k t : ℕ} (split : o + k = t) :
    729 * (o^2 * k^4) ≤ 16 * t^6 := by
  subst t
  have opt : 27 * o * k^2 ≤ 4 * (o + k)^3 := by
    have ident : (4 : ℤ) * (o + k)^3 - 27 * o * k^2 =
        ((k : ℤ) - 2 * o)^2 * (4 * k + o) := by ring
    have nn : (0 : ℤ) ≤ ((k : ℤ) - 2 * o)^2 * (4 * k + o) :=
      mul_nonneg (sq_nonneg _) (by omega)
    rw [← ident] at nn
    exact_mod_cast sub_nonneg.mp nn
  have sq := Nat.pow_le_pow_left opt 2

  calc
    _ = (27 * o * k^2)^2 := by ring
    _ ≤ (4 * (o + k)^3)^2 := sq
    _ = 16 * (o + k)^6 := by ring

/-- Keep the missing codes when optimizing over the partition. -/
theorem five_terms_balance {r o k t : ℕ} (split : o + k = t)
    (h : (2 * r)^4 + o^2 * k^2 * (k + 4*r) ≤ o^2 * k^4 * t) :
    729 * r^4 + t^4 * (k + 4*r) ≤ t^7 := by
  have kt : k ≤ t := by omega
  by_cases rk : r = 0
  · subst r
    simp only [Nat.zero_pow (by decide : 0 < 4),mul_zero,zero_add,add_zero]
    have t3 : t ≤ t^3 := by
      cases t with
      | zero => decide
      | succ n => exact Nat.le_self_pow (by decide) _
    exact (Nat.mul_le_mul_left (t^4) (kt.trans t3)).trans_eq (by ring)
  have kn : k ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have onz : o ≠ 0 := by
    rintro rfl
    simp at h
    omega
  let H := k + 4*r
  have room : H ≤ k^2 * t := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < o^2 * k^2)
    exact ((Nat.le_add_left _ _).trans h).trans_eq (by ring)
  have ker : 729 * (o^2 * k^4) ≤ 16 * t^6 := opt_product split
  have scaled : 16 * k^2 * (729 * r^4) ≤ 16 * t^6 * (k^2*t - H) := by
    apply le_trans _ (Nat.mul_le_mul_right (k^2*t-H) ker)
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    calc
      _ = 729 * k^2 * ((2 * r)^4 + o^2 * k^2 * (k + 4*r)) := by unfold H; ring
      _ ≤ 729 * k^2 * (o^2 * k^4 * t) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have aux : 16 * t^4 * k^2 * H ≤ 16 * t^6 * H := by
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_left (16*t^4) (Nat.pow_le_pow_left kt 2)).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 16 * k^2)
  calc
    _ = 16*k^2*(729*r^4) + 16*t^4*k^2*H := by unfold H; ring
    _ ≤ 16*t^6*(k^2*t-H) + 16*t^6*H := Nat.add_le_add scaled aux
    _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel room]; ring

/-- Window bound with a strict finite saving for every nonempty label set. -/
theorem middle_hits_bound (x N : ℝ) (L T : Finset ℤ)
    (labels : ∀ d ∈ L, 0 < d ∧ (d : ℝ) < N)
    (cover : ∀ d ∈ L, ∀ z : ℤ, d ∣ z → x < (z : ℝ) → (z : ℝ) < x+3*N → z ∈ T)
    (many : ∀ d ∈ L, 3 ≤ (hits x N T d).card) :
    729 * L.card ^ 4 + T.card ^ 4 * ((middle x N T).card + 4 * L.card) ≤ T.card ^ 7 :=
  five_terms_balance (partition x N T) (middle_hits_defect x N L T labels cover many)

end Erdos650Three

#print axioms Erdos650Three.signed_starts
#print axioms Erdos650Three.partition
#print axioms Erdos650Three.middle_hits_defect
#print axioms Erdos650Three.five_terms_balance
#print axioms Erdos650Three.middle_hits_bound

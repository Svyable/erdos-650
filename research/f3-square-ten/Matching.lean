import Sweep
import Statement

/- Integer casting and floor transport adapted from F3Twelve.lean. -/
set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Twelve

/-- The integer cast follows the regular adapter in Regular.lean. -/
theorem nat_apply (P : ℕ → ℕ → Prop)
    (bound : ∀ {S G : Finset ℤ} {k N : ℤ}, Erdos650Twelve.Window S G k N → P S.card G.card)
    (S G : Finset ℕ) (k N : ℕ)
    (ha : ∀ a∈S, 0<a ∧ a≤N)
    (hG : ∀ z∈G, k<z ∧ z<k+3*N)
    (hclosed : ∀ a∈S, ∀ z : ℕ, k<z → z<k+3*N → a∣z → z∈G) :
    P S.card G.card := by
  classical
  let cast : ℕ → ℤ := fun a => a
  have hinj : Function.Injective cast := by
    intro a b he
    change (a:ℤ)=(b:ℤ) at he
    exact_mod_cast he
  let T := S.image cast
  let H := G.image cast
  have hT : T.card=S.card := Finset.card_image_of_injective S hinj
  have hH : H.card=G.card := Finset.card_image_of_injective G hinj
  have hwin : Window T H (k:ℤ) (N:ℤ) := by
    constructor
    · intro a ha'
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
      have h := ha b hb
      change (0:ℤ)<(b:ℤ) ∧ (b:ℤ)≤N
      exact ⟨by exact_mod_cast (show 0<b by omega),by exact_mod_cast h.2⟩
    · intro z hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
      have h := hG b hb
      change (k:ℤ)<(b:ℤ) ∧ (b:ℤ)<(k:ℤ)+3*(N:ℤ)
      constructor
      · exact_mod_cast h.1
      · exact_mod_cast h.2
    · intro a ha' z hz₁ hz₂ hd
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
      have hz0 : 0≤z := by omega
      let t := z.toNat
      have ht : (t:ℤ)=z := Int.toNat_of_nonneg hz0
      have hk : k<t := by exact_mod_cast (show (k:ℤ)<(t:ℤ) by omega)
      have hu : t<k+3*N := by exact_mod_cast (show (t:ℤ)<(k:ℤ)+3*(N:ℤ) by omega)
      have hdt : b∣t := Int.natCast_dvd_natCast.mp (by
        rw [ht]
        exact hd)
      exact Finset.mem_image.mpr ⟨t,hclosed b hb t hk hu hdt,ht⟩
  have h := bound hwin
  rwa [hH,hT] at h

theorem nat_square_ten (S G : Finset ℕ) (k N : ℕ)
    (ha : ∀ a∈S, 0<a ∧ a≤N)
    (hG : ∀ z∈G, k<z ∧ z<k+3*N)
    (hclosed : ∀ a∈S, ∀ z : ℕ, k<z → z<k+3*N → a∣z → z∈G) :
    10*S.card ≤ G.card^2 + 11 := by
  exact nat_apply (fun s g => 10*s ≤ g^2 + 11) Sweep.window_ten S G k N ha hG hclosed

#print axioms nat_square_ten
end Erdos650Twelve

namespace Erdos650Three

/-- Use the canonical real-window Hall transport of F3Nine.lean,
with the uniform quadratic estimate on every subset. -/
theorem neighborhood_apply (P : ℕ → ℕ → Prop)
    (bound : ∀ {S G : Finset ℤ} {k N : ℤ}, Erdos650Twelve.Window S G k N → P S.card G.card)
    (mono : ∀ s g j, g ≤ j → P s g → P s j)
    (N : ℕ) (A : Finset ℕ) (hA : A⊆Finset.Icc 1 N)
    (x : ℝ) (hx : 1≤x) (S : Finset A) :
    P S.card (S.biUnion fun a => Neighbors N x a.val).card := by
  classical
  let B := S.image Subtype.val
  let X := ⌊x⌋₊
  let G := B.biUnion (intNeighbors N X)
  have hXle : (X : ℝ)≤x := Nat.floor_le (by linarith)
  have hxX : x<(X:ℝ)+1 := Nat.lt_floor_add_one x
  have hBcard : B.card=S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hB : ∀ a∈B, 0<a ∧ a≤N := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have hh := Finset.mem_Icc.mp (hA i.property)
    omega
  have hG : ∀ b∈G, X<b ∧ b<X+3*N := by
    intro b hb
    obtain ⟨a,_,hb⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1
  have hcover : ∀ a∈B, ∀ b, X<b → b<X+3*N → a∣b → b∈G := by
    intro a ha b hb hb' hd
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  have hBG := Erdos650Twelve.nat_apply P bound B G X N hB hG hcover
  have hsub : G⊆S.biUnion (fun a => Neighbors N x a.val) := by
    intro b hb
    obtain ⟨a,ha,hba⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hbi,hdiv⟩ := Finset.mem_filter.mp hba
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioo.mp hbi
    have hlo' : (X:ℝ)+1≤b := by exact_mod_cast (show X+1≤b by omega)
    have hhi' : (b:ℝ)<(X:ℝ)+3*(N:ℝ) := by exact_mod_cast hhi
    exact Finset.mem_biUnion.mpr ⟨i,hi,mem_neighbors.mpr ⟨⟨by linarith,by linarith⟩,hdiv⟩⟩
  rw [hBcard] at hBG
  exact mono _ _ _ (Finset.card_le_card hsub) hBG

theorem neighborhood_ten (N : ℕ) (A : Finset ℕ) (hA : A⊆Finset.Icc 1 N)
    (x : ℝ) (hx : 1≤x) (S : Finset A) :
    10*S.card ≤ (S.biUnion fun a => Neighbors N x a.val).card^2 + 11 := by
  exact neighborhood_apply (fun s g => 10*s ≤ g^2+11) Erdos650Twelve.Sweep.window_ten
    (fun _ _ _ h e => e.trans (Nat.add_le_add_right (Nat.pow_le_pow_left h 2) _)) N A hA x hx S

open Finset

private theorem pos_neighbors {a N : ℕ} {x : ℝ} (ha : 1 ≤ a) (hn : a ≤ N) (hx : 1 ≤ x) :
    (Neighbors N x a).Nonempty := by
  let X := ⌊x⌋₊
  let b := X-X%a+a
  have e : X%a + a*(X/a) = X := Nat.mod_add_div X a
  have hm : X%a < a := Nat.mod_lt X ha
  have hb : a ∣ b := ⟨X/a+1,by rw [Nat.mul_succ]; unfold b;omega⟩
  have hlo : (X:ℝ)+1 ≤ b := by exact_mod_cast (show X+1 ≤ b by unfold b;omega)
  have hhi : (b:ℝ) < (X:ℝ)+3*(N:ℝ) := by
    exact_mod_cast (show b < X+3*N by unfold b;omega)
  have := Nat.lt_floor_add_one x
  have xle : (X:ℝ) ≤ x := Nat.floor_le (by linarith)
  exact ⟨b,mem_neighbors.mpr ⟨⟨lt_of_lt_of_le this hlo,by linarith⟩,hb⟩⟩

/-- The one-label endpoint exception is harmless after the Hall deficit is paid. -/
theorem deficit {m r s g : ℕ} (hr : r ≤ m) (hs : s ≤ m) (hg : 0 < g)
    (cost : 10*s ≤ g^2+11) (target : (r-1)^2+11 < 10*m) : s ≤ g+(m-r) := by
  by_contra! bad
  have large : 10 ≤ g := by
    by_contra! small
    interval_cases g <;> omega
  have sq : (g+(m-s))^2 ≤ (r-1)^2 := Nat.pow_le_pow_left (by omega) _
  have add : s + (m-s) = m := Nat.add_sub_of_le hs
  have le := Nat.mul_le_mul_right (m-s) large
  nlinarith

/-- Add m−r dummy choices common to all labels. At least r of the distinct
representatives are actual multiples. -/
theorem padded {A : Finset ℕ} {r : ℕ} (hr : r ≤ A.card) (T : A → Finset ℕ)
    (hall : ∀ S : Finset A, S.card ≤ (S.biUnion T).card + (A.card-r)) :
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      ∀ i, ∃ v : A, a i = v.val ∧ b i ∈ T v := by
  classical
  let d := A.card-r
  let U := fun v => (T v).image (d + ·) ∪ range d
  have cover (S : Finset A) : S.card ≤ (S.biUnion U).card := by
    by_cases h : S.Nonempty
    · obtain ⟨u,hu⟩ := h
      have sub : (S.biUnion T).image (d + ·) ∪ range d ⊆ S.biUnion U := by
        intro t ht
        rcases mem_union.mp ht with e|e
        · obtain ⟨b,hb,rfl⟩ := mem_image.mp e
          obtain ⟨a,ha,hb⟩ := mem_biUnion.mp hb
          exact mem_biUnion.mpr ⟨a,ha,mem_union_left _ (mem_image.mpr ⟨b,hb,rfl⟩)⟩
        · exact mem_biUnion.mpr ⟨u,hu,mem_union_right _ e⟩
      have dis : Disjoint ((S.biUnion T).image (d + ·)) (range d) := by
        apply disjoint_left.mpr
        intro t ht he
        obtain ⟨b,_,rfl⟩ := mem_image.mp ht
        have := mem_range.mp he
        omega
      refine le_trans ?_ (card_le_card sub)
      rw [card_union_of_disjoint dis,card_range,card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)]
      exact hall S
    simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' U).mp cover
  let V := univ.filter fun v => d ≤ f v
  have loss : (univ.filter fun v => ¬ d ≤ f v).card ≤ d := by
    have sub : (univ.filter fun v => ¬ d ≤ f v).image f ⊆ range d := by
      intro t ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hv).2)
    simpa only [card_image_of_injective _ hf,card_range] using card_le_card sub
  have enough : r ≤ V.card := by
    have sum := card_filter_add_card_filter_not (s := univ) (fun v => d ≤ f v)
    rw [card_univ,Fintype.card_coe] at sum
    unfold V
    omega
  obtain ⟨W,sub,hw⟩ := exists_subset_card_eq enough
  let e : Fin r ≃ W := (Fintype.equivFinOfCardEq (by simpa using hw : Fintype.card W = r)).symm
  let a := fun i => (e i).val
  have inj : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have high (i) : d ≤ f (a i) := (mem_filter.mp (sub (e i).property)).2
  refine ⟨fun i => (a i).val,fun i => f (a i)-d,fun _ _ h => inj (Subtype.ext h),?_,?_⟩
  · intro i j h
    apply inj
    apply hf
    have := high i
    have := high j
    dsimp at h
    omega
  · intro i
    refine ⟨a i,rfl,?_⟩
    rcases mem_union.mp (hmem (a i)) with h|h
    · obtain ⟨b,hb,he⟩ := mem_image.mp h
      change f (a i) - d ∈ T (a i)
      rwa [← he,Nat.add_sub_cancel_left]
    exact False.elim ((mem_range.mp h).not_ge (high i))

theorem good_apply {m r : ℕ} (hr : r ≤ m) (P : ℕ → ℕ → Prop)
    (bound : ∀ {S G : Finset ℤ} {k N : ℤ}, Erdos650Twelve.Window S G k N → P S.card G.card)
    (mono : ∀ s g j, g ≤ j → P s g → P s j)
    (pay : ∀ {s g : ℕ}, s ≤ m → 0 < g → P s g → s ≤ g + (m-r)) : Good m r := by
  classical
  intro N A ha hc x hx
  subst m
  have h (S : Finset A) : S.card ≤
      (S.biUnion fun v => Neighbors N x v.val).card + (A.card-r) := by
    by_cases hs : S.Nonempty
    · obtain ⟨v,hv⟩ := hs
      have hv' := mem_Icc.mp (ha v.property)
      obtain ⟨b,hb⟩ := pos_neighbors hv'.1 hv'.2 hx
      exact pay (by simpa using card_le_univ S)
        (card_pos.mpr ⟨b,mem_biUnion.mpr ⟨v,hv,hb⟩⟩) (neighborhood_apply P bound mono N A ha x hx S)
    simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨a,b,hi,hj,he⟩ := padded hr _ h
  refine ⟨a,b,hi,hj,?_,?_,?_⟩
  · intro i
    obtain ⟨v,hv,_⟩ := he i
    exact hv.symm ▸ v.property
  · intro i
    obtain ⟨v,_,hv⟩ := he i
    exact (mem_neighbors.mp hv).1
  · intro i
    obtain ⟨v,hv,hh⟩ := he i
    rw [hv]
    exact (mem_neighbors.mp hh).2

theorem good_ten {m r : ℕ} (hr : r ≤ m) (goal : (r-1)^2+11 < 10*m) : Good m r := by
  exact good_apply hr (fun s g => 10*s ≤ g^2+11) Erdos650Twelve.Sweep.window_ten
    (fun _ _ _ h e => e.trans (Nat.add_le_add_right (Nat.pow_le_pow_left h 2) _))
    (fun hs hg e => deficit hr hs hg e goal)

/-- Equivalently, f₃(m) is at least the ceiling of √(10m−11) for m ≥ 9. -/
theorem f3_square_ten (m : ℕ) (hm : 9 ≤ m) : 10*m ≤ (f3 m)^2 + 11 := by
  by_contra! hn
  have lt : f3 m < m := by
    by_contra! he
    nlinarith [Nat.mul_self_le_mul_self he]
  have hh : Good m (f3 m+1) := good_ten lt (by simpa using hn)
  have hh' : f3 m+1 ≤ f3 m := le_csSup (s := {r : ℕ | Good m r})
    ⟨m,fun _ h => good_le h⟩ hh
  omega

end Erdos650Three
#print axioms Erdos650Three.neighborhood_ten
#print axioms Erdos650Three.padded
#print axioms Erdos650Three.good_ten
#print axioms Erdos650Three.f3_square_ten

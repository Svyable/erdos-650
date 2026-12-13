import Apex
import MixedFinite

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650PureThree

/-- First multiple of `a` strictly after the first cut `k+N`. -/
def firstMiddle (k N a : ℤ) : ℤ := upper (k + N) a

/-- Last multiple of `a` at or below the second cut `k+2N`. -/
def lastMiddle (k N a : ℤ) : ℤ := lower (k + 2 * N) a

/-- Left-anchored cell: endpoints around the first middle multiple.
For a unique-middle label this is the PR #49 endpoint cell; for a
mixed label its right endpoint is the second middle multiple. -/
def leftCell (k N a : ℤ) : Cell :=
  (firstMiddle k N a - a, firstMiddle k N a + a)

/-- Right-anchored cell: endpoints around the last middle multiple. -/
def rightCell (k N a : ℤ) : Cell :=
  (lastMiddle k N a - a, lastMiddle k N a + a)

/-- The unique-middle hypothesis of PR #49, named. -/
def UniqueMiddle (k N a : ℤ) : Prop :=
  ∀ u v : ℤ, k + N < u → u ≤ k + 2 * N → k + N < v → v ≤ k + 2 * N →
    a ∣ u → a ∣ v → u = v

/-- Distinct second middle marks of all labels.  Only mixed labels
contribute: a unique label's second point lies in the right band. -/
def secondSet (S G : Finset ℤ) (k N : ℤ) : Finset ℤ :=
  (S.image fun a => firstMiddle k N a + a) ∩ middleBand G k N

/-- Distinct penultimate middle marks of all labels. -/
def penultSet (S G : Finset ℤ) (k N : ℤ) : Finset ℤ :=
  (S.image fun a => lastMiddle k N a - a) ∩ middleBand G k N

theorem firstMiddle_spec {k N a : ℤ}
    (ha : 0 < a ∧ a ≤ N) (hreg : a < N ∨ ¬N ∣ k) :
    k + N < firstMiddle k N a ∧ firstMiddle k N a ≤ k + 2 * N ∧
      a ∣ firstMiddle k N a ∧
      k < firstMiddle k N a - a ∧ firstMiddle k N a - a ≤ k + N ∧
      a ∣ firstMiddle k N a - a ∧
      k + N < firstMiddle k N a + a ∧ firstMiddle k N a + a < k + 3 * N ∧
      a ∣ firstMiddle k N a + a := by
  obtain ⟨hdvd, hle, hlt, hhi⟩ := cut_spec (k + N) a ha.1
  have ha0 : 0 < a := ha.1
  have haN : a ≤ N := ha.2
  have hfirst : firstMiddle k N a = lower (k + N) a + a := rfl
  have hupper : upper (k + N) a = lower (k + N) a + a := rfl
  have hdvd_first : a ∣ firstMiddle k N a := by
    rw [hfirst]; exact Int.dvd_add hdvd (dvd_refl a)
  have hright : firstMiddle k N a + a < k + 3 * N := by
    by_contra! hbad
    have hae : a = N := by omega
    have hfe : firstMiddle k N a = k + 2 * N := by omega
    have hd : N ∣ k + 2 * N := by subst hae; simpa [hfe] using hdvd_first
    have hdk : N ∣ k := by
      have h := Int.dvd_sub hd (show N ∣ 2 * N from dvd_mul_left _ _)
      simpa using h
    exact hreg.elim (fun hh => by omega) (fun h => h hdk)
  refine ⟨by omega, by omega, hdvd_first, by omega, by omega,
    Int.dvd_sub hdvd_first (dvd_refl a), by omega, hright,
    Int.dvd_add hdvd_first (dvd_refl a)⟩

theorem lastMiddle_spec {k N a : ℤ}
    (ha : 0 < a ∧ a ≤ N) (hreg : a < N ∨ ¬N ∣ k) :
    k + N < lastMiddle k N a ∧ lastMiddle k N a ≤ k + 2 * N ∧
      a ∣ lastMiddle k N a ∧
      k < lastMiddle k N a - a ∧ lastMiddle k N a - a ≤ k + 2 * N ∧
      a ∣ lastMiddle k N a - a ∧
      k + 2 * N < lastMiddle k N a + a ∧ lastMiddle k N a + a < k + 3 * N ∧
      a ∣ lastMiddle k N a + a := by
  obtain ⟨hdvd, hle, hlt, hhi⟩ := cut_spec (k + 2 * N) a ha.1
  have ha0 : 0 < a := ha.1
  have haN : a ≤ N := ha.2
  have hlast : lastMiddle k N a = lower (k + 2 * N) a := rfl
  have hupper : upper (k + 2 * N) a = lastMiddle k N a + a := rfl
  have hright : lastMiddle k N a + a < k + 3 * N := by
    by_contra! hbad
    have hae : a = N := by omega
    have hle' : lastMiddle k N a = k + 2 * N := by omega
    have hd : N ∣ k + 2 * N := by subst hae; simpa [← hlast, hle'] using hdvd
    have hdk : N ∣ k := by
      have h := Int.dvd_sub hd (show N ∣ 2 * N from dvd_mul_left _ _)
      simpa using h
    exact hreg.elim (fun hh => by omega) (fun h => h hdk)
  refine ⟨by omega, by omega, hdvd, by omega, by omega,
    Int.dvd_sub hdvd (dvd_refl a), by omega, hright,
    Int.dvd_add hdvd (dvd_refl a)⟩

/-- A middle multiple is at least the first, and the next one is at
least one full step later.  This is the row-incidence fact that a
mixed label's second middle mark is exactly `firstMiddle + a`. -/
theorem firstMiddle_le_of_middle {k N a u : ℤ}
    (ha : 0 < a ∧ a ≤ N) (hreg : a < N ∨ ¬N ∣ k)
    (hu : k + N < u) (hdvd : a ∣ u) :
    firstMiddle k N a ≤ u ∧
      (u = firstMiddle k N a ∨ firstMiddle k N a + a ≤ u) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := firstMiddle_spec ha hreg
  obtain ⟨c, hc⟩ := Int.dvd_sub hdvd h3
  have hstep : u - firstMiddle k N a = a * c := hc
  have hc0 : 0 ≤ c := by
    by_contra! hbad
    have : a * c ≤ -a := by nlinarith [ha.1]
    omega
  constructor
  · have : 0 ≤ a * c := mul_nonneg (le_of_lt ha.1) hc0
    omega
  · by_cases hc1 : c = 0
    · left; rw [hc1] at hstep; simp at hstep; omega
    · right
      have hc2 : 1 ≤ c := by omega
      have : a ≤ a * c := by nlinarith [ha.1]
      omega

theorem le_lastMiddle_of_middle {k N a u : ℤ}
    (ha : 0 < a ∧ a ≤ N) (hreg : a < N ∨ ¬N ∣ k)
    (hu : u ≤ k + 2 * N) (hdvd : a ∣ u) :
    u ≤ lastMiddle k N a ∧
      (u = lastMiddle k N a ∨ u ≤ lastMiddle k N a - a) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, -⟩ := lastMiddle_spec ha hreg
  obtain ⟨c, hc⟩ := Int.dvd_sub h3 hdvd
  have hstep : lastMiddle k N a - u = a * c := hc
  have hc0 : 0 ≤ c := by
    by_contra! hbad
    have : a * c ≤ -a := by nlinarith [ha.1]
    omega
  constructor
  · have : 0 ≤ a * c := mul_nonneg (le_of_lt ha.1) hc0
    omega
  · by_cases hc1 : c = 0
    · left; rw [hc1] at hstep; simp at hstep; omega
    · right
      have hc2 : 1 ≤ c := by omega
      have : a ≤ a * c := by nlinarith [ha.1]
      omega

/-- Mixed-middle characterization, left side: a label fails the
unique-middle hypothesis iff its second multiple after the first cut
still lies in the middle band. -/
theorem mixed_iff_first {k N a : ℤ}
    (ha : 0 < a ∧ a ≤ N) (hreg : a < N ∨ ¬N ∣ k) :
    ¬UniqueMiddle k N a ↔ firstMiddle k N a + a ≤ k + 2 * N := by
  obtain ⟨h1, h2, h3, -, -, -, h7, -, h9⟩ := firstMiddle_spec ha hreg
  constructor
  · intro hmix
    by_contra! hbad
    apply hmix
    intro u v hu1 hu2 hv1 hv2 hud hvd
    obtain ⟨-, hu'⟩ := firstMiddle_le_of_middle ha hreg hu1 hud
    obtain ⟨-, hv'⟩ := firstMiddle_le_of_middle ha hreg hv1 hvd
    rcases hu' with rfl | hu'
    · rcases hv' with rfl | hv'
      · rfl
      · omega
    · omega
  · intro hsecond huniq
    have he := huniq (firstMiddle k N a) (firstMiddle k N a + a)
      h1 h2 h7 hsecond h3 h9
    omega

theorem mixed_iff_last {k N a : ℤ}
    (ha : 0 < a ∧ a ≤ N) (hreg : a < N ∨ ¬N ∣ k) :
    ¬UniqueMiddle k N a ↔ k + N < lastMiddle k N a - a := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -⟩ := lastMiddle_spec ha hreg
  constructor
  · intro hmix
    by_contra! hbad
    apply hmix
    intro u v hu1 hu2 hv1 hv2 hud hvd
    obtain ⟨-, hu'⟩ := le_lastMiddle_of_middle ha hreg hu2 hud
    obtain ⟨-, hv'⟩ := le_lastMiddle_of_middle ha hreg hv2 hvd
    rcases hu' with rfl | hu'
    · rcases hv' with rfl | hv'
      · rfl
      · omega
    · omega
  · intro hpenult huniq
    have he := huniq (lastMiddle k N a - a) (lastMiddle k N a)
      hpenult (by omega) h1 h2 h6 h3
    omega

/-- A mixed label is strictly smaller than the scale, its first middle
mark lies in the lower half of the middle band, its last in the upper
half, and it has four distinct ordered multiples in the window. -/
theorem mixed_bounds {k N a : ℤ}
    (ha : 0 < a ∧ a ≤ N) (hreg : a < N ∨ ¬N ∣ k)
    (hmix : ¬UniqueMiddle k N a) :
    a < N ∧ 2 * firstMiddle k N a ≤ 2 * k + 3 * N ∧
      2 * k + 3 * N ≤ 2 * lastMiddle k N a ∧
      firstMiddle k N a - a < firstMiddle k N a ∧
      firstMiddle k N a < firstMiddle k N a + a ∧
      firstMiddle k N a + a ≤ lastMiddle k N a ∧
      lastMiddle k N a < lastMiddle k N a + a := by
  have hsecond := (mixed_iff_first ha hreg).mp hmix
  have hpenult := (mixed_iff_last ha hreg).mp hmix
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := firstMiddle_spec ha hreg
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := lastMiddle_spec ha hreg
  obtain ⟨hle, -⟩ := le_lastMiddle_of_middle ha hreg hsecond
    (Int.dvd_add h3 (dvd_refl a))
  have ha0 : 0 < a := ha.1
  refine ⟨by omega, by omega, by omega, by omega, by omega, hle, by omega⟩

theorem leftCell_inj (k N : ℤ) : Function.Injective (leftCell k N) := by
  intro a b he
  have hd := congrArg (fun e : Cell => e.2 - e.1) he
  simp only [leftCell] at hd
  omega

theorem rightCell_inj (k N : ℤ) : Function.Injective (rightCell k N) := by
  intro a b he
  have hd := congrArg (fun e : Cell => e.2 - e.1) he
  simp only [rightCell] at hd
  omega

theorem middle_right_disjoint {G : Finset ℤ} {k N : ℤ} :
    Disjoint (middleBand G k N) (rightBand G k N) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  simp only [middleBand, rightBand, Finset.mem_filter] at hz hz'
  omega

theorem left_middle_disjoint {G : Finset ℤ} {k N : ℤ} :
    Disjoint (leftBand G k N) (middleBand G k N) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  simp only [leftBand, middleBand, Finset.mem_filter] at hz hz'
  omega

/-- The anchor sieve package for an arbitrary regular window, with the
label set split into unique-middle labels `U` and mixed labels `X`.
No unique-middle assumption is made on `S` itself.  The left grid
enlarges the right inventory by the distinct second middle marks
`sp`; the right grid enlarges the left inventory by the distinct
penultimate middle marks `spp`; the unique subfamily keeps the
original inventories.  All three satisfy pair capacities and the
uniform collision sieve. -/
theorem mixed_anchor_sieve {S G U X : Finset ℤ} {k N : ℤ}
    (hS : S = U ∪ X) (hdisj : Disjoint U X)
    (hUuniq : ∀ a ∈ U, UniqueMiddle k N a)
    (hXmixed : ∀ a ∈ X, ¬UniqueMiddle k N a)
    (hlabels : ∀ a ∈ S, 0 < a ∧ a ≤ N)
    (hG : ∀ z ∈ G, k < z ∧ z < k + 3 * N)
    (hcover : ∀ a ∈ S, ∀ z, k < z → z < k + 3 * N → a ∣ z → z ∈ G)
    (hreg : ∀ a ∈ S, a < N ∨ ¬N ∣ k) :
    let l := (leftBand G k N).card
    let m := (middleBand G k N).card
    let r := (rightBand G k N).card
    let sp := (secondSet S G k N).card
    let spp := (penultSet S G k N).card
    l + m + r = G.card ∧ S.card = U.card + X.card ∧
      sp ≤ X.card ∧ sp ≤ m ∧ spp ≤ X.card ∧ spp ≤ m ∧
      (1 ≤ X.card → 1 ≤ sp ∧ 1 ≤ spp) ∧
      U.card ≤ l * r ∧ U.card ≤ l * m ∧ U.card ≤ m * r ∧
      (∀ t : ℕ, 2 * t * U.card ≤
        min l r * (l * r - U.card) + m * (t * (t + 1))) ∧
      S.card ≤ l * (r + sp) ∧ S.card ≤ l * m ∧ S.card ≤ m * (r + sp) ∧
      (∀ t : ℕ, 2 * t * S.card ≤
        min l (r + sp) * (l * (r + sp) - S.card) + m * t * (t + 1)) ∧
      S.card ≤ (l + spp) * r ∧ S.card ≤ (l + spp) * m ∧ S.card ≤ m * r ∧
      (∀ t : ℕ, 2 * t * S.card ≤
        min (l + spp) r * ((l + spp) * r - S.card) + m * t * (t + 1)) := by
  classical
  dsimp only
  have hTcard : ((middleBand G k N).image (fun t : ℤ => 2 * t)).card =
      (middleBand G k N).card :=
    Finset.card_image_of_injective _ (fun x y h => by omega)
  have hband : (leftBand G k N).card + (middleBand G k N).card + (rightBand G k N).card = G.card := bands_card hG
  have hScard : S.card = U.card + X.card := by
    rw [hS, Finset.card_union_of_disjoint hdisj]
  have hsubU : U ⊆ S := by rw [hS]; exact Finset.subset_union_left
  have hsubX : X ⊆ S := by rw [hS]; exact Finset.subset_union_right
  -- Membership helpers for the three bands.
  have memL : ∀ {a z : ℤ}, a ∈ S → k < z → z ≤ k + N → a ∣ z → z ∈ leftBand G k N := by
    intro a z ha hz1 hz2 hdvd
    exact Finset.mem_filter.mpr ⟨hcover a ha z hz1 (by omega) hdvd, hz1, hz2⟩
  have memM : ∀ {a z : ℤ}, a ∈ S → k + N < z → z ≤ k + 2 * N → a ∣ z →
      z ∈ middleBand G k N := by
    intro a z ha hz1 hz2 hdvd
    exact Finset.mem_filter.mpr ⟨hcover a ha z (by omega) (by omega) hdvd, hz1, hz2⟩
  have memR : ∀ {a z : ℤ}, a ∈ S → k + 2 * N < z → z < k + 3 * N → a ∣ z →
      z ∈ rightBand G k N := by
    intro a z ha hz1 hz2 hdvd
    exact Finset.mem_filter.mpr ⟨hcover a ha z (by omega) hz2 hdvd, hz1, hz2⟩
  -- Second / penultimate marks come only from mixed labels.
  have hsecond_sub : secondSet S G k N ⊆
      X.image (fun a => firstMiddle k N a + a) := by
    intro z hz
    obtain ⟨hzimg, hzM⟩ := Finset.mem_inter.mp hz
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hzimg
    have hzM' := Finset.mem_filter.mp hzM
    have hmix : ¬UniqueMiddle k N a := by
      rw [mixed_iff_first (hlabels a haS) (hreg a haS)]
      exact hzM'.2.2
    have haX : a ∈ X := by
      have haUX : a ∈ U ∪ X := hS ▸ haS
      rcases Finset.mem_union.mp haUX with haU | haX
      · exact absurd (hUuniq a haU) hmix
      · exact haX
    exact Finset.mem_image.mpr ⟨a, haX, rfl⟩
  have hpenult_sub : penultSet S G k N ⊆
      X.image (fun a => lastMiddle k N a - a) := by
    intro z hz
    obtain ⟨hzimg, hzM⟩ := Finset.mem_inter.mp hz
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hzimg
    have hzM' := Finset.mem_filter.mp hzM
    have hmix : ¬UniqueMiddle k N a := by
      rw [mixed_iff_last (hlabels a haS) (hreg a haS)]
      exact hzM'.2.1
    have haX : a ∈ X := by
      have haUX : a ∈ U ∪ X := hS ▸ haS
      rcases Finset.mem_union.mp haUX with haU | haX
      · exact absurd (hUuniq a haU) hmix
      · exact haX
    exact Finset.mem_image.mpr ⟨a, haX, rfl⟩
  have hsp_le : (secondSet S G k N).card ≤ X.card :=
    le_trans (Finset.card_le_card hsecond_sub) Finset.card_image_le
  have hspp_le : (penultSet S G k N).card ≤ X.card :=
    le_trans (Finset.card_le_card hpenult_sub) Finset.card_image_le
  have hsp_m : (secondSet S G k N).card ≤ (middleBand G k N).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hspp_m : (penultSet S G k N).card ≤ (middleBand G k N).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hsp_pos : 1 ≤ X.card → 1 ≤ (secondSet S G k N).card ∧
      1 ≤ (penultSet S G k N).card := by
    intro hX
    obtain ⟨a, haX⟩ := Finset.card_pos.mp hX
    have haS := hsubX haX
    have hsecond := (mixed_iff_first (hlabels a haS) (hreg a haS)).mp
      (hXmixed a haX)
    have hpenult := (mixed_iff_last (hlabels a haS) (hreg a haS)).mp
      (hXmixed a haX)
    obtain ⟨f1, f2, f3, -, -, -, f7, -, f9⟩ :=
      firstMiddle_spec (hlabels a haS) (hreg a haS)
    obtain ⟨g1, g2, g3, -, g5, g6, -⟩ :=
      lastMiddle_spec (hlabels a haS) (hreg a haS)
    constructor
    · apply Finset.card_pos.mpr
      exact ⟨firstMiddle k N a + a, Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨a, haS, rfl⟩, memM haS f7 hsecond f9⟩⟩
    · apply Finset.card_pos.mpr
      exact ⟨lastMiddle k N a - a, Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨a, haS, rfl⟩, memM haS hpenult g5 g6⟩⟩
  -- Unique subfamily package from PR #49.
  have hU := actual_middle_sieve (S := U) (G := G) (k := k) (N := N)
    (fun a ha => hlabels a (hsubU ha)) hG
    (fun a ha => hcover a (hsubU ha))
    (fun a ha => hreg a (hsubU ha))
    (fun a ha => hUuniq a ha)
  dsimp only at hU
  rw [hTcard] at hU
  obtain ⟨-, hU1, hU2, hU3, hUsieve⟩ := hU
  -- Left-anchor grid.
  set R' := rightBand G k N ∪ secondSet S G k N with hR'
  have hR'card : R'.card = (rightBand G k N).card + (secondSet S G k N).card := by
    rw [hR', Finset.card_union_of_disjoint]
    exact Disjoint.mono_right Finset.inter_subset_right
      (Disjoint.symm middle_right_disjoint)
  set EL := S.image (leftCell k N) with hEL
  have hELcard : EL.card = S.card :=
    Finset.card_image_of_injective _ (leftCell_inj k N)
  have hELsub : EL ⊆ leftBand G k N ×ˢ R' := by
    intro e he
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ :=
      firstMiddle_spec (hlabels a haS) (hreg a haS)
    apply Finset.mem_product.mpr
    constructor
    · exact memL haS f4 f5 f6
    · by_cases hy : firstMiddle k N a + a ≤ k + 2 * N
      · apply Finset.mem_union_right
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨a, haS, rfl⟩, memM haS f7 hy f9⟩
      · apply Finset.mem_union_left
        exact memR haS (show k + 2 * N < firstMiddle k N a + a by omega) f8 f9
  have hELsum : ∀ e ∈ EL, sumKey e ∈ (middleBand G k N).image (fun t : ℤ => 2 * t) := by
    intro e he
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f1, f2, f3, -⟩ := firstMiddle_spec (hlabels a haS) (hreg a haS)
    apply Finset.mem_image.mpr
    refine ⟨firstMiddle k N a, memM haS f1 f2 f3, ?_⟩
    simp only [sumKey, leftCell]
    omega
  have hELinj : Set.InjOn diffKey (↑EL : Set Cell) := by
    intro e he f hf hgap
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hf
    simp only [diffKey, leftCell] at hgap
    have : a = b := by omega
    rw [this]
  obtain ⟨hL1, hL2, hL3⟩ := pair_capacities hELsub hELsum
  rw [hELcard, hR'card] at hL1
  rw [hELcard, hTcard] at hL2
  rw [hELcard, hR'card, hTcard] at hL3
  have hLsieve : ∀ t : ℕ, 2 * t * S.card ≤
      min (leftBand G k N).card ((rightBand G k N).card + (secondSet S G k N).card) *
        ((leftBand G k N).card * ((rightBand G k N).card + (secondSet S G k N).card) - S.card) +
        (middleBand G k N).card * t * (t + 1) := by
    intro t
    have h := collision_sieve hELsub hELinj hELsum t
    rw [hELcard, hR'card, hTcard] at h
    rwa [show (middleBand G k N).card * (t * (t + 1)) =
      (middleBand G k N).card * t * (t + 1) from (Nat.mul_assoc _ _ _).symm] at h
  -- Right-anchor grid.
  set L' := leftBand G k N ∪ penultSet S G k N with hL'
  have hL'card : L'.card = (leftBand G k N).card + (penultSet S G k N).card := by
    rw [hL', Finset.card_union_of_disjoint]
    exact Disjoint.mono_right Finset.inter_subset_right
      left_middle_disjoint
  set ER := S.image (rightCell k N) with hER
  have hERcard : ER.card = S.card :=
    Finset.card_image_of_injective _ (rightCell_inj k N)
  have hERsub : ER ⊆ L' ×ˢ rightBand G k N := by
    intro e he
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
      lastMiddle_spec (hlabels a haS) (hreg a haS)
    apply Finset.mem_product.mpr
    constructor
    · by_cases hx : k + N < lastMiddle k N a - a
      · apply Finset.mem_union_right
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨a, haS, rfl⟩, memM haS hx g5 g6⟩
      · apply Finset.mem_union_left
        exact memL haS g4 (show lastMiddle k N a - a ≤ k + N by omega) g6
    · exact memR haS g7 g8 g9
  have hERsum : ∀ e ∈ ER, sumKey e ∈ (middleBand G k N).image (fun t : ℤ => 2 * t) := by
    intro e he
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨g1, g2, g3, -⟩ := lastMiddle_spec (hlabels a haS) (hreg a haS)
    apply Finset.mem_image.mpr
    refine ⟨lastMiddle k N a, memM haS g1 g2 g3, ?_⟩
    simp only [sumKey, rightCell]
    omega
  have hERinj : Set.InjOn diffKey (↑ER : Set Cell) := by
    intro e he f hf hgap
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hf
    simp only [diffKey, rightCell] at hgap
    have : a = b := by omega
    rw [this]
  obtain ⟨hR1, hR2, hR3⟩ := pair_capacities hERsub hERsum
  rw [hERcard, hL'card] at hR1
  rw [hERcard, hL'card, hTcard] at hR2
  rw [hERcard, hTcard] at hR3
  have hRsieve : ∀ t : ℕ, 2 * t * S.card ≤
      min ((leftBand G k N).card + (penultSet S G k N).card) (rightBand G k N).card *
        (((leftBand G k N).card + (penultSet S G k N).card) * (rightBand G k N).card - S.card) +
        (middleBand G k N).card * t * (t + 1) := by
    intro t
    have h := collision_sieve hERsub hERinj hERsum t
    rw [hERcard, hL'card, hTcard] at h
    rwa [show (middleBand G k N).card * (t * (t + 1)) =
      (middleBand G k N).card * t * (t + 1) from (Nat.mul_assoc _ _ _).symm] at h
  exact ⟨hband, hScard, hsp_le, hsp_m, hspp_le, hspp_m, hsp_pos,
    hU1, hU2, hU3, hUsieve, hL1, hL2, hL3, hLsieve, hR1, hR2, hR3, hRsieve⟩

/-- Residual membership: a regular Hall-deficient window with
`q ∈ {14,15,16}` labels, `q-1` marks, and at least one mixed label
has band profile and mixed count in the finite residual list.
Row incidences are retained through `sp`/`spp` (distinct second and
penultimate middle marks), not just the band histogram. -/
theorem mixed_window_residual {S G U X : Finset ℤ} {k N : ℤ}
    (hS : S = U ∪ X) (hdisj : Disjoint U X)
    (hUuniq : ∀ a ∈ U, UniqueMiddle k N a)
    (hXmixed : ∀ a ∈ X, ¬UniqueMiddle k N a)
    (hlabels : ∀ a ∈ S, 0 < a ∧ a ≤ N)
    (hG : ∀ z ∈ G, k < z ∧ z < k + 3 * N)
    (hcover : ∀ a ∈ S, ∀ z, k < z → z < k + 3 * N → a ∣ z → z ∈ G)
    (hreg : ∀ a ∈ S, a < N ∨ ¬N ∣ k)
    (hg : G.card = S.card - 1) (hs : 1 ≤ X.card) :
    ((leftBand G k N).card, (middleBand G k N).card,
      (rightBand G k N).card, X.card) ∈ mixedCandidates S.card := by
  classical
  have h := mixed_anchor_sieve hS hdisj hUuniq hXmixed hlabels hG hcover hreg
  dsimp only at h
  obtain ⟨hband, hScard, hsp_le, hsp_m, hspp_le, hspp_m, hsp_pos,
    hU1, hU2, hU3, hUsieve, hL1, hL2, hL3, hLsieve,
    hR1, hR2, hR3, hRsieve⟩ := h
  -- Bands are nonempty: any label hits all three.
  obtain ⟨a, haX⟩ := Finset.card_pos.mp hs
  have haS : a ∈ S := by
    rw [hS]; exact Finset.mem_union_right U haX
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ :=
    firstMiddle_spec (hlabels a haS) (hreg a haS)
  obtain ⟨g1, g2, g3, -, -, -, g7, g8, g9⟩ :=
    lastMiddle_spec (hlabels a haS) (hreg a haS)
  have hLpos : 1 ≤ (leftBand G k N).card := by
    apply Finset.card_pos.mpr
    exact ⟨firstMiddle k N a - a, Finset.mem_filter.mpr
      ⟨hcover a haS _ f4 (by omega) f6, f4, f5⟩⟩
  have hMpos : 1 ≤ (middleBand G k N).card := by
    apply Finset.card_pos.mpr
    exact ⟨firstMiddle k N a, Finset.mem_filter.mpr
      ⟨hcover a haS _ (by omega) (by omega) f3, f1, f2⟩⟩
  have hRpos : 1 ≤ (rightBand G k N).card := by
    apply Finset.card_pos.mpr
    exact ⟨lastMiddle k N a + a, Finset.mem_filter.mpr
      ⟨hcover a haS _ (by omega) g8 g9, g7, g8⟩⟩
  have hsum : (leftBand G k N).card + (middleBand G k N).card +
      (rightBand G k N).card = S.card - 1 := by omega
  have hUcard : S.card - X.card = U.card := by omega
  apply mem_mixedCandidates hLpos hMpos hRpos hs (by omega) hsum
    ⟨(hsp_pos hs).1, hsp_le, hsp_m⟩ ⟨(hsp_pos hs).2, hspp_le, hspp_m⟩
  · rw [hUcard]; exact ⟨hU1, hU2, hU3⟩
  · intro t
    rw [hUcard]
    have h := hUsieve t
    rwa [show (middleBand G k N).card * (t * (t + 1)) =
      (middleBand G k N).card * t * (t + 1) from (Nat.mul_assoc _ _ _).symm] at h
  · exact ⟨hL1, hL2, hL3⟩
  · exact hLsieve
  · exact ⟨hR1, hR2, hR3⟩
  · exact hRsieve

/-- Headline at fourteen labels: exactly one mixed label in a regular
14-label / 13-mark window forces the dense `(5,3,5)` band profile.
Combined with the actual-window `(5,3,5)` closure (PR #42, not
composed here), a fourteen-label counterexample needs at least two
mixed labels, and then only profiles `(4,4,5)`, `(5,3,5)`, `(5,4,4)`
survive the anchor sieve. -/
theorem fourteen_one_mixed_profile {S G U X : Finset ℤ} {k N : ℤ}
    (hS : S = U ∪ X) (hdisj : Disjoint U X)
    (hUuniq : ∀ a ∈ U, UniqueMiddle k N a)
    (hXmixed : ∀ a ∈ X, ¬UniqueMiddle k N a)
    (hlabels : ∀ a ∈ S, 0 < a ∧ a ≤ N)
    (hG : ∀ z ∈ G, k < z ∧ z < k + 3 * N)
    (hcover : ∀ a ∈ S, ∀ z, k < z → z < k + 3 * N → a ∣ z → z ∈ G)
    (hreg : ∀ a ∈ S, a < N ∨ ¬N ∣ k)
    (hq : S.card = 14) (hg : G.card = 13) (hs : X.card = 1) :
    ((leftBand G k N).card, (middleBand G k N).card,
      (rightBand G k N).card) = (5, 3, 5) := by
  have h := mixed_window_residual hS hdisj hUuniq hXmixed hlabels hG hcover
    hreg (by omega) (by omega)
  rw [hq, hs] at h
  exact profile_of_mem14_s1 h

#print axioms firstMiddle_spec
#print axioms lastMiddle_spec
#print axioms mixed_iff_first
#print axioms mixed_iff_last
#print axioms mixed_bounds
#print axioms mixed_anchor_sieve
#print axioms mixed_window_residual
#print axioms fourteen_one_mixed_profile

end Erdos650PureThree

module

public import TenHall
public import CutCapacity
public import BoundaryCapacity
public import Mathlib.Tactic.ByContra

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

@[expose] public section

namespace Erdos650Eleven

private def cutLast (c a : ℕ) : ℕ := c - c % a

private lemma cutLast_dvd (c a : ℕ) : a ∣ cutLast c a := by
  refine ⟨c/a, ?_⟩
  have h := Nat.mod_add_div c a
  unfold cutLast
  omega

private lemma cutLast_bounds (c a : ℕ) (ha : 0 < a) :
    cutLast c a ≤ c ∧ c < cutLast c a + a := by
  have h := Nat.mod_lt c ha
  have h' := Nat.mod_le c a
  unfold cutLast
  omega

private def cutPair (c a : ℕ) : ℕ × ℕ :=
  (cutLast c a, cutLast c a + a)

private lemma cutPair_injective (c : ℕ) : Function.Injective (cutPair c) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [cutPair] at h₁ h₂
  omega

/-- The already certified ten-case gives a lower bound for every
finite set containing all relevant multiples. -/
theorem ten_card_le_window (B : Finset ℕ) (N k : ℕ) (G : Finset ℕ)
    (hB : B.card ≤ 10) (ha : ∀ a ∈ B, 1 ≤ a ∧ a ≤ N)
    (hclosed : ∀ a ∈ B, ∀ z : ℕ,
      k < z → z < k+3*N → a ∣ z → z ∈ G) : B.card ≤ G.card := by
  classical
  obtain ⟨f, hfi, hf⟩ := Erdos650Ten.integer_matching B N k hB ha
  have hc := Finset.card_le_card_of_injOn f
    (s := (Finset.univ : Finset (↑B : Set ℕ))) (t := G)
    (fun a _ => hclosed a.val a.property (f a)
      (hf a).1 (hf a).2.1 (hf a).2.2) hfi.injOn
  simpa using hc

/-- At eleven labels the two cut maps cannot fit into a deficient
window. The same actual neighborhood supplies the extremal points,
the successor and predecessor closure, and the exceptional boundary. -/
theorem eleven_window_card (S : Finset ℕ) (N k : ℕ) (G : Finset ℕ)
    (hS : S.card ≤ 11) (ha : ∀ a ∈ S, 1 ≤ a ∧ a ≤ N)
    (_hG : ∀ z ∈ G, k < z ∧ z < k+3*N)
    (hclosed : ∀ a ∈ S, ∀ z : ℕ,
      k < z → z < k+3*N → a ∣ z → z ∈ G) :
    S.card ≤ G.card := by
  classical
  by_cases hsmall : S.card ≤ 10
  · exact ten_card_le_window S N k G hsmall ha hclosed
  have hs : S.card = 11 := by omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hSne
  have hten : (S.erase a₀).card ≤ G.card := by
    apply ten_card_le_window (S.erase a₀) N k G
    · rw [Finset.card_erase_of_mem ha₀, hs]
      omega
    · intro a h
      exact ha a (Finset.mem_of_mem_erase h)
    · intro a h z hz hz' hd
      exact hclosed a (Finset.mem_of_mem_erase h) z hz hz' hd
  rw [Finset.card_erase_of_mem ha₀, hs] at hten
  by_contra! hbad
  have hg : G.card = 10 := by omega
  let L := G.filter (fun z => z ≤ k+N)
  let M := G.filter (fun z => k+N < z ∧ z ≤ k+2*N)
  let R := G.filter (fun z => k+2*N < z)
  have hLM : Disjoint L M := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    simp only [L, M, Finset.mem_filter] at hz hz'
    omega
  have hMR : Disjoint (L ∪ M) R := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    simp only [Finset.mem_union, L, M, R, Finset.mem_filter] at hz hz'
    rcases hz with h | h <;> omega
  have heq : L ∪ M ∪ R = G := by
    ext z
    by_cases hz : z ∈ G
    · simp [L, M, R, hz]
      omega
    · simp [L, M, R, hz]
  have hsum : L.card + M.card + R.card = 10 := by
    rw [← Finset.card_union_of_disjoint hLM,
      ← Finset.card_union_of_disjoint hMR, heq, hg]
  let E₁ := S.image (cutPair (k+N))
  have hfirst (a : ℕ) (hsa : a ∈ S) : cutPair (k+N) a ∈ L ×ˢ M := by
    obtain ⟨ha0, haN⟩ := ha a hsa
    obtain ⟨hl, hr⟩ := cutLast_bounds (k+N) a (by omega)
    have hd := cutLast_dvd (k+N) a
    rw [Finset.mem_product]
    dsimp only [cutPair]
    exact ⟨Finset.mem_filter.mpr
      ⟨hclosed a hsa _ (by omega) (by omega) hd, hl⟩,
      Finset.mem_filter.mpr
      ⟨hclosed a hsa _ (by omega) (by omega) (dvd_add hd (dvd_refl _)),
        hr, by omega⟩⟩
  have hE₁ : E₁ ⊆ L ×ˢ M := by
    intro e he
    obtain ⟨a, hsa, rfl⟩ := Finset.mem_image.mp he
    exact hfirst a hsa
  have hc₁ : E₁.card = 11 := by
    rw [Finset.card_image_of_injective _ (cutPair_injective _), hs]
  have hcap₁ : 11 ≤ L.card * M.card := by
    have h := Finset.card_le_card hE₁
    rwa [hc₁, Finset.card_product] at h
  let S' := S.filter (fun a => a < N)
  let E₂' := S'.image (cutPair (k+2*N))
  have hdrop : S.card ≤ S'.card + 1 := by
    have hother : (S.filter (fun a => ¬ a < N)).card ≤ 1 :=
      Finset.card_le_one.mpr (by
        intro a hsa b hsb
        have ha' := ha a (Finset.mem_filter.mp hsa).1
        have hb' := ha b (Finset.mem_filter.mp hsb).1
        have hna := (Finset.mem_filter.mp hsa).2
        have hnb := (Finset.mem_filter.mp hsb).2
        omega)
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun a => a < N)
    change S'.card + _ = S.card at h
    omega
  have hsecond (a : ℕ) (hsa : a ∈ S) (hreg : a < N ∨ ¬ N ∣ k) :
      cutPair (k+2*N) a ∈ M ×ˢ R := by
    obtain ⟨ha0, haN⟩ := ha a hsa
    obtain ⟨hl, hr⟩ := cutLast_bounds (k+2*N) a (by omega)
    have hd := cutLast_dvd (k+2*N) a
    have hupper : cutLast (k+2*N) a + a < k+3*N := by
      by_contra! hh
      have hae : a = N := by omega
      have hle : cutLast (k+2*N) a = k+2*N := by omega
      have hd' : N ∣ k+2*N := by
        have hd₂ := hd
        rw [hle, hae] at hd₂
        exact hd₂
      have hdk : N ∣ k := by
        simpa using Nat.dvd_sub hd' (dvd_mul_left N 2)
      rcases hreg with hreg | hreg
      · omega
      · exact hreg hdk
    rw [Finset.mem_product]
    dsimp only [cutPair]
    exact ⟨Finset.mem_filter.mpr
      ⟨hclosed a hsa _ (by omega) (by omega) hd, by omega, hl⟩,
      Finset.mem_filter.mpr
      ⟨hclosed a hsa _ (by omega) hupper (dvd_add hd (dvd_refl _)), hr⟩⟩
  have hE₂' : E₂' ⊆ M ×ˢ R := by
    intro e he
    obtain ⟨a, hsa, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hsa, hlt⟩ := Finset.mem_filter.mp hsa
    exact hsecond a hsa (Or.inl hlt)
  have hcap₂ : 10 ≤ M.card * R.card := by
    have h := Finset.card_le_card hE₂'
    rw [Finset.card_product] at h
    have hc : E₂'.card = S'.card :=
      Finset.card_image_of_injective _ (cutPair_injective _)
    rw [hc] at h
    omega
  have hprofiles := deficiency_profiles L.card M.card R.card hsum hcap₁ hcap₂
  by_cases hboundary : N ∈ S ∧ N ∣ k
  · let p := k+N
    let q := k+2*N
    have hNpos : 0 < N := by
      have h := ha N hboundary.1
      omega
    have hpG : p ∈ G := hclosed N hboundary.1 _ (by dsimp [p]; omega)
      (by dsimp [p]; omega) (dvd_add hboundary.2 (dvd_refl _))
    have hqG : q ∈ G := hclosed N hboundary.1 _ (by dsimp [q]; omega)
      (by dsimp [q]; omega) (dvd_add hboundary.2 (dvd_mul_left N 2))
    have hp : p ∈ L := Finset.mem_filter.mpr ⟨hpG, by dsimp [p]; omega⟩
    have hq : q ∈ M :=
      Finset.mem_filter.mpr ⟨hqG, by dsimp [p, q]; omega, by dsimp [q]; omega⟩
    have hcolumn : ∀ w, (w, q) ∈ E₁ → w = p := by
      intro w hw
      obtain ⟨a, hsa, he⟩ := Finset.mem_image.mp hw
      have hw' := congrArg Prod.fst he
      have ht' := congrArg Prod.snd he
      dsimp only [cutPair] at hw' ht'
      have haN := (ha a hsa).2
      have hwb := (cutLast_bounds (k+N) a (by have h := ha a hsa; omega)).1
      dsimp [p, q] at *
      omega
    have hrow : ∀ t, (p, t) ∈ E₁ → t ≠ q →
        t ≤ 2*p ∧ 2*p-t ∈ L.erase p := by
      intro t ht htq
      obtain ⟨a, hsa, he⟩ := Finset.mem_image.mp ht
      have hw' := congrArg Prod.fst he
      have ht' := congrArg Prod.snd he
      dsimp only [cutPair] at hw' ht'
      have ha0 := (ha a hsa).1
      have haN := (ha a hsa).2
      have hd : a ∣ p := by
        rw [← hw']
        exact cutLast_dvd _ _
      have halt : a < N := by
        dsimp [p, q] at *
        omega
      have hap : a ≤ p := by dsimp [p]; omega
      have hform : 2*p-t = p-a := by omega
      have hmem : 2*p-t ∈ G := by
        apply hclosed a hsa
        · dsimp [p] at *
          omega
        · dsimp [p] at *
          omega
        · rw [hform]
          exact Nat.dvd_sub hd (dvd_refl _)
      refine ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hmem, ?_⟩⟩⟩
      · dsimp [p] at *
        omega
      · omega
      · dsimp [p] at *
        omega
    have hgap : ∀ e ∈ E₁, ∀ f ∈ E₁, e.2-e.1 = f.2-f.1 → e = f := by
      intro e he f hf hh
      obtain ⟨a, hsa, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b, hsb, rfl⟩ := Finset.mem_image.mp hf
      have hab : a = b := by simpa [cutPair] using hh
      subst b
      rfl
    obtain ⟨hweak, hstrict⟩ :=
      boundary_capacity E₁ L M p q hp hq hE₁ hcolumn hrow hgap
    rw [hc₁] at hweak hstrict
    rcases hprofiles with ⟨hl, hm, hr⟩ | ⟨hl, hm, hr⟩ | ⟨hl, hm, hr⟩
    · rw [hl, hm] at hweak
      omega
    · have h := hstrict (by omega)
      rw [hl, hm] at h
      omega
    · have h := hstrict (by omega)
      rw [hl, hm] at h
      omega
  · have hregular (a : ℕ) (hsa : a ∈ S) : a < N ∨ ¬ N ∣ k := by
      by_cases hlt : a < N
      · exact Or.inl hlt
      · have he : a = N := by have h := ha a hsa; omega
        subst a
        exact Or.inr (fun hd => hboundary ⟨hsa, hd⟩)
    let E₂ := S.image (cutPair (k+2*N))
    have hE₂ : E₂ ⊆ M ×ˢ R := by
      intro e he
      obtain ⟨a, hsa, rfl⟩ := Finset.mem_image.mp he
      exact hsecond a hsa (hregular a hsa)
    have hc₂ : E₂.card = 11 := by
      rw [Finset.card_image_of_injective _ (cutPair_injective _), hs]
    have hLpos : 0 < L.card := by
      by_contra! h
      have he : L.card = 0 := by omega
      rw [he] at hcap₁
      omega
    have hRpos : 0 < R.card := by
      by_contra! h
      have he : R.card = 0 := by omega
      rw [he] at hcap₂
      omega
    have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
    let ell := G.min' hGne
    let rho := G.max' hGne
    have hellG : ell ∈ G := Finset.min'_mem _ _
    have hrhoG : rho ∈ G := Finset.max'_mem _ _
    have hell : ell ∈ L := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hLpos
      obtain ⟨hwG, hwN⟩ := Finset.mem_filter.mp hw
      have hmin : ell ≤ w := Finset.min'_le G w hwG
      exact Finset.mem_filter.mpr ⟨hellG, by omega⟩
    have hrho : rho ∈ R := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hRpos
      obtain ⟨hwG, hwN⟩ := Finset.mem_filter.mp hw
      have hmax : w ≤ rho := Finset.le_max' G w hwG
      exact Finset.mem_filter.mpr ⟨hrhoG, by omega⟩
    have hLow : ∀ t, (ell, t) ∈ E₁ → 2*t ≤ ell+rho := by
      intro t ht
      obtain ⟨a, hsa, he⟩ := Finset.mem_image.mp ht
      have hw' := congrArg Prod.fst he
      have ht' := congrArg Prod.snd he
      dsimp only [cutPair] at hw' ht'
      have ha0 := (ha a hsa).1
      have haN := (ha a hsa).2
      have hpair := Finset.mem_product.mp (hfirst a hsa)
      have htM := Finset.mem_filter.mp hpair.2
      dsimp only [cutPair] at htM
      have hd := cutLast_dvd (k+N) a
      have hu : t+a < k+3*N := by
        by_contra! hh
        have hae : a = N := by omega
        have hwk : cutLast (k+N) a = k+N := by omega
        have hdkN : N ∣ k+N := by
          have hd₂ := hd
          rw [hwk, hae] at hd₂
          exact hd₂
        have hdk : N ∣ k := by simpa using Nat.dvd_sub hdkN (dvd_refl N)
        rcases hregular a hsa with halt | hn
        · omega
        · exact hn hdk
      have hz : t+a ∈ G := by
        apply hclosed a hsa _ (by omega) hu
        rw [← ht']
        exact dvd_add (dvd_add hd (dvd_refl _)) (dvd_refl _)
      have hzmax : t+a ≤ rho := Finset.le_max' G _ hz
      omega
    have hHigh : ∀ t, (t, rho) ∈ E₂ → ell+rho ≤ 2*t := by
      intro t ht
      obtain ⟨a, hsa, he⟩ := Finset.mem_image.mp ht
      have hw' := congrArg Prod.fst he
      have ht' := congrArg Prod.snd he
      dsimp only [cutPair] at hw' ht'
      have ha0 := (ha a hsa).1
      have haN := (ha a hsa).2
      have hpair := Finset.mem_product.mp (hsecond a hsa (hregular a hsa))
      have htM := Finset.mem_filter.mp hpair.1
      dsimp only [cutPair] at htM
      have hd : a ∣ t := by
        rw [← hw']
        exact cutLast_dvd _ _
      have hz : t-a ∈ G := hclosed a hsa _
        (by omega) (by omega) (Nat.dvd_sub hd (dvd_refl _))
      have hzmin : ell ≤ t-a := Finset.min'_le G _ hz
      omega
    have hcapacity := cut_capacity E₁ E₂ L M R ell rho
      hell hrho hE₁ hE₂ hLow hHigh
    rw [hc₁, hc₂] at hcapacity
    rcases hprofiles with ⟨hl, hm, hr⟩ | ⟨hl, hm, hr⟩ | ⟨hl, hm, hr⟩
    · rw [hl, hm, hr] at hcapacity
      omega
    · rw [hl, hm, hr] at hcapacity
      omega
    · rw [hl, hm, hr] at hcapacity
      omega

/-- Full integer Hall transport for at most eleven divisors. -/
theorem integer_matching (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 11)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a := by
  classical
  let t (a : (↑A : Set ℕ)) : Finset ℕ :=
    (Finset.Ioo k (k+3*N)).filter (fun b => a.val ∣ b)
  suffices hm : ∀ s : Finset (↑A : Set ℕ), s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hm
    refine ⟨f, hi, fun a => ?_⟩
    have h := hf a
    simpa [t, and_assoc] using h
  intro s
  let B := s.image Subtype.val
  let G := s.biUnion t
  have hc : B.card = s.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hsub : B ⊆ A := by
    intro a ha'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha'
    exact v.property
  have hB : B.card ≤ 11 := (Finset.card_le_card hsub).trans hA
  have hG : ∀ z ∈ G, k < z ∧ z < k+3*N := by
    intro z hz
    obtain ⟨a, hsa, hz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hz).1
  have hclosed : ∀ a ∈ B, ∀ z : ℕ,
      k < z → z < k+3*N → a ∣ z → z ∈ G := by
    intro a hba z hz hz' hd
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hba
    exact Finset.mem_biUnion.mpr
      ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hz, hz'⟩, hd⟩⟩
  have h := eleven_window_card B N k G hB (fun a hba => ha a (hsub hba)) hG hclosed
  rwa [hc] at h

theorem matching_of_card_le_eleven (A : Finset ℕ) (N : ℕ)
    (hcard : A.card ≤ 11) (hb : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (x : ℝ) (hx : 1 ≤ x) :
    Erdos650Ten.HasMatching A x (3 * (N : ℝ)) A.card := by
  classical
  let k := ⌊x⌋₊
  obtain ⟨f, hfi, hf⟩ := integer_matching A N k hcard hb
  let e : Fin A.card ≃ (↑A : Set ℕ) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => (e i).val, f ∘ e, Subtype.val_injective.comp e.injective,
    hfi.comp e.injective, fun i => (e i).property, ?_, fun i => (hf (e i)).2.2⟩
  intro i
  have hzero : 0 ≤ x := by linarith
  have hk : (k : ℝ) ≤ x := Nat.floor_le hzero
  have hlt : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
  obtain ⟨hlo,hhi,_⟩ := hf (e i)
  change x < (f (e i) : ℝ) ∧ (f (e i) : ℝ) < x+3*(N:ℝ)
  constructor
  · have hh : ((k+1 : ℕ) : ℝ) ≤ (f (e i) : ℝ) := by exact_mod_cast hlo
    push_cast at hh
    exact hlt.trans_le hh
  · have hh : (f (e i) : ℝ) < ((k+3*N : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at hh
    linarith

theorem fScale_three_small (m : ℕ) (hm : m ≤ 11) :
    Erdos650Ten.fScale 3 m = m := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      Erdos650Ten.HasMatching A x (3 * (N : ℝ)) m := by
    intro N A hA hb x hx
    simpa [hA] using matching_of_card_le_eleven A N (by omega) hb x hx
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      Erdos650Ten.HasMatching A x (3 * (N : ℝ)) r) : r ≤ m := by
    let A : Finset ℕ := Finset.Icc 1 m
    have hA : A.card = m := by simp [A]
    obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ :=
      hr m A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i, ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold Erdos650Ten.fScale
  apply le_antisymm
  · exact csSup_le ⟨m,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨m,fun r hr => hupper r hr⟩ hvalid

theorem fScale_three_eleven : Erdos650Ten.fScale 3 11 = 11 :=
  fScale_three_small 11 (by decide)

#print axioms ten_card_le_window
#print axioms eleven_window_card
#print axioms integer_matching
#print axioms matching_of_card_le_eleven
#print axioms fScale_three_small
#print axioms fScale_three_eleven

end Erdos650Eleven

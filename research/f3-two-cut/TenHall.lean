module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.FinCases
public import TenCore

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000

@[expose] public section

namespace Erdos650Ten

def HasMatching (A : Finset ℕ) (x L : ℝ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, x < (b i : ℝ) ∧ (b i : ℝ) < x + L) ∧
    (∀ i, a i ∣ b i)

noncomputable def fScale (c : ℝ) (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (c * (N : ℝ)) r}

private def lastMultiple (k a : ℕ) : ℕ := k - k % a

private lemma lastMultiple_dvd (k a : ℕ) : a ∣ lastMultiple k a := by
  refine ⟨k/a, ?_⟩
  have h := Nat.mod_add_div k a
  unfold lastMultiple
  omega

private lemma lastMultiple_bounds (k a : ℕ) (ha : 0 < a) :
    lastMultiple k a ≤ k ∧ k < lastMultiple k a + a := by
  have h := Nat.mod_lt k ha
  have h' := Nat.mod_le k a
  unfold lastMultiple
  omega

/-- The full first-cut product forces arithmetic closure incompatible
with the sorted nine-point neighborhood. -/
theorem saturated_window_impossible (N k : ℕ) (G L M R : Finset ℕ)
    (hG : ∀ z ∈ G, k < z ∧ z < k+3*N)
    (hL : ∀ z, z ∈ L ↔ z ∈ G ∧ z ≤ k+N)
    (hM : ∀ z, z ∈ M ↔ z ∈ G ∧ k+N < z ∧ z ≤ k+2*N)
    (hR : ∀ z, z ∈ R ↔ z ∈ G ∧ k+2*N < z)
    (hLc : L.card = 2) (hMc : M.card = 5) (hRc : R.card = 2)
    (hpairs : ∀ w ∈ L, ∀ t ∈ M, ∃ a : ℕ,
      1 ≤ a ∧ a ≤ N ∧ t = w+a ∧ a ∣ w ∧
      (∀ z : ℕ, k < z → z < k+3*N → a ∣ z → z ∈ G)) : False := by
  classical
  let le := L.orderEmbOfFin hLc
  let me := M.orderEmbOfFin hMc
  let re := R.orderEmbOfFin hRc
  let l₁ := le 0
  let l₂ := le 1
  let m₁ := me 0
  let m₂ := me 1
  let m₃ := me 2
  let m₄ := me 3
  let m₅ := me 4
  let r₁ := re 0
  let r₂ := re 1
  have hle (i : Fin 2) : le i ∈ L := L.orderEmbOfFin_mem hLc i
  have hme (i : Fin 5) : me i ∈ M := M.orderEmbOfFin_mem hMc i
  have hre (i : Fin 2) : re i ∈ R := R.orderEmbOfFin_mem hRc i
  have h₁ : l₁ < l₂ := le.strictMono (by decide)
  have h₂ : l₂ < m₁ := by
    have hh := (hL _).mp (hle 1)
    have hh' := (hM _).mp (hme 0)
    dsimp [l₂,m₁]
    omega
  have h₃ : m₁ < m₂ := me.strictMono (by decide)
  have h₄ : m₂ < m₃ := me.strictMono (by decide)
  have h₅ : m₃ < m₄ := me.strictMono (by decide)
  have h₆ : m₄ < m₅ := me.strictMono (by decide)
  have h₇ : m₅ < r₁ := by
    have hh := (hM _).mp (hme 4)
    have hh' := (hR _).mp (hre 0)
    dsimp [m₅,r₁]
    omega
  have h₈ : r₁ < r₂ := re.strictMono (by decide)
  have Lcases (z : ℕ) (hz : z ∈ L) : z=l₁ ∨ z=l₂ := by
    have hrange : z ∈ Set.range le := by
      change z ∈ Set.range (L.orderEmbOfFin hLc)
      rw [Finset.range_orderEmbOfFin]
      exact hz
    obtain ⟨i,rfl⟩ := hrange
    fin_cases i <;> simp [l₁,l₂]
  have Mcases (z : ℕ) (hz : z ∈ M) :
      z=m₁ ∨ z=m₂ ∨ z=m₃ ∨ z=m₄ ∨ z=m₅ := by
    have hrange : z ∈ Set.range me := by
      change z ∈ Set.range (M.orderEmbOfFin hMc)
      rw [Finset.range_orderEmbOfFin]
      exact hz
    obtain ⟨i,rfl⟩ := hrange
    fin_cases i <;> simp [m₁,m₂,m₃,m₄,m₅]
  have Rcases (z : ℕ) (hz : z ∈ R) : z=r₁ ∨ z=r₂ := by
    have hrange : z ∈ Set.range re := by
      change z ∈ Set.range (R.orderEmbOfFin hRc)
      rw [Finset.range_orderEmbOfFin]
      exact hz
    obtain ⟨i,rfl⟩ := hrange
    fin_cases i <;> simp [r₁,r₂]
  have nine (z : ℕ) (hz : z ∈ G) :
      Erdos650Ten.Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ z := by
    unfold Erdos650Ten.Nine
    by_cases hl : z ≤ k+N
    · have hh := Lcases z ((hL z).mpr ⟨hz,hl⟩)
      omega
    · by_cases hm : z ≤ k+2*N
      · have hh := Mcases z ((hM z).mpr ⟨hz,by omega,hm⟩)
        omega
      · have hh := Rcases z ((hR z).mpr ⟨hz,by omega⟩)
        omega
  have middle_strict (t : ℕ) (ht : t ∈ M) : t < k+2*N := by
    obtain ⟨a,_,ha,he,_,_⟩ := hpairs l₁ (hle 0) t ht
    have hl₂ := ((hL l₂).mp (hle 1)).2
    omega
  have successor (w : ℕ) (hw : w ∈ L) (t : ℕ) (ht : t ∈ M) :
      2*t-w ∈ G := by
    obtain ⟨a,ha,haN,he,hd,hclosed⟩ := hpairs w hw t ht
    have hlow := ((hM t).mp ht).2.1
    have hhigh := middle_strict t ht
    have hform : 2*t-w = w+2*a := by omega
    apply hclosed (2*t-w) (by omega) (by omega)
    rw [hform]
    exact Nat.dvd_add hd (dvd_mul_left a 2)
  have htop : r₁ = 2*m₅-l₂ := by
    have hp := nine _ (successor l₂ (hle 1) m₅ (hme 4))
    have hq := nine _ (successor l₁ (hle 0) m₅ (hme 4))
    unfold Erdos650Ten.Nine at hp hq
    omega
  have ha := nine _ (successor l₂ (hle 1) m₁ (hme 0))
  have hb := nine _ (successor l₂ (hle 1) m₂ (hme 1))
  have hc := nine _ (successor l₂ (hle 1) m₃ (hme 2))
  have hd := nine _ (successor l₂ (hle 1) m₄ (hme 3))
  have e₄ : 2*m₄-l₂=m₅ := by
    have hh := hd
    unfold Erdos650Ten.Nine at hh
    omega
  have e₃ : 2*m₃-l₂=m₄ := by
    have hh := hc
    unfold Erdos650Ten.Nine at hh
    omega
  have e₂ : 2*m₂-l₂=m₃ := by
    have hh := hb
    unfold Erdos650Ten.Nine at hh
    omega
  have e₁ : 2*m₁-l₂=m₂ := by
    have hh := ha
    unfold Erdos650Ten.Nine at hh
    omega
  have he : Erdos650Ten.Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂
      (l₂+3*(m₁-l₂)) := by
    apply nine
    obtain ⟨a,ha,_,he,hd,hclosed⟩ := hpairs l₂ (hle 1) m₁ (hme 0)
    have hm₂ := (hG m₂ ((hM m₂).mp (hme 1)).1).1
    have hm₃ := (hG m₃ ((hM m₃).mp (hme 2)).1).2
    have hdiff : m₁-l₂=a := by omega
    apply hclosed _ (by omega) (by omega)
    rw [hdiff]
    exact Nat.dvd_add hd (dvd_mul_left a 3)
  exact Erdos650Ten.saturated_impossible l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ htop ha hb hc hd he

/-- Every actual neighborhood of at least two divisors has squared size
at least eight times the divisor count. No upper bound on the count is used. -/
theorem integer_neighborhood_square (A : Finset ℕ) (N k : ℕ)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (s : Finset (↑A : Set ℕ)) (hs : 2 ≤ s.card) :
    8 * s.card ≤
      (s.biUnion (fun a => (Finset.Ioo k (k+3*N)).filter
        (fun b => a.val ∣ b))).card *
      (s.biUnion (fun a => (Finset.Ioo k (k+3*N)).filter
        (fun b => a.val ∣ b))).card := by
  classical
  let t (a : (↑A : Set ℕ)) : Finset ℕ :=
    (Finset.Ioo k (k+3*N)).filter (fun b => a.val ∣ b)
  let G := s.biUnion t
  let L := G.filter (fun b => b ≤ k+N)
  let M := G.filter (fun b => k+N < b ∧ b ≤ k+2*N)
  let R := G.filter (fun b => k+2*N < b)
  have hLM : Disjoint L M := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [L, M, Finset.mem_filter] at hb hc
    omega
  have hMR : Disjoint (L ∪ M) R := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union, L, M, R, Finset.mem_filter] at hb hc
    rcases hb with h | h <;> omega
  have heq : L ∪ M ∪ R = G := by
    ext b
    by_cases hb : b ∈ G
    · (simp [L, M, R, hb]; omega)
    · simp [L, M, R, hb]
  have hG : L.card + M.card + R.card = G.card := by
    rw [← Finset.card_union_of_disjoint hLM, ← Finset.card_union_of_disjoint hMR, heq]
  have hN (a : (↑A : Set ℕ)) : 1 ≤ a.val ∧ a.val ≤ N := ha a.val a.property
  have memG {a : (↑A : Set ℕ)} {b : ℕ} (hs : a ∈ s) (hb : k < b)
      (hb' : b < k+3*N) (hd : a.val ∣ b) : b ∈ G := by
    exact Finset.mem_biUnion.mpr ⟨a, hs,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  let pair (c : ℕ) (a : (↑A : Set ℕ)) : ℕ × ℕ :=
    (lastMultiple c a.val, lastMultiple c a.val + a.val)
  have pairinj (c : ℕ) : Function.Injective (pair c) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [pair] at h1 h2
    apply Subtype.ext
    omega
  have pair_mem (a : (↑A : Set ℕ)) (hsa : a ∈ s) : pair (k+N) a ∈ L ×ˢ M := by
    change a ∈ s at hsa
    have ⟨ha0, han⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+N) a.val (by omega)
    have hd := lastMultiple_dvd (k+N) a.val
    change pair (k+N) a ∈ L ×ˢ M
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) hd, hl⟩,
      Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) (dvd_add hd (dvd_refl _)),
         hr, by omega⟩⟩
  have h₁ : s.card ≤ L.card*M.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn (pair (k+N)) pair_mem (pairinj _).injOn
  let s' := s.filter (fun a => a.val < N)
  have hdropped : s.card ≤ s'.card + 1 := by
    by_cases h : ∃ a ∈ s, a.val = N
    · obtain ⟨a, hsa, haN⟩ := h
      have he : s' = s.erase a := by
        ext b
        simp only [s', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hb, hlt⟩
          refine ⟨fun eq => ?_, hb⟩
          subst b
          omega
        · rintro ⟨hne, hb⟩
          refine ⟨hb, lt_of_le_of_ne (hN b).2 ?_⟩
          intro hval
          exact hne (Subtype.ext (hval.trans haN.symm))
      rw [he, Finset.card_erase_add_one hsa]
    · have he : s' = s := by
        ext b
        simp only [s', Finset.mem_filter]
        exact ⟨And.left, fun hb => ⟨hb,
          lt_of_le_of_ne (hN b).2 (fun eq => h ⟨b,hb,eq⟩)⟩⟩
      rw [he]
      omega
  have h₂ : s'.card ≤ M.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+2*N)) ?_ (pairinj _).injOn
    intro a hsa
    change a ∈ s' at hsa
    obtain ⟨has, han⟩ := Finset.mem_filter.mp hsa
    have ⟨ha0, _⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+2*N) a.val (by omega)
    have hd := lastMultiple_dvd (k+2*N) a.val
    change pair (k+2*N) a ∈ M ×ˢ R
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) hd, by omega, hl⟩,
      Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) (dvd_add hd (dvd_refl _)), hr⟩⟩
  have hcap := two_cut_capacity s.card L.card M.card R.card hs h₁ (by omega)
  rw [hG] at hcap
  exact hcap

/-- Hall's condition from actual multiples; all arithmetic transport is proved. -/
theorem integer_matching (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 10)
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
  let G := s.biUnion t
  let L := G.filter (fun b => b ≤ k+N)
  let M := G.filter (fun b => k+N < b ∧ b ≤ k+2*N)
  let R := G.filter (fun b => k+2*N < b)
  have hLM : Disjoint L M := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [L, M, Finset.mem_filter] at hb hc
    omega
  have hMR : Disjoint (L ∪ M) R := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union, L, M, R, Finset.mem_filter] at hb hc
    rcases hb with h | h <;> omega
  have heq : L ∪ M ∪ R = G := by
    ext b
    by_cases hb : b ∈ G
    · (simp [L, M, R, hb]; omega)
    · simp [L, M, R, hb]
  have hG : L.card + M.card + R.card = G.card := by
    rw [← Finset.card_union_of_disjoint hLM, ← Finset.card_union_of_disjoint hMR, heq]
  have hN (a : (↑A : Set ℕ)) : 1 ≤ a.val ∧ a.val ≤ N := ha a.val a.property
  have memG {a : (↑A : Set ℕ)} {b : ℕ} (hs : a ∈ s) (hb : k < b)
      (hb' : b < k+3*N) (hd : a.val ∣ b) : b ∈ G := by
    exact Finset.mem_biUnion.mpr ⟨a, hs,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  let pair (c : ℕ) (a : (↑A : Set ℕ)) : ℕ × ℕ :=
    (lastMultiple c a.val, lastMultiple c a.val + a.val)
  have pairinj (c : ℕ) : Function.Injective (pair c) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [pair] at h1 h2
    apply Subtype.ext
    omega
  have pair_mem (a : (↑A : Set ℕ)) (hsa : a ∈ s) : pair (k+N) a ∈ L ×ˢ M := by
    change a ∈ s at hsa
    have ⟨ha0, han⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+N) a.val (by omega)
    have hd := lastMultiple_dvd (k+N) a.val
    change pair (k+N) a ∈ L ×ˢ M
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) hd, hl⟩,
      Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) (dvd_add hd (dvd_refl _)),
         hr, by omega⟩⟩
  have h₁ : s.card ≤ L.card*M.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn (pair (k+N)) pair_mem (pairinj _).injOn
  let s' := s.filter (fun a => a.val < N)
  have hdropped : s.card ≤ s'.card + 1 := by
    by_cases h : ∃ a ∈ s, a.val = N
    · obtain ⟨a, hsa, haN⟩ := h
      have he : s' = s.erase a := by
        ext b
        simp only [s', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hb, hlt⟩
          refine ⟨fun eq => ?_, hb⟩
          subst b
          omega
        · rintro ⟨hne, hb⟩
          refine ⟨hb, lt_of_le_of_ne (hN b).2 ?_⟩
          intro hval
          exact hne (Subtype.ext (hval.trans haN.symm))
      rw [he, Finset.card_erase_add_one hsa]
    · have he : s' = s := by
        ext b
        simp only [s', Finset.mem_filter]
        exact ⟨And.left, fun hb => ⟨hb,
          lt_of_le_of_ne (hN b).2 (fun eq => h ⟨b,hb,eq⟩)⟩⟩
      rw [he]
      omega
  have h₂ : s'.card ≤ M.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+2*N)) ?_ (pairinj _).injOn
    intro a hsa
    change a ∈ s' at hsa
    obtain ⟨has, han⟩ := Finset.mem_filter.mp hsa
    have ⟨ha0, _⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+2*N) a.val (by omega)
    have hd := lastMultiple_dvd (k+2*N) a.val
    change pair (k+2*N) a ∈ M ×ˢ R
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) hd, by omega, hl⟩,
      Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) (dvd_add hd (dvd_refl _)), hr⟩⟩
  have hcard : s.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun a _ => a.property) ?_
    exact Subtype.val_injective.injOn
  by_contra! hbad
  change G.card < s.card at hbad
  have hprofile := Erdos650Ten.unique_deficiency s.card M.card L.card R.card
    (hcard.trans hA) (by omega) (by simpa [Nat.mul_comm] using h₁) (by omega)
  obtain ⟨hs10,hm5,hl2,hr2⟩ := hprofile
  have image_eq : s.image (pair (k+N)) = L ×ˢ M := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      exact pair_mem a ha
    · rw [Finset.card_image_of_injective _ (pairinj _), Finset.card_product,hl2,hm5,hs10]
  apply saturated_window_impossible N k G L M R
  · intro z hz
    obtain ⟨a,_,hz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hz).1
  · intro z
    simp only [L, Finset.mem_filter]
  · intro z
    simp only [M, Finset.mem_filter]
  · intro z
    simp only [R, Finset.mem_filter]
  · exact hl2
  · exact hm5
  · exact hr2
  · intro w hw z hz
    have hp : (w,z) ∈ s.image (pair (k+N)) := by
      rw [image_eq]
      exact Finset.mem_product.mpr ⟨hw,hz⟩
    obtain ⟨a,has,he⟩ := Finset.mem_image.mp hp
    have hw' := congrArg Prod.fst he
    have hz' := congrArg Prod.snd he
    simp only [pair] at hw' hz'
    refine ⟨a.val,(hN a).1,(hN a).2,by omega,?_,?_⟩
    · rw [← hw']
      exact lastMultiple_dvd _ _
    · intro b hb hb' hdiv
      exact memG has hb hb' hdiv

theorem matching_of_card_le_ten (A : Finset ℕ) (N : ℕ)
    (hcard : A.card ≤ 10) (hb : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (x : ℝ) (hx : 1 ≤ x) : HasMatching A x (3 * (N : ℝ)) A.card := by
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

theorem fScale_three_small (m : ℕ) (hm : m ≤ 10) : fScale 3 m = m := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      HasMatching A x (3 * (N : ℝ)) m := by
    intro N A hA hb x hx
    simpa [hA] using matching_of_card_le_ten A N (by omega) hb x hx
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      HasMatching A x (3 * (N : ℝ)) r) : r ≤ m := by
    let A : Finset ℕ := Finset.Icc 1 m
    have hA : A.card = m := by simp [A]
    obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ :=
      hr m A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i, ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold fScale
  apply le_antisymm
  · exact csSup_le ⟨m,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨m,fun r hr => hupper r hr⟩ hvalid

theorem fScale_three_ten : fScale 3 10 = 10 := fScale_three_small 10 (by decide)

#print axioms saturated_window_impossible
#print axioms integer_matching
#print axioms matching_of_card_le_ten
#print axioms fScale_three_small
#print axioms fScale_three_ten
end Erdos650Ten

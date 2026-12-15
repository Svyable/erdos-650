import Ferrers
import ProfileFourteen
import DenseFive
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

/-!
# Actual-window to rank-packet translation for fourteen labels

The ordered-reflection profile reduction leaves nine regular profiles for a
fourteen-label / thirteen-mark open-`3N` window.  The `(5,3,5)` profile was
previously excluded only as a finite rank packet (`dense_packet_false`):
four APs force two first-cut edges to share a gap.  This file proves that an
actual deficient window of profile `(5,3,5)` would produce exactly that
packet, closing the profile, and isolates the translation in a
profile-independent form so it can be reused on the other eight profiles.

Translation: for a cut geometry `L, M, R` with edge sets `E, F`, rank every
mark by the number of marks below it.  For a middle mark `t`, the packet row
collects the rank triples `(rank u, rank t, rank v)` over all arithmetic
progressions `u + v = 2t` arising from a first-cut edge `(u,t) ∈ E`
(`v = 2t-u` its successor) or a second-cut edge `(t,v) ∈ F`
(`u = 2t-v` its predecessor); the two descriptions agree on progressions
crossing both cuts.  Each row is an antichain, its left count is the
`E`-indegree of `t`, its right count is the `F`-outdegree of `t`, rows of
increasing middles are pairwise compatible, and left gaps are distinct.
No thirteen-label theorem is assumed; this is a fourteen-label argument,
not thirteen plus a row.
-/

namespace Erdos650Twelve.Thirteen

open Erdos650Fourteen.DenseFive (Triple leftCount rightCount choices compatible
  accepted dense_packet_false genRow)

/-! ## Generic sorted-list helpers -/

theorem exists_insert_sorted {α : Type*} (key : α → ℕ) :
    ∀ {A : List α}, A.Pairwise (fun a b => key a < key b) → ∀ a : α,
      (∀ b ∈ A, key a ≠ key b) →
      ∃ B : List α, (∀ p, p ∈ B ↔ p = a ∨ p ∈ A) ∧
        B.Pairwise (fun x y => key x < key y) := by
  intro A
  induction A with
  | nil =>
      intro _ a _
      exact ⟨[a], by simp, by simp⟩
  | cons b A ih =>
      intro hA a ha
      rw [List.pairwise_cons] at hA
      obtain ⟨hbA, hA'⟩ := hA
      have hab : key a ≠ key b := ha b (List.mem_cons.mpr (Or.inl rfl))
      have ha' : ∀ c ∈ A, key a ≠ key c :=
        fun c hc => ha c (List.mem_cons_of_mem b hc)
      by_cases hlt : key a < key b
      · refine ⟨a :: b :: A, by intro p; simp only [List.mem_cons], ?_⟩
        rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr ⟨hbA, hA'⟩⟩
        intro x hx
        cases List.mem_cons.mp hx with
        | inl heq => rw [heq]; exact hlt
        | inr hxA => exact lt_trans hlt (hbA x hxA)
      · have hba : key b < key a :=
          lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hab)
        obtain ⟨B, hBmem, hBpair⟩ := ih hA' a ha'
        refine ⟨b :: B, ?_, ?_⟩
        · intro p
          simp only [List.mem_cons, hBmem]
          tauto
        · rw [List.pairwise_cons]
          refine ⟨?_, hBpair⟩
          intro x hx
          cases (hBmem x).mp hx with
          | inl heq => rw [heq]; exact hba
          | inr hxA => exact hbA x hxA

theorem exists_sorted_list {α : Type*} [DecidableEq α] (key : α → ℕ) (P : Finset α)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, key p = key q → p = q) :
    ∃ A : List α, (∀ p, p ∈ A ↔ p ∈ P) ∧
      A.Pairwise (fun a b => key a < key b) := by
  induction P using Finset.induction with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert a P haP ih =>
      have hinjP : ∀ p ∈ P, ∀ q ∈ P, key p = key q → p = q :=
        fun p hp q hq =>
          hinj p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq)
      obtain ⟨A, hAmem, hApair⟩ := ih hinjP
      have haA : ∀ b ∈ A, key a ≠ key b := by
        intro b hb heq
        have hbP : b ∈ P := (hAmem b).mp hb
        have hab : a = b :=
          hinj a (Finset.mem_insert_self a P) b (Finset.mem_insert_of_mem hbP) heq
        exact haP (hab ▸ hbP)
      obtain ⟨B, hBmem, hBpair⟩ := exists_insert_sorted key hApair a haA
      refine ⟨B, ?_, hBpair⟩
      intro p
      rw [hBmem p, hAmem p]
      simp [Finset.mem_insert]

theorem nodup_of_pairwise_key_lt {α : Type*} {key : α → ℕ} {A : List α}
    (h : A.Pairwise (fun a b => key a < key b)) : A.Nodup := by
  apply List.Pairwise.imp _ h
  intro a b hab heq
  rw [heq] at hab
  exact lt_irrefl _ hab

theorem filter_length_eq_card {α : Type*} [DecidableEq α] {A : List α}
    {P : Finset α} (hA : A.Nodup) (hmem : ∀ p, p ∈ A ↔ p ∈ P) (q : α → Bool) :
    (A.filter q).length = (P.filter (fun p => q p = true)).card := by
  have h1 : (A.filter q).toFinset = P.filter (fun p => q p = true) := by
    ext p
    simp [hmem p]
  have h2 := List.toFinset_card_of_nodup (hA.filter q)
  rw [h1] at h2
  exact h2.symm

/-! ## Rank of a mark and its inverse -/

/-- Rank of `v` among the marks `G`: the number of marks strictly below it. -/
def rankOf (G : Finset ℤ) (v : ℤ) : ℕ := (G.filter (fun u => u < v)).card

theorem rankOf_lt {G : Finset ℤ} {v : ℤ} (hv : v ∈ G) : rankOf G v < G.card := by
  unfold rankOf
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro hEq
  have hmem : v ∈ G.filter (fun u => u < v) := by
    rw [hEq]
    exact hv
  exact lt_irrefl v (Finset.mem_filter.mp hmem).2

theorem rankOf_lt_rankOf {G : Finset ℤ} {u v : ℤ} (hu : u ∈ G) (h : u < v) :
    rankOf G u < rankOf G v := by
  unfold rankOf
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨hwG, hwu⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwG, lt_trans hwu h⟩
  · intro hEq
    have hmem : u ∈ G.filter (fun w => w < u) := by
      rw [hEq]
      exact Finset.mem_filter.mpr ⟨hu, h⟩
    exact lt_irrefl u (Finset.mem_filter.mp hmem).2

theorem rankOf_le_rankOf {G : Finset ℤ} {u v : ℤ} (h : u ≤ v) :
    rankOf G u ≤ rankOf G v := by
  unfold rankOf
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hwG, hwu⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hwG, lt_of_lt_of_le hwu h⟩

theorem eq_of_rankOf_eq {G : Finset ℤ} {u v : ℤ} (hu : u ∈ G) (hv : v ∈ G)
    (h : rankOf G u = rankOf G v) : u = v := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact absurd h (ne_of_lt (rankOf_lt_rankOf hu hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (rankOf_lt_rankOf hv hgt))

theorem le_of_rankOf_le {G : Finset ℤ} {u v : ℤ} (_hu : u ∈ G) (hv : v ∈ G)
    (h : rankOf G u ≤ rankOf G v) : u ≤ v := by
  by_contra hcon
  push Not at hcon
  exact absurd h (not_le_of_gt (rankOf_lt_rankOf hv hcon))

/-- The mark of rank `i`, when it exists. -/
noncomputable def rankVal (G : Finset ℤ) (i : ℕ) : ℤ :=
  if h : ∃ v ∈ G, rankOf G v = i then Classical.choose h else 0

theorem rankVal_rankOf {G : Finset ℤ} {v : ℤ} (hv : v ∈ G) :
    rankVal G (rankOf G v) = v := by
  unfold rankVal
  rw [dif_pos ⟨v, hv, rfl⟩]
  obtain ⟨hw, hw2⟩ :=
    Classical.choose_spec (⟨v, hv, rfl⟩ : ∃ w ∈ G, rankOf G w = rankOf G v)
  exact eq_of_rankOf_eq hw hv hw2

theorem exists_rankOf_eq {G : Finset ℤ} {i : ℕ} (hi : i < G.card) :
    ∃ v ∈ G, rankOf G v = i := by
  by_contra hcon
  push Not at hcon
  have hinj : Set.InjOn (rankOf G) G :=
    fun u hu v hv he => eq_of_rankOf_eq hu hv he
  have hcard : (G.image (rankOf G)).card = G.card :=
    Finset.card_image_of_injOn hinj
  have hsub : G.image (rankOf G) ⊆ (Finset.range G.card).erase i := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr
      ⟨hcon v hv, Finset.mem_range.mpr (rankOf_lt hv)⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_range.mpr hi),
    Finset.card_range] at hle
  omega

theorem rankVal_spec {G : Finset ℤ} {i : ℕ} (hi : i < G.card) :
    rankVal G i ∈ G ∧ rankOf G (rankVal G i) = i := by
  obtain ⟨v, hv, hr⟩ := exists_rankOf_eq hi
  have hval : rankVal G i = v := by
    unfold rankVal
    rw [dif_pos ⟨v, hv, hr⟩]
    obtain ⟨hw, hw2⟩ :=
      Classical.choose_spec (⟨v, hv, hr⟩ : ∃ w ∈ G, rankOf G w = i)
    exact eq_of_rankOf_eq hw hv (by rw [hw2, hr])
  rw [hval]
  exact ⟨hv, hr⟩

/-! ## Ranks respect the three strips -/

theorem disjoint_left_middle {L M : Finset ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) : Disjoint L M := by
  apply Finset.disjoint_left.mpr
  intro v hvL hvM
  exact lt_irrefl v (hLM v hvL v hvM)

theorem disjoint_middle_right {M R : Finset ℤ}
    (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z) : Disjoint M R := by
  apply Finset.disjoint_left.mpr
  intro v hvM hvR
  exact lt_irrefl v (hMR v hvM v hvR)

theorem left_lt_right {L M R : Finset ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z)
    (hM : M.Nonempty) : ∀ w ∈ L, ∀ z ∈ R, w < z := by
  intro w hw z hz
  obtain ⟨t, ht⟩ := hM
  exact lt_trans (hLM w hw t ht) (hMR t ht z hz)

theorem disjoint_left_right {L M R : Finset ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z)
    (hM : M.Nonempty) : Disjoint L R := by
  apply Finset.disjoint_left.mpr
  intro v hvL hvR
  exact lt_irrefl v (left_lt_right hLM hMR hM v hvL v hvR)

theorem card_union_three {L M R : Finset ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z)
    (hM : M.Nonempty) :
    (L ∪ M ∪ R).card = L.card + M.card + R.card := by
  have hd1 : Disjoint (L ∪ M) R := by
    rw [Finset.disjoint_union_left]
    exact ⟨disjoint_left_right hLM hMR hM, disjoint_middle_right hMR⟩
  rw [Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint (disjoint_left_middle hLM)]

theorem rankOf_left_lt {L M R : Finset ℤ} {v : ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z)
    (hM : M.Nonempty) (hv : v ∈ L) :
    rankOf (L ∪ M ∪ R) v < L.card := by
  unfold rankOf
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨huG, huv⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp huG with huLM | huR
    · rcases Finset.mem_union.mp huLM with huL | huM
      · exact huL
      · exact absurd huv (not_lt_of_gt (hLM v hv u huM))
    · exact absurd huv (not_lt_of_gt (left_lt_right hLM hMR hM v hv u huR))
  · intro hEq
    have hmem : v ∈ (L ∪ M ∪ R).filter (fun u => u < v) := by
      rw [hEq]
      exact hv
    exact lt_irrefl v (Finset.mem_filter.mp hmem).2

theorem rankOf_middle {L M R : Finset ℤ} {v : ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z)
    (hv : v ∈ M) :
    L.card ≤ rankOf (L ∪ M ∪ R) v ∧
      rankOf (L ∪ M ∪ R) v < L.card + M.card := by
  constructor
  · unfold rankOf
    have hsub : L ⊆ (L ∪ M ∪ R).filter (fun u => u < v) := by
      intro w hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hw), hLM w hw v hv⟩
    exact Finset.card_le_card hsub
  · have hlt : rankOf (L ∪ M ∪ R) v < (L ∪ M).card := by
      unfold rankOf
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨huG, huv⟩ := Finset.mem_filter.mp hu
        rcases Finset.mem_union.mp huG with huLM | huR
        · exact huLM
        · exact absurd huv (not_lt_of_gt (hMR v hv u huR))
      · intro hEq
        have hmem : v ∈ (L ∪ M ∪ R).filter (fun u => u < v) := by
          rw [hEq]
          exact Finset.mem_union_right _ hv
        exact lt_irrefl v (Finset.mem_filter.mp hmem).2
    rwa [Finset.card_union_of_disjoint (disjoint_left_middle hLM)] at hlt

theorem rankOf_right {L M R : Finset ℤ} {v : ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z)
    (hM : M.Nonempty) (hv : v ∈ R) :
    L.card + M.card ≤ rankOf (L ∪ M ∪ R) v ∧
      rankOf (L ∪ M ∪ R) v < L.card + M.card + R.card := by
  constructor
  · have hsub : L ∪ M ⊆ (L ∪ M ∪ R).filter (fun u => u < v) := by
      intro u hu
      rcases Finset.mem_union.mp hu with huL | huM
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ hu,
            left_lt_right hLM hMR hM u huL v hv⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ hu, hMR u huM v hv⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint (disjoint_left_middle hLM)] at hle
  · have hlt := rankOf_lt (G := L ∪ M ∪ R)
      (Finset.mem_union_right _ hv)
    rwa [card_union_three hLM hMR hM] at hlt

theorem mem_left_of_rankOf_lt {L M R : Finset ℤ} {v : ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z)
    (hM : M.Nonempty) (hv : v ∈ L ∪ M ∪ R)
    (h : rankOf (L ∪ M ∪ R) v < L.card) : v ∈ L := by
  rcases Finset.mem_union.mp hv with hvLM | hvR
  · rcases Finset.mem_union.mp hvLM with hvL | hvM
    · exact hvL
    · exact absurd h (not_lt_of_ge (rankOf_middle hLM hMR hvM).1)
  · have hge := (rankOf_right hLM hMR hM hvR).1
    omega

theorem mem_middle_of_rankOf {L M R : Finset ℤ} {v : ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z)
    (hM : M.Nonempty) (hv : v ∈ L ∪ M ∪ R)
    (h1 : L.card ≤ rankOf (L ∪ M ∪ R) v)
    (h2 : rankOf (L ∪ M ∪ R) v < L.card + M.card) : v ∈ M := by
  rcases Finset.mem_union.mp hv with hvLM | hvR
  · rcases Finset.mem_union.mp hvLM with hvL | hvM
    · exact absurd (rankOf_left_lt hLM hMR hM hvL) (not_lt_of_ge h1)
    · exact hvM
  · exact absurd h2 (not_lt_of_ge (rankOf_right hLM hMR hM hvR).1)

theorem mem_right_of_rankOf {L M R : Finset ℤ} {v : ℤ}
    (hLM : ∀ w ∈ L, ∀ t ∈ M, w < t) (hMR : ∀ t ∈ M, ∀ z ∈ R, t < z)
    (hM : M.Nonempty) (hv : v ∈ L ∪ M ∪ R)
    (h : L.card + M.card ≤ rankOf (L ∪ M ∪ R) v) : v ∈ R := by
  rcases Finset.mem_union.mp hv with hvLM | hvR
  · rcases Finset.mem_union.mp hvLM with hvL | hvM
    · have hlt := rankOf_left_lt hLM hMR hM hvL
      omega
    · exact absurd (rankOf_middle hLM hMR hvM).2 (not_lt_of_ge h)
  · exact hvR

/-! ## Packet rows of a cut geometry -/

/-- Rank triples of progressions through the middle mark `t`, from
first-cut edges (successor description) and second-cut edges
(predecessor description). -/
def packetRow (ρ : ℤ → ℕ) (E F : Finset Edge) (t : ℤ) : Finset Triple :=
  (E.filter (fun e => e.2 = t)).image (fun e => (ρ e.1, ρ t, ρ (2 * t - e.1))) ∪
    (F.filter (fun e => e.1 = t)).image (fun e => (ρ (2 * t - e.2), ρ t, ρ e.2))

theorem packetRow_of_left_edge {ρ : ℤ → ℕ} {E F : Finset Edge} {w t : ℤ}
    (he : (w, t) ∈ E) :
    (ρ w, ρ t, ρ (2 * t - w)) ∈ packetRow ρ E F t := by
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  exact ⟨(w, t), Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩

theorem packetRow_of_right_edge {ρ : ℤ → ℕ} {E F : Finset Edge} {t z : ℤ}
    (he : (t, z) ∈ F) :
    (ρ (2 * t - z), ρ t, ρ z) ∈ packetRow ρ E F t := by
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨(t, z), Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩

/-- Every packet triple comes from an actual progression `u + v = 2t`
with marks `u < t < v`, crossing the first cut on the left or the
second cut on the right (or both). -/
theorem packetRow_spec {L M R : Finset ℤ} {E' F' : Finset Edge}
    (h : Geometry L M R E' F') {t : ℤ} {p : Triple}
    (hp : p ∈ packetRow (rankOf (L ∪ M ∪ R)) E' F' t) :
    ∃ u v : ℤ, u ∈ L ∪ M ∪ R ∧ v ∈ L ∪ M ∪ R ∧ u < t ∧ t < v ∧
      u + v = 2 * t ∧
      p = (rankOf (L ∪ M ∪ R) u, rankOf (L ∪ M ∪ R) t,
        rankOf (L ∪ M ∪ R) v) ∧
      (u ∈ L ∨ v ∈ R) ∧ (u ∈ L → (u, t) ∈ E') ∧ (v ∈ R → (t, v) ∈ F') := by
  rcases Finset.mem_union.mp hp with hpE | hpF
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpE
    obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
    obtain ⟨hwL, htM⟩ := Finset.mem_product.mp (h.left_sub heE)
    have hwt : e.1 < t := by
      have := h.LM e.1 hwL e.2 htM
      omega
    refine ⟨e.1, 2 * t - e.1, Finset.mem_union_left _ (Finset.mem_union_left _ hwL),
      ?_, hwt, by omega, by ring, ?_, Or.inl hwL, ?_, ?_⟩
    · have hs := h.succ e.1 e.2 heE
      rwa [he2] at hs
    · rfl
    · intro _
      have heq : (e.1, t) = e := Prod.ext rfl he2.symm
      rw [heq]
      exact heE
    · intro hvR
      have hfw := h.forward e.1 e.2 heE (by rw [he2]; exact hvR)
      rwa [he2] at hfw
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpF
    obtain ⟨heF, he1⟩ := Finset.mem_filter.mp he
    obtain ⟨htM, hzR⟩ := Finset.mem_product.mp (h.right_sub heF)
    have htz : t < e.2 := by
      have := h.MR e.1 htM e.2 hzR
      omega
    refine ⟨2 * t - e.2, e.2, ?_,
      Finset.mem_union_right _ hzR, by omega, htz, by ring, ?_,
      Or.inr hzR, ?_, ?_⟩
    · have hpred := h.pred e.1 e.2 heF
      rwa [he1] at hpred
    · rfl
    · intro huL
      have hbw := h.backward e.1 e.2 heF (by rw [he1]; exact huL)
      rwa [he1] at hbw
    · intro _
      have heq : (t, e.2) = e := Prod.ext he1.symm rfl
      rw [heq]
      exact heF

theorem packetRow_fst_inj {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) {t : ℤ} {p q : Triple}
    (hp : p ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t)
    (hq : q ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t)
    (heq : p.1 = q.1) : p = q := by
  obtain ⟨u, v, huG, -, -, -, hsum, rfl, -, -, -⟩ := packetRow_spec h hp
  obtain ⟨u', v', hu'G, -, -, -, hsum', rfl, -, -, -⟩ := packetRow_spec h hq
  have huu : u = u' := eq_of_rankOf_eq huG hu'G heq
  have hvv : v = v' := by omega
  rw [huu, hvv]

theorem packetRow_antichain {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) {t : ℤ} {p q : Triple}
    (hp : p ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t)
    (hq : q ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t)
    (hlt : p.1 < q.1) : q.2.2 < p.2.2 := by
  obtain ⟨u, v, huG, hvG, -, -, hsum, rfl, -, -, -⟩ := packetRow_spec h hp
  obtain ⟨u', v', hu'G, hv'G, -, -, hsum', rfl, -, -, -⟩ := packetRow_spec h hq
  have huu : u < u' := by
    by_contra hcon
    push Not at hcon
    exact absurd hlt (not_lt_of_ge (rankOf_le_rankOf hcon))
  have hvv : v' < v := by omega
  exact rankOf_lt_rankOf hv'G hvv

/-- The left count of a packet row is the first-cut indegree. -/
theorem packetRow_left_card {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hM : M.Nonempty) {t : ℤ} (_ht : t ∈ M) :
    ((packetRow (rankOf (L ∪ M ∪ R)) E F t).filter
        (fun p => p.1 < L.card)).card =
      (E.filter (fun e => e.2 = t)).card := by
  have hEq : (packetRow (rankOf (L ∪ M ∪ R)) E F t).filter
        (fun p => p.1 < L.card) =
      (E.filter (fun e => e.2 = t)).image
        (fun e => (rankOf (L ∪ M ∪ R) e.1, rankOf (L ∪ M ∪ R) t,
          rankOf (L ∪ M ∪ R) (2 * t - e.1))) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpRow, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨u, v, huG, -, -, -, hsum, rfl, -, huE, -⟩ :=
        packetRow_spec h hpRow
      have huL : u ∈ L :=
        mem_left_of_rankOf_lt h.LM h.MR hM huG hp1
      apply Finset.mem_image.mpr
      refine ⟨(u, t), Finset.mem_filter.mpr ⟨huE huL, rfl⟩, ?_⟩
      have hvv : v = 2 * t - u := by omega
      rw [hvv]
    · intro hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨hwL, -⟩ := Finset.mem_product.mp (h.left_sub heE)
      apply Finset.mem_filter.mpr
      constructor
      · have heq : (e.1, t) = e := Prod.ext rfl he2.symm
        exact packetRow_of_left_edge (heq ▸ heE)
      · exact rankOf_left_lt h.LM h.MR hM hwL
  rw [hEq, Finset.card_image_of_injOn]
  intro e he e' he' heq
  obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
  obtain ⟨heE', he2'⟩ := Finset.mem_filter.mp he'
  obtain ⟨hwL, -⟩ := Finset.mem_product.mp (h.left_sub heE)
  obtain ⟨hwL', -⟩ := Finset.mem_product.mp (h.left_sub heE')
  have h1 : rankOf (L ∪ M ∪ R) e.1 = rankOf (L ∪ M ∪ R) e'.1 :=
    congrArg Prod.fst heq
  have hfst : e.1 = e'.1 :=
    eq_of_rankOf_eq
      (Finset.mem_union_left _ (Finset.mem_union_left _ hwL))
      (Finset.mem_union_left _ (Finset.mem_union_left _ hwL')) h1
  exact Prod.ext hfst (by rw [he2, he2'])

/-- The right count of a packet row is the second-cut outdegree. -/
theorem packetRow_right_card {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hM : M.Nonempty) {t : ℤ} (_ht : t ∈ M) :
    ((packetRow (rankOf (L ∪ M ∪ R)) E F t).filter
        (fun p => L.card + M.card ≤ p.2.2)).card =
      (F.filter (fun e => e.1 = t)).card := by
  have hEq : (packetRow (rankOf (L ∪ M ∪ R)) E F t).filter
        (fun p => L.card + M.card ≤ p.2.2) =
      (F.filter (fun e => e.1 = t)).image
        (fun e => (rankOf (L ∪ M ∪ R) (2 * t - e.2), rankOf (L ∪ M ∪ R) t,
          rankOf (L ∪ M ∪ R) e.2)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpRow, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨u, v, -, hvG, -, -, hsum, rfl, -, -, hvF⟩ :=
        packetRow_spec h hpRow
      have hvR : v ∈ R :=
        mem_right_of_rankOf h.LM h.MR hM hvG hp2
      apply Finset.mem_image.mpr
      refine ⟨(t, v), Finset.mem_filter.mpr ⟨hvF hvR, rfl⟩, ?_⟩
      have huu : u = 2 * t - v := by omega
      rw [huu]
    · intro hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heF, he1⟩ := Finset.mem_filter.mp he
      obtain ⟨-, hzR⟩ := Finset.mem_product.mp (h.right_sub heF)
      apply Finset.mem_filter.mpr
      constructor
      · have heq : (t, e.2) = e := Prod.ext he1.symm rfl
        exact packetRow_of_right_edge (heq ▸ heF)
      · exact (rankOf_right h.LM h.MR hM hzR).1
  rw [hEq, Finset.card_image_of_injOn]
  intro e he e' he' heq
  obtain ⟨heF, he1⟩ := Finset.mem_filter.mp he
  obtain ⟨heF', he1'⟩ := Finset.mem_filter.mp he'
  obtain ⟨-, hzR⟩ := Finset.mem_product.mp (h.right_sub heF)
  obtain ⟨-, hzR'⟩ := Finset.mem_product.mp (h.right_sub heF')
  have h2 : rankOf (L ∪ M ∪ R) e.2 = rankOf (L ∪ M ∪ R) e'.2 :=
    congrArg (fun p : Triple => p.2.2) heq
  have hsnd : e.2 = e'.2 :=
    eq_of_rankOf_eq (Finset.mem_union_right _ hzR)
      (Finset.mem_union_right _ hzR') h2
  exact Prod.ext (by rw [he1, he1']) hsnd

/-- Profile-independent translation: every middle mark of an actual cut
geometry produces a sorted antichain packet row whose left and right
counts are the two cut degrees.  Reusable on every fourteen-label
profile, not only `(5,3,5)`. -/
theorem packet_translation {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hM : M.Nonempty) {t : ℤ} (ht : t ∈ M) :
    ∃ A : List Triple,
      (∀ p, p ∈ A ↔ p ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t) ∧
      A.Pairwise (fun a b => a.1 < b.1 ∧ b.2.2 < a.2.2) ∧
      (∀ p ∈ A, ∃ u v : ℤ, u ∈ L ∪ M ∪ R ∧ v ∈ L ∪ M ∪ R ∧ u < t ∧
        t < v ∧ u + v = 2 * t ∧
        p = (rankOf (L ∪ M ∪ R) u, rankOf (L ∪ M ∪ R) t,
          rankOf (L ∪ M ∪ R) v) ∧
        (u ∈ L ∨ v ∈ R) ∧ (u ∈ L → (u, t) ∈ E) ∧ (v ∈ R → (t, v) ∈ F)) ∧
      (A.filter (fun p => decide (p.1 < L.card))).length =
        (E.filter (fun e => e.2 = t)).card ∧
      (A.filter (fun p => decide (L.card + M.card ≤ p.2.2))).length =
        (F.filter (fun e => e.1 = t)).card := by
  obtain ⟨A, hAmem, hApair⟩ :=
    exists_sorted_list (fun p : Triple => p.1)
      (packetRow (rankOf (L ∪ M ∪ R)) E F t)
      (fun p hp q hq heq => packetRow_fst_inj h hp hq heq)
  refine ⟨A, hAmem, ?_, ?_, ?_, ?_⟩
  · apply List.Pairwise.imp_of_mem _ hApair
    intro a b ha hb hab
    exact ⟨hab, packetRow_antichain h ((hAmem a).mp ha) ((hAmem b).mp hb) hab⟩
  · intro p hp
    exact packetRow_spec h ((hAmem p).mp hp)
  · have hnodup := nodup_of_pairwise_key_lt hApair
    rw [filter_length_eq_card hnodup hAmem]
    simp only [decide_eq_true_eq]
    exact packetRow_left_card h hM ht
  · have hnodup := nodup_of_pairwise_key_lt hApair
    rw [filter_length_eq_card hnodup hAmem]
    simp only [decide_eq_true_eq]
    exact packetRow_right_card h hM ht

/-- Rows of increasing middles are compatible: no triple of the lower
row dominates a triple of the upper row in both coordinates. -/
theorem packet_compatible {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) {t₁ t₂ : ℤ} (hlt : t₁ < t₂)
    {A B : List Triple}
    (hA : ∀ p, p ∈ A ↔ p ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t₁)
    (hB : ∀ p, p ∈ B ↔ p ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t₂) :
    ∀ p ∈ A, ∀ q ∈ B, p.1 < q.1 ∨ p.2.2 < q.2.2 := by
  intro p hp q hq
  obtain ⟨u, v, huG, hvG, -, -, hsum, rfl, -, -, -⟩ :=
    packetRow_spec h ((hA p).mp hp)
  obtain ⟨u', v', hu'G, hv'G, -, -, hsum', rfl, -, -, -⟩ :=
    packetRow_spec h ((hB q).mp hq)
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have huu : u' ≤ u := le_of_rankOf_le hu'G huG h1
  have hvv : v' ≤ v := le_of_rankOf_le hv'G hvG h2
  omega

theorem indeg_le {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (t : ℤ) :
    (E.filter (fun e => e.2 = t)).card ≤ L.card := by
  apply Finset.card_le_card_of_injOn (fun e => e.1)
  · intro e he
    obtain ⟨heE, -⟩ := Finset.mem_filter.mp he
    exact (Finset.mem_product.mp (h.left_sub heE)).1
  · intro e he e' he' heq
    obtain ⟨-, he2⟩ := Finset.mem_filter.mp he
    obtain ⟨-, he2'⟩ := Finset.mem_filter.mp he'
    exact Prod.ext heq (by rw [he2, he2'])

theorem outdeg_le {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (t : ℤ) :
    (F.filter (fun e => e.1 = t)).card ≤ R.card := by
  apply Finset.card_le_card_of_injOn (fun e => e.2)
  · intro e he
    obtain ⟨heF, -⟩ := Finset.mem_filter.mp he
    exact (Finset.mem_product.mp (h.right_sub heF)).2
  · intro e he e' he' heq
    obtain ⟨-, he1⟩ := Finset.mem_filter.mp he
    obtain ⟨-, he1'⟩ := Finset.mem_filter.mp he'
    exact Prod.ext (by rw [he1, he1']) heq

open scoped BigOperators in
theorem indeg_sum {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) :
    ∑ t ∈ M, (E.filter (fun e => e.2 = t)).card = E.card := by
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro e he
  exact (Finset.mem_product.mp (h.left_sub he)).2

open scoped BigOperators in
theorem outdeg_sum {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) :
    ∑ t ∈ M, (F.filter (fun e => e.1 = t)).card = F.card := by
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro e he
  exact (Finset.mem_product.mp (h.right_sub he)).1

/-- Packet triples satisfy the progression equation in rank values. -/
theorem packet_ap {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) {t : ℤ} (htG : t ∈ L ∪ M ∪ R)
    {A : List Triple}
    (hA : ∀ p, p ∈ A ↔ p ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t) :
    ∀ p ∈ A, rankVal (L ∪ M ∪ R) p.1 + rankVal (L ∪ M ∪ R) p.2.2 =
      2 * rankVal (L ∪ M ∪ R) p.2.1 := by
  intro p hp
  obtain ⟨u, v, huG, hvG, -, -, hsum, rfl, -, -, -⟩ :=
    packetRow_spec h ((hA p).mp hp)
  show rankVal (L ∪ M ∪ R) (rankOf (L ∪ M ∪ R) u) +
      rankVal (L ∪ M ∪ R) (rankOf (L ∪ M ∪ R) v) =
    2 * rankVal (L ∪ M ∪ R) (rankOf (L ∪ M ∪ R) t)
  rw [rankVal_rankOf huG, rankVal_rankOf hvG, rankVal_rankOf htG]
  exact hsum

/-- Left packet triples have distinct gaps, by first-cut gap uniqueness. -/
theorem packet_left_gap_inj {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hM : M.Nonempty)
    {t₁ t₂ : ℤ} {A B : List Triple}
    (hA : ∀ p, p ∈ A ↔ p ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t₁)
    (hB : ∀ p, p ∈ B ↔ p ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t₂)
    {p q : Triple} (hp : p ∈ A) (hq : q ∈ B)
    (hp1 : p.1 < L.card) (hq1 : q.1 < L.card)
    (hgap : rankVal (L ∪ M ∪ R) p.2.1 - rankVal (L ∪ M ∪ R) p.1 =
      rankVal (L ∪ M ∪ R) q.2.1 - rankVal (L ∪ M ∪ R) q.1) :
    p.1 = q.1 ∧ p.2.1 = q.2.1 := by
  obtain ⟨u, v, huG, -, -, -, -, rfl, -, huE, -⟩ :=
    packetRow_spec h ((hA p).mp hp)
  obtain ⟨u', v', hu'G, -, -, -, -, rfl, -, huE', -⟩ :=
    packetRow_spec h ((hB q).mp hq)
  have huL : u ∈ L := mem_left_of_rankOf_lt h.LM h.MR hM huG hp1
  have huL' : u' ∈ L := mem_left_of_rankOf_lt h.LM h.MR hM hu'G hq1
  have ht₁G : t₁ ∈ L ∪ M ∪ R := by
    obtain ⟨-, ht₁M⟩ := Finset.mem_product.mp (h.left_sub (huE huL))
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ht₁M)
  have ht₂G : t₂ ∈ L ∪ M ∪ R := by
    obtain ⟨-, ht₂M⟩ := Finset.mem_product.mp (h.left_sub (huE' huL'))
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ht₂M)
  have hgap' : t₁ - u = t₂ - u' := by
    have h2 : rankVal (L ∪ M ∪ R) (rankOf (L ∪ M ∪ R) t₁) -
          rankVal (L ∪ M ∪ R) (rankOf (L ∪ M ∪ R) u) =
        rankVal (L ∪ M ∪ R) (rankOf (L ∪ M ∪ R) t₂) -
          rankVal (L ∪ M ∪ R) (rankOf (L ∪ M ∪ R) u') := hgap
    rw [rankVal_rankOf ht₁G, rankVal_rankOf huG,
      rankVal_rankOf ht₂G, rankVal_rankOf hu'G] at h2
    exact h2
  have hpair : (u, t₁) = (u', t₂) :=
    h.gap_left (u, t₁) (huE huL) (u', t₂) (huE' huL') hgap'
  have huu : u = u' := congrArg Prod.fst hpair
  have htt : t₁ = t₂ := congrArg Prod.snd hpair
  show rankOf (L ∪ M ∪ R) u = rankOf (L ∪ M ∪ R) u' ∧
    rankOf (L ∪ M ∪ R) t₁ = rankOf (L ∪ M ∪ R) t₂
  exact ⟨by rw [huu], by rw [htt]⟩

/-! ## Membership in the finite `(5,3,5)` packet enumeration -/

/-- A sorted antichain row with the packet bounds is one of the rows
enumerated by `genRow`.  This is the bridge from actual geometry to the
finite search: no row shape is assumed beyond what the translation
produces. -/
theorem mem_genRow {t : ℕ} :
    ∀ {L : List ℕ} {cap : ℕ} {P : List Triple},
      L.Pairwise (· < ·) →
      P.Pairwise (fun a b => a.1 < b.1 ∧ b.2.2 < a.2.2) →
      (∀ p ∈ P, p.2.1 = t ∧ p.1 ∈ L ∧ t < p.2.2 ∧ p.2.2 < cap ∧
        (p.1 < 5 ∨ 8 ≤ p.2.2)) →
      P ∈ genRow t L cap := by
  intro L
  induction L with
  | nil =>
      intro cap P _ _ hP
      cases P with
      | nil =>
          simp only [genRow]
          exact List.mem_singleton_self []
      | cons p P =>
          have hmem := (hP p (List.mem_cons.mpr (Or.inl rfl))).2.1
          simp at hmem
  | cons i L ih =>
      intro cap P hL hPpair hP
      rw [List.pairwise_cons] at hL
      obtain ⟨hiL, hL'⟩ := hL
      cases P with
      | nil =>
          have hmem : ([] : List Triple) ∈ genRow t L cap :=
            ih hL' (by simp) (by simp)
          simp only [genRow]
          exact List.mem_append_left _ hmem
      | cons p P =>
          obtain ⟨hp21, hp1mem, hpt, hpcap, hpstrip⟩ :=
            hP p (List.mem_cons.mpr (Or.inl rfl))
          by_cases hpi : p.1 = i
          · have hP'mem : P ∈ genRow t L p.2.2 := by
              apply ih hL' (List.pairwise_cons.mp hPpair).2
              intro q hq
              obtain ⟨hq21, hq1mem, hqt, -, hqstrip⟩ :=
                hP q (List.mem_cons_of_mem p hq)
              have hlt := (List.pairwise_cons.mp hPpair).1 q hq
              refine ⟨hq21, ?_, hqt, hlt.2, hqstrip⟩
              cases List.mem_cons.mp hq1mem with
              | inl heq => omega
              | inr hmem => exact hmem
            simp only [genRow]
            apply List.mem_append_right
            apply List.mem_flatMap.mpr
            refine ⟨p.2.2, ?_, ?_⟩
            · apply List.mem_filter.mpr
              refine ⟨List.mem_range.mpr hpcap, ?_⟩
              rw [decide_eq_true_eq]
              refine ⟨hpt, ?_⟩
              rcases hpstrip with hlt | hge
              · exact Or.inl (by omega)
              · exact Or.inr hge
            · apply List.mem_map.mpr
              refine ⟨P, hP'mem, ?_⟩
              obtain ⟨a, b, c⟩ := p
              dsimp only at hpi hp21 ⊢
              rw [← hpi, ← hp21]
          · have hp1L : p.1 ∈ L := by
              cases List.mem_cons.mp hp1mem with
              | inl heq => exact absurd heq hpi
              | inr hmem => exact hmem
            have hip : i < p.1 := hiL p.1 hp1L
            have hmem : p :: P ∈ genRow t L cap := by
              apply ih hL' hPpair
              intro q hq
              obtain ⟨hq21, hq1mem, hqt, hqcap, hqstrip⟩ := hP q hq
              refine ⟨hq21, ?_, hqt, hqcap, hqstrip⟩
              cases List.mem_cons.mp hq1mem with
              | inl heq =>
                  exfalso
                  cases List.mem_cons.mp hq with
                  | inl hqp => exact hpi (by rw [← hqp]; exact heq)
                  | inr hqP =>
                      have hlt := (List.pairwise_cons.mp hPpair).1 q hqP
                      omega
              | inr hmem => exact hmem
            simp only [genRow]
            exact List.mem_append_left _ hmem

/-! ## The actual `(5,3,5)` profile produces the impossible packet -/

/-- No cut geometry of profile `(5,3,5)` has fourteen edges on both
cuts: its three packet rows would be an accepted dense packet, which
`dense_packet_false` excludes. -/
theorem geometry_535_false {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F)
    (hL : L.card = 5) (hM : M.card = 3) (hR : R.card = 5)
    (hE : E.card = 14) (hF : F.card = 14) : False := by
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hcardG : (L ∪ M ∪ R).card = 13 := by
    rw [card_union_three h.LM h.MR hMne, hL, hM, hR]
  -- The three middle marks, by rank.
  have middle_of_rank : ∀ i : ℕ, i = 5 ∨ i = 6 ∨ i = 7 →
      ∃ t ∈ M, rankOf (L ∪ M ∪ R) t = i := by
    intro i hi
    have hi13 : i < (L ∪ M ∪ R).card := by omega
    obtain ⟨hvalG, hvalρ⟩ := rankVal_spec hi13
    refine ⟨rankVal (L ∪ M ∪ R) i, ?_, hvalρ⟩
    apply mem_middle_of_rankOf h.LM h.MR hMne hvalG <;> omega
  obtain ⟨t5, ht5M, ht5ρ⟩ := middle_of_rank 5 (Or.inl rfl)
  obtain ⟨t6, ht6M, ht6ρ⟩ := middle_of_rank 6 (Or.inr (Or.inl rfl))
  obtain ⟨t7, ht7M, ht7ρ⟩ := middle_of_rank 7 (Or.inr (Or.inr rfl))
  have ht5G : t5 ∈ L ∪ M ∪ R :=
    Finset.mem_union_left _ (Finset.mem_union_right _ ht5M)
  have ht6G : t6 ∈ L ∪ M ∪ R :=
    Finset.mem_union_left _ (Finset.mem_union_right _ ht6M)
  have ht7G : t7 ∈ L ∪ M ∪ R :=
    Finset.mem_union_left _ (Finset.mem_union_right _ ht7M)
  have ht56 : t5 ≠ t6 := by
    intro heq
    rw [heq, ht6ρ] at ht5ρ
    omega
  have ht57 : t5 ≠ t7 := by
    intro heq
    rw [heq, ht7ρ] at ht5ρ
    omega
  have ht67 : t6 ≠ t7 := by
    intro heq
    rw [heq, ht7ρ] at ht6ρ
    omega
  have ht5lt6 : t5 < t6 := by
    by_contra hcon
    push Not at hcon
    have hle : rankOf (L ∪ M ∪ R) t6 ≤ rankOf (L ∪ M ∪ R) t5 :=
      rankOf_le_rankOf hcon
    omega
  have ht5lt7 : t5 < t7 := by
    by_contra hcon
    push Not at hcon
    have hle : rankOf (L ∪ M ∪ R) t7 ≤ rankOf (L ∪ M ∪ R) t5 :=
      rankOf_le_rankOf hcon
    omega
  have ht6lt7 : t6 < t7 := by
    by_contra hcon
    push Not at hcon
    have hle : rankOf (L ∪ M ∪ R) t7 ≤ rankOf (L ∪ M ∪ R) t6 :=
      rankOf_le_rankOf hcon
    omega
  have hMeq : M = {t5, t6, t7} := by
    ext v
    constructor
    · intro hv
      have hρ := rankOf_middle h.LM h.MR hv
      rw [hL, hM] at hρ
      have hvG : v ∈ L ∪ M ∪ R :=
        Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      have hcases : rankOf (L ∪ M ∪ R) v = 5 ∨
          rankOf (L ∪ M ∪ R) v = 6 ∨ rankOf (L ∪ M ∪ R) v = 7 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with hρv | hρv | hρv
      · exact Or.inl (eq_of_rankOf_eq hvG ht5G (by rw [hρv, ht5ρ]))
      · exact Or.inr (Or.inl (eq_of_rankOf_eq hvG ht6G (by rw [hρv, ht6ρ])))
      · exact Or.inr (Or.inr (eq_of_rankOf_eq hvG ht7G (by rw [hρv, ht7ρ])))
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ht5M
      · exact ht6M
      · exact ht7M
  -- Degree totals: each middle has indegree and outdegree between 4 and 5.
  have hsumE : (E.filter (fun e => e.2 = t5)).card +
        (E.filter (fun e => e.2 = t6)).card +
        (E.filter (fun e => e.2 = t7)).card = 14 := by
    have hsum := indeg_sum h
    rw [hMeq, hE, Finset.sum_insert (by simp [ht56, ht57]),
      Finset.sum_insert (by simp [ht67]), Finset.sum_singleton] at hsum
    omega
  have hsumF : (F.filter (fun e => e.1 = t5)).card +
        (F.filter (fun e => e.1 = t6)).card +
        (F.filter (fun e => e.1 = t7)).card = 14 := by
    have hsum := outdeg_sum h
    rw [hMeq, hF, Finset.sum_insert (by simp [ht56, ht57]),
      Finset.sum_insert (by simp [ht67]), Finset.sum_singleton] at hsum
    omega
  have hi5 : (E.filter (fun e => e.2 = t5)).card ≤ 5 := by
    have := indeg_le h t5
    omega
  have hi6 : (E.filter (fun e => e.2 = t6)).card ≤ 5 := by
    have := indeg_le h t6
    omega
  have hi7 : (E.filter (fun e => e.2 = t7)).card ≤ 5 := by
    have := indeg_le h t7
    omega
  have ho5 : (F.filter (fun e => e.1 = t5)).card ≤ 5 := by
    have := outdeg_le h t5
    omega
  have ho6 : (F.filter (fun e => e.1 = t6)).card ≤ 5 := by
    have := outdeg_le h t6
    omega
  have ho7 : (F.filter (fun e => e.1 = t7)).card ≤ 5 := by
    have := outdeg_le h t7
    omega
  -- Packet rows of the three middles.
  obtain ⟨A, hAmem, hApair, -, hAleft, hAright⟩ :=
    packet_translation h hMne ht5M
  obtain ⟨B, hBmem, hBpair, -, hBleft, hBright⟩ :=
    packet_translation h hMne ht6M
  obtain ⟨C, hCmem, hCpair, -, hCleft, hCright⟩ :=
    packet_translation h hMne ht7M
  -- Each row is an enumerated packet row.
  have row_mem_choices : ∀ (t : ℤ) (n : ℕ) (A : List Triple),
      t ∈ M → rankOf (L ∪ M ∪ R) t = n → n = 5 ∨ n = 6 ∨ n = 7 →
      (∀ p, p ∈ A ↔ p ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t) →
      A.Pairwise (fun a b => a.1 < b.1 ∧ b.2.2 < a.2.2) →
      (A.filter (fun p => decide (p.1 < L.card))).length =
        (E.filter (fun e => e.2 = t)).card →
      (A.filter (fun p => decide (L.card + M.card ≤ p.2.2))).length =
        (F.filter (fun e => e.1 = t)).card →
      4 ≤ (E.filter (fun e => e.2 = t)).card →
      (E.filter (fun e => e.2 = t)).card ≤ 5 →
      4 ≤ (F.filter (fun e => e.1 = t)).card →
      (F.filter (fun e => e.1 = t)).card ≤ 5 →
      A ∈ choices n := by
    intro t n A htM htρ hn hAmem hApair hleft hright hi1 hi2 ho1 ho2
    have htG : t ∈ L ∪ M ∪ R :=
      Finset.mem_union_left _ (Finset.mem_union_right _ htM)
    have hleft' : leftCount A = (E.filter (fun e => e.2 = t)).card := by
      rw [hL] at hleft
      exact hleft
    have hright' : rightCount A = (F.filter (fun e => e.1 = t)).card := by
      have h8 : L.card + M.card = 8 := by omega
      rw [h8] at hright
      exact hright
    have hgen : A ∈ genRow n (List.range n) 13 := by
      apply mem_genRow _ hApair
      · intro p hp
        obtain ⟨u, v, huG, hvG, hut, htv, -, rfl, hstrip, -, -⟩ :=
          packetRow_spec h ((hAmem p).mp hp)
        refine ⟨htρ, List.mem_range.mpr ?_, ?_, ?_, ?_⟩
        · have hlt := rankOf_lt_rankOf huG hut
          omega
        · have hlt := rankOf_lt_rankOf htG htv
          show n < rankOf (L ∪ M ∪ R) v
          omega
        · have hlt := rankOf_lt hvG
          show rankOf (L ∪ M ∪ R) v < 13
          omega
        · rcases hstrip with huL | hvR
          · exact Or.inl (by
              have hlt := rankOf_left_lt h.LM h.MR hMne huL
              omega)
          · exact Or.inr (by
              have hge := (rankOf_right h.LM h.MR hMne hvR).1
              show 8 ≤ rankOf (L ∪ M ∪ R) v
              omega)
      · rcases hn with hn | hn | hn <;> rw [hn] <;> decide
    simp only [choices, List.mem_filter, decide_eq_true_eq]
    exact ⟨hgen, by omega, by omega, by omega, by omega⟩
  have hAchoice : A ∈ choices 5 :=
    row_mem_choices t5 5 A ht5M ht5ρ (Or.inl rfl) hAmem hApair
      hAleft hAright (by omega) hi5 (by omega) ho5
  have hBchoice : B ∈ choices 6 :=
    row_mem_choices t6 6 B ht6M ht6ρ (Or.inr (Or.inl rfl)) hBmem hBpair
      hBleft hBright (by omega) hi6 (by omega) ho6
  have hCchoice : C ∈ choices 7 :=
    row_mem_choices t7 7 C ht7M ht7ρ (Or.inr (Or.inr rfl)) hCmem hCpair
      hCleft hCright (by omega) hi7 (by omega) ho7
  -- Compatibility and totals.
  have hcompatAB : compatible A B = true := by
    simp only [compatible, List.all_eq_true, decide_eq_true_eq]
    exact packet_compatible h ht5lt6 hAmem hBmem
  have hcompatAC : compatible A C = true := by
    simp only [compatible, List.all_eq_true, decide_eq_true_eq]
    exact packet_compatible h ht5lt7 hAmem hCmem
  have hcompatBC : compatible B C = true := by
    simp only [compatible, List.all_eq_true, decide_eq_true_eq]
    exact packet_compatible h ht6lt7 hBmem hCmem
  have hleftA : leftCount A = (E.filter (fun e => e.2 = t5)).card := by
    rw [hL] at hAleft
    exact hAleft
  have hleftB : leftCount B = (E.filter (fun e => e.2 = t6)).card := by
    rw [hL] at hBleft
    exact hBleft
  have hleftC : leftCount C = (E.filter (fun e => e.2 = t7)).card := by
    rw [hL] at hCleft
    exact hCleft
  have hrightA : rightCount A = (F.filter (fun e => e.1 = t5)).card := by
    have h8 : L.card + M.card = 8 := by omega
    rw [h8] at hAright
    exact hAright
  have hrightB : rightCount B = (F.filter (fun e => e.1 = t6)).card := by
    have h8 : L.card + M.card = 8 := by omega
    rw [h8] at hBright
    exact hBright
  have hrightC : rightCount C = (F.filter (fun e => e.1 = t7)).card := by
    have h8 : L.card + M.card = 8 := by omega
    rw [h8] at hCright
    exact hCright
  have hacc : accepted A B C = true := by
    simp only [accepted, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨by omega, by omega⟩, hcompatAB⟩, hcompatAC⟩, hcompatBC⟩
  -- Progression equation and gap distinctness in rank values.
  have hap : ∀ p ∈ A ++ B ++ C,
      rankVal (L ∪ M ∪ R) p.1 + rankVal (L ∪ M ∪ R) p.2.2 =
        2 * rankVal (L ∪ M ∪ R) p.2.1 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact packet_ap h ht5G hAmem p hp
      · exact packet_ap h ht6G hBmem p hp
    · exact packet_ap h ht7G hCmem p hp
  have hinj : ∀ p ∈ A ++ B ++ C, ∀ q ∈ A ++ B ++ C,
      p.1 < 5 → q.1 < 5 →
      rankVal (L ∪ M ∪ R) p.2.1 - rankVal (L ∪ M ∪ R) p.1 =
        rankVal (L ∪ M ∪ R) q.2.1 - rankVal (L ∪ M ∪ R) q.1 →
      (p.1, p.2.1) = (q.1, q.2.1) := by
    intro p hp q hq hp1 hq1 hgap
    have key : ∀ (t₁ t₂ : ℤ) (X Y : List Triple),
        (∀ r, r ∈ X ↔ r ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t₁) →
        (∀ r, r ∈ Y ↔ r ∈ packetRow (rankOf (L ∪ M ∪ R)) E F t₂) →
        p ∈ X → q ∈ Y → (p.1, p.2.1) = (q.1, q.2.1) := by
      intro t₁ t₂ X Y hX hY hpX hqY
      obtain ⟨h1, h2⟩ :=
        packet_left_gap_inj h hMne hX hY hpX hqY
          (by omega) (by omega) hgap
      exact Prod.ext h1 h2
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_append.mp hq with hq | hq
          · exact key t5 t5 A A hAmem hAmem hp hq
          · exact key t5 t6 A B hAmem hBmem hp hq
        · exact key t5 t7 A C hAmem hCmem hp hq
      · rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_append.mp hq with hq | hq
          · exact key t6 t5 B A hBmem hAmem hp hq
          · exact key t6 t6 B B hBmem hBmem hp hq
        · exact key t6 t7 B C hBmem hCmem hp hq
    · rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact key t7 t5 C A hCmem hAmem hp hq
        · exact key t7 t6 C B hCmem hBmem hp hq
      · exact key t7 t7 C C hCmem hCmem hp hq
  exact dense_packet_false (rankVal (L ∪ M ∪ R)) A B C
    hAchoice hBchoice hCchoice hacc hap hinj

/-- The eight regular fourteen-label profiles remaining after the
`(5,3,5)` packet closure. -/
def Profile14Eight (l m r : ℕ) : Prop :=
  (l = 3 ∧ m = 5 ∧ r = 5) ∨ (l = 3 ∧ m = 6 ∧ r = 4) ∨
  (l = 3 ∧ m = 7 ∧ r = 3) ∨ (l = 4 ∧ m = 4 ∧ r = 5) ∨
  (l = 4 ∧ m = 5 ∧ r = 4) ∨ (l = 4 ∧ m = 6 ∧ r = 3) ∨
  (l = 5 ∧ m = 4 ∧ r = 4) ∨ (l = 5 ∧ m = 5 ∧ r = 3)

/-- An actual regular fourteen-label / thirteen-mark open-`3N` window
has one of eight profiles; `(5,3,5)` is now excluded by producing the
impossible rank packet from the window itself.  This does not prove
`f₃(14)`: eight profiles remain. -/
theorem regular_profile14Eight_of_window {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0 < N) (hS : S.card = 14) (hG : G.card = 13)
    (hreg : ∀ a ∈ S, a < N ∨ ¬ N ∣ k) :
    Profile14Eight (Lcut G k N).card (Mcut G k N).card (Rcut G k N).card := by
  have hprof := regular_profile14_of_window h hN hS hG hreg
  unfold Profile14 at hprof
  unfold Profile14Eight
  rcases hprof with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exfalso
    obtain ⟨hl, hm, hr⟩ := h7
    exact geometry_535_false (actual_geometry h hN hreg) hl hm hr
      ((cut_card h hN hreg (k + N) (Or.inl rfl)).trans hS)
      ((cut_card h hN hreg (k + 2 * N) (Or.inr rfl)).trans hS)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h9))))))

#print axioms packet_translation
#print axioms packet_compatible
#print axioms packet_ap
#print axioms packet_left_gap_inj
#print axioms mem_genRow
#print axioms geometry_535_false
#print axioms regular_profile14Eight_of_window

end Erdos650Twelve.Thirteen

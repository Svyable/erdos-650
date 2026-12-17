import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Crossing the seams of an open-three-band matching window

A consecutive pair across a seam determines its label by subtraction. Removing
the single aligned max-label exception from the domain, but not its marks from
the codomain, gives four capacity inequalities. The forty ruled-out rows are
from the checked-in `research/f3-sixteen-sweep/jobs.txt` inventory.

This is a standalone result on actual owned marks in natural-endpoint windows,
checked with Lean/Mathlib 4.33.1. It neither imports solver output nor proves
coverage of the surviving rows, matching existence, or a new exact f₃ value.
-/
namespace Erdos650CutCapacity

/-- The owned marks strictly inside the window, before any label is dropped. -/
noncomputable def marks (A : Finset ℕ) (x N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo x (x + 3 * N)).filter fun z => ∃ d ∈ A, d ∣ z

/-- The only label whose consecutive pair can touch the far ends of either cut. -/
def regular (A : Finset ℕ) (x N : ℕ) : Finset ℕ :=
  A.filter fun d => ¬ (d = N ∧ N ∣ x)

/-- Owned marks in a strict band; closed sides are obtained by adding a seam. -/
noncomputable def band (A : Finset ℕ) (x N lo hi : ℕ) : Finset ℕ :=
  (marks A x N).filter fun z => lo < z ∧ z < hi

private theorem mem_marks {A : Finset ℕ} {x N z d : ℕ} (hd : d ∈ A)
    (hdiv : d ∣ z) (hlo : x < z) (hhi : z < x + 3 * N) :
    z ∈ marks A x N := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, hhi⟩, d, hd, hdiv⟩

private def crossing (t d : ℕ) : ℕ × ℕ :=
  (d * (t / d), d * (t / d) + d)

private theorem gap (t d : ℕ) : (crossing t d).2 - (crossing t d).1 = d := by
  simp [crossing]

private theorem cut_mem {A : Finset ℕ} {x N c d : ℕ} (hc : c = x + N ∨ c = x + 2*N)
    (hA : ∀ j ∈ A, 0 < j ∧ j ≤ N) (hd : d ∈ regular A x N) (s : Bool) :
    let p := (crossing (if s then c - 1 else c) d).1
    let q := (crossing (if s then c - 1 else c) d).2
    p ∈ marks A x N ∧ q ∈ marks A x N ∧
      c - N < p ∧ q < c + N ∧
      (if s then p < c ∧ c ≤ q else p ≤ c ∧ c < q) := by
  have hd' := Finset.mem_filter.mp hd
  change d ∈ A ∧ ¬ (d = N ∧ N ∣ x) at hd'
  obtain ⟨dpos, dmax⟩ := hA d hd'.1
  have xpos : N ≤ c := by rcases hc with h | h <;> omega
  have cap : c + N ≤ x + 3*N := by rcases hc with h | h <;> omega
  have lower : x ≤ c - N := by rcases hc with h | h <;> omega
  have nc : ¬ (d = N ∧ d ∣ c) := by
    rintro ⟨rfl, hh⟩
    apply hd'.2
    refine ⟨rfl, ?_⟩
    rcases hc with rfl | rfl
    · exact (Nat.dvd_add_iff_left (dvd_refl d)).mpr hh
    · exact (Nat.dvd_add_iff_left (dvd_mul_left d 2)).mpr hh
  let t := if s then c - 1 else c
  let p := (crossing t d).1
  let q := (crossing t d).2
  change p ∈ marks A x N ∧ q ∈ marks A x N ∧
      c - N < p ∧ q < c + N ∧ _
  have hp : d ∣ p := dvd_mul_right d _
  have hg : q = p + d := rfl
  have hq : d ∣ q := by
    refine ⟨t/d + 1, ?_⟩
    rw [Nat.mul_succ]
    exact hg
  have hm : t % d < d := Nat.mod_lt _ dpos
  have he : t % d + p = t := Nat.mod_add_div t d
  have bounds : c - N < p ∧ q < c + N ∧
      (if s then p < c ∧ c ≤ q else p ≤ c ∧ c < q) := by
    cases s with
    | false =>
      have ht : t = c := rfl
      have hstrict : q < c + N := by
        by_contra! hbad
        have hh : d = N ∧ p = c := by omega
        exact nc ⟨hh.1, hh.2 ▸ hp⟩
      simp only [Bool.false_eq_true, if_false]
      omega
    | true =>
      have ht : t = c - 1 := rfl
      have hstrict : c - N < p := by
        by_contra! hbad
        have hh : d = N ∧ c = p + d := by omega
        exact nc ⟨hh.1, hh.2.symm ▸ hq⟩
      simp only [if_true]
      omega
  exact ⟨mem_marks hd'.1 hp (by omega) (by omega),
    mem_marks hd'.1 hq (by omega) (by omega), bounds⟩

/-- The two seam conventions hold at either cut in the actual finite owned-mark set. -/
theorem card_regular_le_cut_product {A : Finset ℕ} {x N c : ℕ}
    (hc : c = x + N ∨ c = x + 2*N) (hA : ∀ j ∈ A, 0 < j ∧ j ≤ N)
    (s : Bool) :
    (regular A x N).card ≤
      ((marks A x N).filter fun p => c - N < p ∧ (if s then p < c else p ≤ c)).card *
      ((marks A x N).filter fun q => (if s then c ≤ q else c < q) ∧ q < c + N).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (crossing (if s then c - 1 else c)) ?_ ?_
  · intro d hd
    have ⟨hp, hq, hlo, hhi, hs⟩ := cut_mem hc hA hd s
    apply Finset.mem_product.mpr
    cases s <;> simp_all
  · intro a _ b _ h
    simpa only [gap] using congrArg (fun z : ℕ × ℕ => z.2 - z.1) h

/-- Direct first 14-label exclusion: first band has three marks and the
middle band strictly below the upper seam has four. -/
theorem exclude_first_14 {A : Finset ℕ} {x N : ℕ}
    (hA : ∀ j ∈ A, 0 < j ∧ j ≤ N) (halign : ¬ (N ∈ A ∧ N ∣ x))
    (h14 : A.card = 14)
    (h3 : ((marks A x N).filter fun z => x < z ∧ z ≤ x+N).card ≤ 3)
    (h4 : (band A x N (x+N) (x+2*N)).card ≤ 4) : False := by
  have hreg : regular A x N = A := by
    ext d
    simp only [regular, Finset.mem_filter]
    exact ⟨And.left, fun hd => ⟨hd, fun ⟨rfl, hx⟩ => halign ⟨hd,hx⟩⟩⟩
  have h := card_regular_le_cut_product (A := A) (Or.inl (rfl : x+N = x+N)) hA false
  simp only [Bool.false_eq_true, if_false, hreg, Nat.add_sub_cancel] at h
  rw [h14] at h
  rw [show x + N + N = x + 2*N by omega] at h
  exact (by decide : ¬ 14 ≤ 3*4) (h.trans (Nat.mul_le_mul h3 h4))

#print axioms card_regular_le_cut_product
#print axioms exclude_first_14

private def flag (M : Finset ℕ) (t : ℕ) : ℕ := if t ∈ M then 1 else 0

private theorem card_with_seam (M : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (t : ℕ) (ht : ¬ P t) :
    (M.filter fun z => P z ∨ z = t).card = (M.filter P).card + flag M t := by
  by_cases hm : t ∈ M
  · have he : (M.filter fun z => P z ∨ z = t) = insert t (M.filter P) := by
      ext z
      by_cases hz : z = t
      · subst z; simp [hm]
      · simp [hz]
    rw [he, Finset.card_insert_of_notMem]
    · simp [flag, hm]
    · simp [ht]
  · have he : (M.filter fun z => P z ∨ z = t) = M.filter P := by
      ext z
      by_cases hz : z = t
      · subst z; simp [hm]
      · simp [hz]
    simp [he, flag, hm]

private theorem card_conditions (M : Finset ℕ) (a b : ℕ) :
    (M.filter fun z => a < z ∧ z ≤ b).card =
        (M.filter fun z => a < z ∧ z < b).card + flag M b ∨ b ≤ a := by
  by_cases hab : a < b
  · left
    convert card_with_seam M (fun z => a < z ∧ z < b) b (by simp) using 2
    ext z
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    omega
  · exact Or.inr (by omega)

/-- Four cut capacities, using strict band sizes and the two seam flags. -/
theorem four_cut_capacities {A : Finset ℕ} {x N : ℕ} (hN : 0 < N)
    (hA : ∀ j ∈ A, 0 < j ∧ j ≤ N) :
    let L := (band A x N x (x+N)).card
    let M := (band A x N (x+N) (x+2*N)).card
    let R := (band A x N (x+2*N) (x+3*N)).card
    let e := flag (marks A x N) (x+N)
    let f := flag (marks A x N) (x+2*N)
    let q := (regular A x N).card
    q ≤ (L+e)*M ∧ q ≤ L*(M+e) ∧ q ≤ (M+f)*R ∧ q ≤ M*(R+f) := by
  have closedR (a b : ℕ) (hab : a < b) :=
    (card_conditions (marks A x N) a b).resolve_right (by omega : ¬ b ≤ a)
  have closedL (a b : ℕ) (hab : a < b) :
      ((marks A x N).filter fun z => a ≤ z ∧ z < b).card =
        ((marks A x N).filter fun z => a < z ∧ z < b).card +
          flag (marks A x N) a := by
    convert card_with_seam (marks A x N) (fun z => a < z ∧ z < b) a
      (by simp) using 2
    ext z
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    omega
  have h1 := card_regular_le_cut_product (A := A) (Or.inl (rfl : x+N = x+N)) hA false
  have h2 := card_regular_le_cut_product (A := A) (Or.inl (rfl : x+N = x+N)) hA true
  have h3 := card_regular_le_cut_product (A := A) (Or.inr (rfl : x+2*N = x+2*N)) hA false
  have h4 := card_regular_le_cut_product (A := A) (Or.inr (rfl : x+2*N = x+2*N)) hA true
  simp only [Bool.false_eq_true, if_false, if_true, Nat.add_sub_cancel,
    show x + N + N = x + 2*N by omega, show x + 2*N - N = x+N by omega,
    show x + 2*N + N = x + 3*N by omega] at h1 h2 h3 h4
  rw [closedR x (x+N) (by omega)] at h1
  rw [closedL (x+N) (x+2*N) (by omega)] at h2
  rw [closedR (x+N) (x+2*N) (by omega)] at h3
  rw [closedL (x+2*N) (x+3*N) (by omega)] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- Each row stores (labels, left, middle, right, aligned, left seam, right seam),
with the two seam marks counted in the preceding bands. -/
def excludedRows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(14, 3, 5, 5, 0, 0, 1),
   (14, 3, 5, 5, 0, 1, 0),
   (14, 3, 5, 5, 0, 1, 1),
   (14, 3, 6, 4, 0, 1, 1),
   (14, 4, 4, 5, 0, 0, 1),
   (14, 4, 4, 5, 0, 1, 1),
   (14, 5, 3, 5, 0, 0, 1),
   (14, 5, 3, 5, 0, 1, 1),
   (15, 2, 9, 3, 0, 1, 0),
   (15, 2, 9, 3, 0, 1, 1),
   (15, 3, 5, 6, 0, 0, 1),
   (15, 3, 5, 6, 0, 1, 0),
   (15, 3, 5, 6, 0, 1, 1),
   (15, 3, 6, 5, 0, 1, 0),
   (15, 3, 6, 5, 0, 1, 1),
   (15, 3, 7, 4, 0, 1, 1),
   (15, 4, 4, 6, 0, 0, 1),
   (15, 4, 4, 6, 0, 1, 1),
   (15, 5, 3, 6, 0, 0, 1),
   (15, 5, 3, 6, 0, 1, 1),
   (15, 6, 3, 5, 0, 0, 1),
   (15, 6, 3, 5, 0, 1, 1),
   (16, 2, 9, 4, 0, 1, 0),
   (16, 2, 9, 4, 0, 1, 1),
   (16, 2, 10, 3, 0, 1, 0),
   (16, 2, 10, 3, 0, 1, 1),
   (16, 3, 6, 6, 0, 0, 1),
   (16, 3, 6, 6, 0, 1, 0),
   (16, 3, 6, 6, 0, 1, 1),
   (16, 3, 7, 5, 0, 1, 1),
   (16, 4, 4, 7, 0, 0, 1),
   (16, 4, 4, 7, 0, 1, 0),
   (16, 4, 4, 7, 0, 1, 1),
   (16, 4, 5, 6, 0, 1, 1),
   (16, 5, 4, 6, 0, 0, 1),
   (16, 5, 4, 6, 0, 1, 1),
   (16, 6, 3, 6, 0, 0, 1),
   (16, 6, 3, 6, 0, 1, 1),
   (16, 7, 4, 4, 0, 0, 1),
   (16, 7, 4, 4, 0, 1, 1)]

theorem excludedRows_check : excludedRows.all (fun (q,l,m,r,a,e,f) =>
    decide (q-a > min (l*(m-f)) (min ((l-e)*(m+e-f)) (min (m*r) ((m-f)*(r+f)))))) =
      true := by decide

#print axioms four_cut_capacities
#print axioms excludedRows_check


/-- The inventory convention assigns seam marks to the band on the left. -/
noncomputable def profile (A : Finset ℕ) (x N : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let e := flag (marks A x N) (x+N)
  let f := flag (marks A x N) (x+2*N)
  (A.card, (band A x N x (x+N)).card + e, (band A x N (x+N) (x+2*N)).card + f,
    (band A x N (x+2*N) (x+3*N)).card, (if N ∈ A ∧ N ∣ x then 1 else 0), e, f)

/-- The arithmetic proof itself excludes all forty recorded rows. No solver premise. -/
theorem profile_not_excluded {A : Finset ℕ} {x N : ℕ} (hN : 0 < N)
    (hA : ∀ j ∈ A, 0 < j ∧ j ≤ N) : profile A x N ∉ excludedRows := by
  intro hr
  have hb := of_decide_eq_true (List.all_eq_true.mp excludedRows_check _ hr)
  simp only [profile] at hb
  have hg := four_cut_capacities (x := x) hN hA
  let a : ℕ := if N ∈ A ∧ N ∣ x then 1 else 0
  have hcard : (regular A x N).card = A.card - a := by
    by_cases halign : N ∈ A ∧ N ∣ x
    · have he : regular A x N = A.erase N := by
        ext d
        simp [regular, halign.2, eq_comm, and_comm]
      simp [he, a, halign, Finset.card_erase_of_mem halign.1]
    · have he : regular A x N = A := by
        ext d
        simp only [regular, Finset.mem_filter]
        exact ⟨And.left, fun hd => ⟨hd, fun ⟨rfl, hx⟩ => halign ⟨hd, hx⟩⟩⟩
      simp [he, a, halign]
  dsimp only at hg
  rw [hcard] at hg
  change _ < A.card - a at hb
  simp only [Nat.add_sub_cancel, show ∀ u v w : ℕ, u+v+w-v=u+w by omega] at hb
  exact (not_lt_of_ge (le_min hg.1 (le_min hg.2.1 (le_min hg.2.2.1 hg.2.2.2)))) hb

#print axioms profile_not_excluded


theorem excludedRows_count :
    excludedRows.length = 40 ∧
    (excludedRows.filter fun r => r.1 = 14).length = 8 ∧
    (excludedRows.filter fun r => r.1 = 15).length = 14 ∧
    (excludedRows.filter fun r => r.1 = 16).length = 18 := by decide

#print axioms excludedRows_count

end Erdos650CutCapacity

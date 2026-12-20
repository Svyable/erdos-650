import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# The open 3N bound by outside pairs
Upper/lower bound strategy and research direction: Sven Hardy Benson (Svyable).

A is the integer part of the left endpoint. We only require the interior
integer core to be covered, so the argument also works with an extra
rightmost mark when the left endpoint is nonintegral.
-/
namespace F3Book
open Finset

structure Cover (A N : ℕ) (S M : Finset ℕ) : Prop where
  steps : ∀ f ∈ S, 0 < f ∧ f ≤ N
  full : ∀ f ∈ S, ∀ m, A < m → m < A + 3*N → f ∣ m → m ∈ M

def outside (M : Finset ℕ) (d : ℕ) := M.filter fun m => ¬ d ∣ m
def inside (M : Finset ℕ) (d : ℕ) := M.filter fun m => d ∣ m

variable {A N d f : ℕ} {S M : Finset ℕ}

theorem span (C : Cover A N S M) (hd : d ∈ S) :
    3*N ≤ ((inside M d).card + 1)*d := by
  have dp := (C.steps d hd).1
  by_contra h
  let g := fun i => d * (A/d + 1 + i)
  have inj : Function.Injective g := by
    intro i j e
    have := Nat.eq_of_mul_eq_mul_left dp e
    omega
  have sub : (range ((inside M d).card + 1)).image g ⊆ inside M d := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    have hi' := Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hi))
    have lo := Nat.lt_mul_div_succ A dp
    have up := Nat.mul_div_le A d
    have dv : d ∣ g i := dvd_mul_right _ _
    apply mem_filter.mpr
    refine ⟨C.full d hd _ ?_ ?_ dv, dv⟩
    · unfold g
      rw [Nat.mul_add]
      omega
    · unfold g
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_comm _ d, Nat.mul_add, Nat.mul_one] at h
      omega
  have := card_le_card sub
  rw [card_image_of_injective _ inj, card_range] at this
  omega

/-- Decode a row from the two endpoints. A short doubled gap can only
come from alternation on the anchor lattice. -/
def decode (N d : ℕ) (P : Finset ℕ) : ℕ :=
  let gap := if h : P.Nonempty then P.max' h - P.min' h else 0
  if d ∣ gap ∨ N < gap then gap / 2 else gap

def paid (N d : ℕ) (M : Finset ℕ) :=
  ((outside M d).powersetCard 2).image (decode N d)

private theorem pay {x y : ℕ} (hx : x ∈ outside M d) (hy : y ∈ outside M d)
    (lt : x < y) (gap : (y-x = f ∧ ¬ d ∣ f ∧ f ≤ N) ∨
      (y-x = 2*f ∧ (d ∣ 2*f ∨ N < 2*f))) : f ∈ paid N d M := by
  apply mem_image.mpr
  refine ⟨{x,y}, mem_powersetCard.mpr ⟨by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption, card_pair lt.ne⟩, ?_⟩
  have ne : ({x,y} : Finset ℕ).Nonempty := by simp
  simp only [decode, dif_pos ne, max'_pair, min'_pair, max_eq_right lt.le, min_eq_left lt.le]
  rcases gap with ⟨h, hn, hu⟩ | ⟨h, hd⟩
  · simp [h, hn, Nat.not_lt.mpr hu]
  · simp [h, hd]

/-- Either an adjacent pair pays, or the alternating pattern pays
with its outer pair. Only very short rows can escape. -/
theorem charge (C : Cover A N S M) (hf : f ∈ S) (hn : f = N → ¬ N ∣ A) (nd : ¬ d ∣ f)
    (short : d ∣ 2*f → 3*N ≤ 4*f → False) : f ∈ paid N d M := by

  obtain ⟨fp,fu⟩ := C.steps f hf
  let x := f * (A/f + 1)
  have lo : A < x := Nat.lt_mul_div_succ A fp
  have up : x ≤ A + f := by
    unfold x
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le A f
    omega
  have strict : x+f+f < A+3*N := by
    by_contra h
    have e : f = N := by omega
    apply hn e
    rw [← e, show A = f*(A/f) by have ub := Nat.mul_div_le A f; unfold x at h; rw [Nat.mul_add, Nat.mul_one] at h; omega]
    exact dvd_mul_right _ _
  have dx : f ∣ x := dvd_mul_right _ _
  have mem : ∀ y, A < y → y < A+3*N → f ∣ y → ¬ d ∣ y → y ∈ outside M d :=
    fun y l u v w => mem_filter.mpr ⟨C.full f hf y l u v, w⟩
  have next : ∀ y, d ∣ y → ¬ d ∣ y+f :=
    fun _ h e => nd ((Nat.dvd_add_iff_right h).mpr e)
  have dy := Nat.dvd_add dx (dvd_refl f)
  have dz := Nat.dvd_add dy (dvd_refl f)
  by_cases h : d ∣ x
  · have y := mem _ (by omega : A < x+f) (by omega) dy (next _ h)
    by_cases j : d ∣ x+f+f
    · have dd : d ∣ 2*f := (Nat.dvd_add_iff_right h).mpr (by
        rw [two_mul, ← Nat.add_assoc]; exact j)
      have lim : ¬ 3*N ≤ 4*f := short dd
      have w := mem _ (by omega : A < x+f+f+f) (by omega) (Nat.dvd_add dz (dvd_refl f)) (next _ j)
      exact pay y w (by omega) (.inr ⟨by omega, .inl dd⟩)
    · exact pay y (mem _ (by omega) (by omega) dz j) (by omega) (.inl ⟨by omega, nd, fu⟩)
  have a := mem _ lo (by omega) dx h
  by_cases j : d ∣ x+f
  · have z := mem _ (by omega) (by omega) dz (next _ j)
    by_cases k : d ∣ 2*f ∨ N < 2*f
    · exact pay a z (by omega) (.inr ⟨by omega, k⟩)
    have w := mem (x+f+f+f) (by omega) (by omega) (Nat.dvd_add dz (dvd_refl f)) (fun e =>
      k (.inl ((Nat.dvd_add_iff_right j).mpr (by rw [two_mul, ← Nat.add_assoc]; exact e))))
    exact pay z w (by omega) (.inl ⟨by omega, nd, fu⟩)
  exact pay a (mem _ (by omega) (by omega) dy j) (by omega) (.inl ⟨by omega, nd, fu⟩)

/-- A row left unpaid must be a whole multiple or a short half multiple. -/
private theorem slot (C : Cover A N S M) (smallD : d ≤ N) (hf : f ∈ S)
    (hn : f = N → ¬ N ∣ A) (unpaid : f ∉ paid N d M) :
    ∃ k, 2*f = d*k ∧ 2 ≤ k ∧ (3*N ≤ 2*(d*k) ∨ ∃ j, k = 2*j) := by
  obtain ⟨fp,fu⟩ := C.steps f hf
  by_cases h : d ∣ f
  · obtain ⟨j,rfl⟩ := h
    have jp : j ≠ 0 := by intro e; simp [e] at fp
    exact ⟨2*j, by rw [Nat.mul_left_comm], by omega, .inr ⟨j,rfl⟩⟩
  have both : d ∣ 2*f ∧ 3*N ≤ 4*f := by
    by_contra bad
    exact unpaid (charge C hf hn h (fun a b => bad ⟨a,b⟩))
  obtain ⟨⟨k,e⟩,l⟩ := both
  refine ⟨k,e,?_,.inl (by omega)⟩
  by_contra small
  have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
  rw [Nat.mul_one] at this
  omega

private def slots (N d : ℕ) : Finset ℕ :=
  if 3*N ≤ 6*d then {2,3,4}
  else if 3*N ≤ 10*d then {2,4,5,6}
  else if 3*N ≤ 11*d then {2,4,6,7}
  else if 3*N ≤ 12*d then {2,4,6,7,8}
  else if 3*N ≤ 13*d then {2,3,4,5,6,7,8}
  else {2,3,4,5,6,7,8,9,10}

private theorem in_slots {k : ℕ} (hd : 0 < d) (bound : 3*N ≤ 16*d)
    (lo : 2 ≤ k) (hi : d*k ≤ 2*N) (odd : 3*N ≤ 2*(d*k) ∨ ∃ j, k = 2*j) :
    k ∈ slots N d := by
  have upper : ∀ n, 2*N < d*n → k < n := by
    intro n h
    exact Nat.lt_of_mul_lt_mul_left (hi.trans_lt h)
  have lower : ∀ n, 2*(d*n) < 3*N → k ≤ n → k % 2 = 0 := by
    intro n h e
    have := Nat.mul_le_mul_left d e
    obtain ⟨j, eq⟩ := odd.resolve_left (by omega)
    omega
  unfold slots
  split
  · have u := upper 5 (by omega)
    simp only [mem_insert, mem_singleton]; omega
  next h =>
    have a := lower 3 (by omega)
    split
    · have u := upper 7 (by omega)
      simp only [mem_insert, mem_singleton]; omega
    next h' =>
      have b := lower 5 (by omega)
      split
      · have u := upper 8 (by omega)
        simp only [mem_insert, mem_singleton]; omega
      split
      · have u := upper 9 (by omega)
        simp only [mem_insert, mem_singleton]; omega
      split
      · have u := upper 9 (by omega)
        simp only [mem_insert, mem_singleton]; omega
      · have u := upper 11 (by omega)
        simp only [mem_insert, mem_singleton]; omega

private def exception (A N : ℕ) (S : Finset ℕ) : Finset ℕ := if N ∣ A ∧ N ∈ S then {N} else ∅

theorem count_rows (C : Cover A N S M) (hd : d ∈ S) (bound : 3*N ≤ 16*d) :
    S.card ≤ (outside M d).card.choose 2 + (slots N d).card + (exception A N S).card := by
  let g := fun k => d*k/2
  have sub : S ⊆ paid N d M ∪ (slots N d).image g ∪ exception A N S := by
    intro f hf
    by_cases he : f ∈ exception A N S
    · exact mem_union_right _ he
    apply mem_union_left
    by_cases hp : f ∈ paid N d M
    · exact mem_union_left _ hp
    have hn : f = N → ¬ N ∣ A := by
      intro e v
      subst f; exact he (by simp [exception,v,hf])
    obtain ⟨dp,du⟩ := C.steps d hd
    obtain ⟨k,e,l,o⟩ := slot C du hf hn hp
    have fu := (C.steps f hf).2
    exact mem_union_right _ (mem_image.mpr ⟨k, in_slots dp bound l (by omega) o,
      by unfold g; omega⟩)
  have p : (paid N d M).card ≤ (outside M d).card.choose 2 := by
    unfold paid
    exact card_image_le.trans (card_powersetCard _ _).le
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add p card_image_le)) (Nat.le_refl _)))

private theorem capacity {N d : ℕ} :
    (slots N d).card ≤ 9 ∧
    (3*N ≤ 13*d → (slots N d).card ≤ 7) ∧
    (3*N ≤ 12*d → (slots N d).card ≤ 5) ∧
    (3*N ≤ 11*d → (slots N d).card ≤ 4) := by
  unfold slots
  split_ifs
  · rw [show ({2,3,4} : Finset ℕ).card = 3 by decide]; omega
  · rw [show ({2,4,5,6} : Finset ℕ).card = 4 by decide]; omega
  · rw [show ({2,4,6,7} : Finset ℕ).card = 4 by decide]; omega
  · rw [show ({2,4,6,7,8} : Finset ℕ).card = 5 by decide]; omega
  · rw [show ({2,3,4,5,6,7,8} : Finset ℕ).card = 7 by decide]; omega
  · rw [show ({2,3,4,5,6,7,8,9,10} : Finset ℕ).card = 9 by decide]; omega

/-- A nine-hit anchor leaves exactly two possible sizes. -/
theorem nine_boundary (C : Cover A N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16)
    (heavy : 9 ≤ (inside M d).card) :
    (inside M d).card = 9 ∧
    (((outside M d).card = 5 ∧ S.card = 15 ∧ N ∣ A ∧ N ∈ S) ∨
     ((outside M d).card = 6 ∧ S.card = 16)) := by
  have total : (inside M d).card + (outside M d).card = M.card :=
    card_filter_add_card_filter_not (fun x => d ∣ x)
  have width : ∀ k, (inside M d).card < k → 3*N ≤ k*d :=
    fun _ h => (span C hd).trans (Nat.mul_le_mul_right _ h)
  have bound := width 16 (by omega)
  have rows := count_rows C hd bound
  obtain ⟨a,b,c,e⟩ := capacity (N := N) (d := d)
  have exc : (exception A N S).card ≤ 1 := by unfold exception; split <;> simp
  have tight : (outside M d).card = 5 → (exception A N S).card = 1 ∧ S.card = 15 := by
    intro h
    rw [h, show Nat.choose 5 2 = 10 by decide] at rows
    have := e (width 11 (by omega))
    omega
  have cases : (outside M d).card = 5 ∨ (outside M d).card = 6 := by
    by_contra bad
    have s13 := fun h => b (width 13 h)
    have s12 := fun h => c (width 12 h)
    have few : (outside M d).card = 0 ∨ (outside M d).card = 1 ∨
        (outside M d).card = 2 ∨ (outside M d).card = 3 ∨ (outside M d).card = 4 := by omega
    rcases few with h|h|h|h|h <;> rw [h, Nat.choose_two_right] at rows <;> omega
  rcases cases with h|h
  · obtain ⟨ex,q⟩ := tight h
    have al : N ∣ A ∧ N ∈ S := by
      by_contra hn
      simp [exception, hn] at ex
    exact ⟨by omega, .inl ⟨h,q,al⟩⟩
  · exact ⟨by omega, .inr ⟨h,by omega⟩⟩

theorem no_ten (C : Cover A N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) :
    (inside M d).card ≤ 9 := by
  by_contra h
  exact h (nine_boundary C hd deficit small (by omega)).1.le

/-- The exact union in the real open window. -/
structure Window (x : ℝ) (N : ℕ) (S M : Finset ℕ) : Prop where
  left : 1 ≤ x
  steps : ∀ f ∈ S, 0 < f ∧ f ≤ N
  marks : ∀ m : ℕ, m ∈ M ↔ x < m ∧ (m : ℝ) < x + 3*N ∧ ∃ f ∈ S, f ∣ m

variable {x : ℝ}

/-- A translated block of ten anchor hits contradicts the boundary. -/
private theorem block (C : Cover A N S M) (hd : d ∈ S)
    (nine : (inside M d).card = 9) {b : ℕ}
    (dv : d ∣ b) (lo : A < b) (hi : b + 9*d < A + 3*N) : False := by
  have dp := (C.steps d hd).1
  let g := fun i => b + d*i
  have inj : Function.Injective g := by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel e)
  have sub : (range 10).image g ⊆ inside M d := by
    intro m hm
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hm
    have step := Nat.mul_le_mul_left d (show i ≤ 9 by have := mem_range.mp hi'; omega)
    have v : d ∣ g i := Nat.dvd_add dv (dvd_mul_right d i)
    exact mem_filter.mpr ⟨C.full d hd _ (by unfold g; omega) (by unfold g; omega) v, v⟩
  have := card_le_card sub
  rw [card_image_of_injective _ inj, card_range] at this
  omega

/-- The two aligned N-marks pay for their own row when 3d < N. -/
private theorem aligned_pair (C : Cover A N S M) (hd : d ∈ S)
    (nine : (inside M d).card = 9) (al : N ∣ A) (sel : N ∈ S)
    (lt : 3*d < N) : N ∈ paid N d M := by
  have up := span C hd
  rw [nine] at up
  have nd : ¬ d ∣ N := by
    rintro ⟨k,e⟩
    by_cases h : k ≤ 3
    · have := Nat.mul_le_mul_left d h
      omega
    · have := Nat.mul_le_mul_left d (show 4 ≤ k by omega)
      omega
  have dx : ¬ d ∣ A+N := fun h =>
    block C hd nine (Nat.dvd_sub h (dvd_mul_left d 3)) (by omega) (by omega)
  have dy : ¬ d ∣ A+N+N := fun h =>
    block C hd nine (Nat.dvd_sub h (dvd_mul_left d 6)) (by omega) (by omega)
  have mx := C.full N sel (A+N) (by omega) (by omega) (Nat.dvd_add al (dvd_refl N))
  have my := C.full N sel (A+N+N) (by omega) (by omega)
    (Nat.dvd_add (Nat.dvd_add al (dvd_refl N)) (dvd_refl N))
  have ox : A+N ∈ outside M d := mem_filter.mpr ⟨mx,dx⟩
  have oy : A+N+N ∈ outside M d := mem_filter.mpr ⟨my,dy⟩
  exact pay ox oy (by omega) (.inl ⟨by omega,nd,le_rfl⟩)

/-- The last whole slot and the exceptional row together cost at most one. -/
private theorem five_impossible (C : Cover A N S M) (hd : d ∈ S)
    (nine : (inside M d).card = 9) (five : (outside M d).card = 5)
    (q : S.card = 15) (al : N ∣ A) (sel : N ∈ S) : False := by
  have up := span C hd
  rw [nine] at up
  obtain ⟨dp,du⟩ := C.steps d hd
  let K : Finset ℕ := {d, 2*d, (if N ≤ 2*d then 3*d/2 else 5*d/2),
    (if 3*d < N then 3*d else N)}
  have sub : S ⊆ paid N d M ∪ K := by
    intro f hf
    by_cases hp : f ∈ paid N d M
    · exact mem_union_left _ hp
    apply mem_union_right
    by_cases eq : f = N
    · subst f
      have h : ¬ 3*d < N := fun e => hp (aligned_pair C hd nine al sel e)
      simp [K,h]
    obtain ⟨k,e,l,o⟩ := slot C du hf (fun h => (eq h).elim) hp
    have fu := (C.steps f hf).2
    have mem := in_slots dp (by omega : 3*N ≤ 16*d) l (by omega) o
    simp only [K,mem_insert,mem_singleton]
    unfold slots at mem
    split at mem
    · simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl <;> split_ifs <;> omega
    · simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> split_ifs <;> omega
  have p : (paid N d M).card ≤ 10 := by
    unfold paid
    apply card_image_le.trans
    rw [card_powersetCard, five]
    decide
  have cap : K.card ≤ 4 := by
    unfold K
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

private theorem core (W : Window x N S M) (l : (A : ℝ) < x+1) (r : x < (A : ℝ)+1) :
    Cover A N S M := by
  refine ⟨W.steps, fun f hf m lo hi dv => (W.marks m).mpr ⟨?_, ?_, f, hf, dv⟩⟩
  · have h : ((A+1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr lo
    rw [Nat.cast_add, Nat.cast_one] at h
    exact r.trans_le h
  · have h : ((m+1 : ℕ) : ℝ) ≤ ((A+3*N : ℕ) : ℝ) := Nat.cast_le.mpr hi
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h
    linarith

/-- Nine hits force all sixteen rows and exactly six outside marks. -/
theorem window_boundary (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16)
    (heavy : 9 ≤ (inside M d).card) :
    (inside M d).card = 9 ∧
    (outside M d).card = 6 ∧ S.card = 16 := by
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (inside M d).card by omega)
  have ex : ∃ n : ℕ, x < n := ⟨m, ((W.marks m).mp (mem_filter.mp hm).1).1⟩
  have h := Nat.find_spec ex
  have hx := W.left
  have pos : Nat.find ex ≠ 0 := by
    intro e
    rw [e, Nat.cast_zero] at h
    linarith
  let a := Nat.find ex - 1
  have eq : Nat.find ex = a + 1 := by unfold a; omega
  have lower : (a : ℝ) ≤ x := le_of_not_gt (Nat.find_min ex (show a < Nat.find ex by omega))
  rw [eq, Nat.cast_add, Nat.cast_one] at h
  obtain ⟨nine,cases⟩ := nine_boundary (core W (A := a) (by linarith) h) hd deficit small heavy
  refine ⟨nine, ?_⟩
  rcases cases with ⟨t,q,dv,sel⟩ | six
  · exact (five_impossible (core W (A := a) (by linarith) h) hd nine t q dv sel).elim
  · exact six

theorem window_no_ten (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) :
    (inside M d).card ≤ 9 := by
  by_contra h
  exact h (window_boundary W hd deficit small (by omega)).1.le

theorem window_fifteen (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 15) :
    (inside M d).card ≤ 8 := by
  by_contra h
  have := (window_boundary W hd deficit (by omega) (by omega)).2.2
  omega

end F3Book

#print axioms F3Book.window_no_ten
#print axioms F3Book.window_boundary
#print axioms F3Book.window_fifteen

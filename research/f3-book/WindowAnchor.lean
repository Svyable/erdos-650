import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Row bounds in open windows of length 3N

Upper/lower-bound strategy and research direction by Sven Hardy Benson (Svyable).

The public statements use Window, the exact union of all multiples in a real
open interval. Start with window_row_bounds for the size-dependent conclusion,
window_six_slots for the exceptional steps, and window_no_nine for the
six-vertex obstruction. Cover is the integer interior used in the proofs.
-/

/-! ## A triangle-free graph and a disjoint matching on at most six vertices -/
namespace F3Book
open Finset

private theorem sum_bound (s : Finset ℕ) (f : ℕ → ℕ) (k : ℕ)
    (h : ∀ x ∈ s, f x ≤ k) : ∑ x ∈ s, f x ≤ s.card*k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,Nat.add_mul,Nat.one_mul]
    have := ih (fun x hx => h x (mem_insert_of_mem hx))
    have := h a (mem_insert_self _ _)
    omega

private theorem sum_tight (s : Finset ℕ) (f : ℕ → ℕ) (k : ℕ)
    (h : ∀ x ∈ s, f x ≤ k) (eq : s.card*k ≤ ∑ x ∈ s, f x) :
    ∀ x ∈ s, f x = k := by
  intro x hx
  have b := sum_bound (s.erase x) f k (fun y hy => h y (mem_of_mem_erase hy))
  have e := sum_erase_add s f hx
  have c := card_erase_add_one hx
  have m := congrArg (· * k) c
  rw [Nat.add_mul,Nat.one_mul] at m
  have := h x hx
  omega

private def inc (E : Finset ℕ) (P : ℕ → Finset ℕ) (x : ℕ) :=
  E.filter (fun f => x ∈ P f)

private theorem handshake (T E : Finset ℕ) (P : ℕ → Finset ℕ)
    (edges : ∀ f ∈ E, P f ⊆ T ∧ (P f).card = 2) :
    ∑ x ∈ T, (inc E P x).card = E.card*2 := by
  have ones (s : Finset ℕ) : ∑ _ ∈ s, (1 : ℕ) = s.card := by simp
  calc
    _ = ∑ x ∈ T, ∑ f ∈ E, if x ∈ P f then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,ones]; rfl
    _ = ∑ _ ∈ E, (2 : ℕ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f hf
      have same : T.filter (fun x => x ∈ P f) = P f := by
        ext x
        exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(edges f hf).1 h,h⟩⟩
      rw [← sum_filter,ones,same,(edges f hf).2]
    _ = _ := by simp

private def neighbors (T E : Finset ℕ) (P : ℕ → Finset ℕ) (x : ℕ) :=
  T.filter fun y => x ≠ y ∧ ∃ f ∈ E, P f = {x,y}

private theorem six_graph (T E L : Finset ℕ) (P : ℕ → Finset ℕ)
    (six : T.card ≤ 6) (pos : 0 < T.card)
    (short : ∀ f ∈ E, P f ⊆ T ∧ (P f).card = 2)
    (long : ∀ f ∈ L, P f ⊆ T ∧ (P f).card = 2)
    (simple : ∀ f ∈ E, ∀ g ∈ E, P f = P g → f = g)
    (tri : ∀ x y z, y ∈ neighbors T E P x → z ∈ neighbors T E P x →
      z ∉ neighbors T E P y)
    (matching : ∀ x ∈ T, (inc L P x).card ≤ 1)
    (apart : ∀ f ∈ E, ∀ g ∈ L, P f ≠ P g) : E.card + L.card ≤ (if T.card ≤ 5 then 8 else 11) := by
  classical
  let D := neighbors T E P
  have degree (x : ℕ) : (inc E P x).card ≤ (D x).card := by
    let other := fun f => ((P f).erase x).sup id
    have desc : ∀ f ∈ inc E P x, other f ∈ D x ∧ P f = {x,other f} := by
      intro f hf
      obtain ⟨ef,xf⟩ := mem_filter.mp hf
      have c := card_erase_add_one xf
      have two := (short f ef).2
      obtain ⟨y,hy⟩ := card_eq_one.mp (show ((P f).erase x).card = 1 by omega)
      have yo : other f = y := by simp [other,hy]
      have ym := mem_erase.mp (show y ∈ (P f).erase x by rw [hy]; simp)
      have eq := insert_erase xf
      rw [hy] at eq
      rw [yo]
      exact ⟨mem_filter.mpr ⟨(short f ef).1 ym.2,Ne.symm ym.1,f,ef,eq.symm⟩,eq.symm⟩
    apply card_le_card_of_injOn other (fun f hf => (desc f hf).1)
    intro f hf g hg e
    exact simple _ (mem_filter.mp hf).1 _ (mem_filter.mp hg).1
      (by rw [(desc f hf).2,(desc g hg).2,e])
  have lc := sum_bound T (fun x => (inc L P x).card) 1 matching
  rw [handshake T L P long] at lc
  obtain ⟨a,ha,maximal⟩ := exists_max_image T (fun x => (D x).card) (card_pos.mp (by omega))
  let U := D a
  have sub : U ⊆ T := filter_subset _ _
  have rest : ∀ x ∈ U, D x ⊆ T \ U := by
    intro x hx y hy
    exact mem_sdiff.mpr ⟨(mem_filter.mp hy).1, fun h => tri a x y hx h hy⟩
  have cover : E ⊆ (T \ U).biUnion (inc E P) := by
    intro f hf
    obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp (short f hf).2
    have tx := (short f hf).1 (show x ∈ P f by simp [eq])
    have ty := (short f hf).1 (show y ∈ P f by simp [eq])
    by_cases h : x ∈ U
    · have h' : y ∈ D x := mem_filter.mpr ⟨ty,xy,f,hf,eq⟩
      exact mem_biUnion.mpr ⟨y,rest x h h',mem_filter.mpr ⟨hf,by simp [eq]⟩⟩
    · exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨tx,h⟩,mem_filter.mpr ⟨hf,by simp [eq]⟩⟩
  have bound := (card_le_card cover).trans (card_biUnion_le.trans (sum_bound _ _ U.card
    (fun x hx => (degree x).trans (maximal x (mem_sdiff.mp hx).1))))
  rw [card_sdiff_of_subset sub] at bound
  have sz := card_le_card sub
  by_cases few : T.card ≤ 5
  · rw [if_pos few]
    have alt := bound.trans (Nat.mul_le_mul_right U.card (Nat.sub_le_sub_right few U.card))
    have cases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨
        U.card = 4 ∨ U.card = 5 := by omega
    rcases cases with h|h|h|h|h|h <;> rw [h] at alt <;> omega
  rw [if_neg few]
  have six : T.card = 6 := by omega
  rw [six] at bound
  by_contra bad
  have tight : U.card = 3 ∧ E.card = 9 ∧ L.card = 3 := by
    have cases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨
        U.card = 5 ∨ U.card = 6 := by omega
    rcases cases with h|h|h|h|h|h|h <;> rw [h] at bound <;> omega
  have reg := sum_tight T (fun x => (inc E P x).card) 3
    (fun x hx => (degree x).trans ((maximal x hx).trans tight.1.le))
    (by rw [handshake T E P short]; omega)
  have cross : ∀ x ∈ U, D x = T \ U := by
    intro x hx
    apply eq_of_subset_of_card_le (rest x hx)
    rw [card_sdiff_of_subset sub,six,tight.1]
    exact (reg x (sub hx)).symm.le.trans (degree x)
  let I := L.filter fun f => P f ⊆ U
  have internal : ∀ x ∈ U, inc I P x = inc L P x := by
    intro x hx
    ext f
    simp only [inc,I,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    rintro ⟨hf,xf⟩
    refine ⟨⟨hf,?_⟩,xf⟩
    intro y yf
    by_contra hy
    have m : y ∈ D x := by rw [cross x hx]; exact mem_sdiff.mpr ⟨(long f hf).1 yf,hy⟩
    obtain ⟨_,ne,g,hg,eq⟩ := mem_filter.mp m
    apply apart g hg f hf
    rw [eq]
    exact eq_of_subset_of_card_le (by intro b hb; simp only [mem_insert,mem_singleton] at hb; rcases hb with rfl|rfl <;> assumption) (by rw [(long f hf).2,card_pair ne])
  have perfect := sum_tight T (fun x => (inc L P x).card) 1 matching
    (by rw [handshake T L P long]; omega)
  have even := handshake U I P (fun f hf => ⟨(mem_filter.mp hf).2,(long f (mem_filter.mp hf).1).2⟩)
  rw [sum_eq_card_nsmul (b := 1) (fun x hx => (internal x hx) ▸ perfect x (sub hx)),tight.1] at even
  simp at even
  omega

/-! ## Integer core, pair decoder and real-window boundary -/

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

private theorem decode_pair {x y : ℕ} (hx : x ∈ outside M d) (hy : y ∈ outside M d)
    (lt : x < y) (gap : (y-x = f ∧ ¬ d ∣ f ∧ f ≤ N) ∨
      (y-x = 2*f ∧ (d ∣ 2*f ∨ N < 2*f))) :
    {x,y} ∈ (outside M d).powersetCard 2 ∧ decode N d {x,y} = f := by
  refine ⟨mem_powersetCard.mpr ⟨by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption, card_pair lt.ne⟩, ?_⟩
  have ne : ({x,y} : Finset ℕ).Nonempty := by simp
  simp only [decode, dif_pos ne, max'_pair, min'_pair, max_eq_right lt.le, min_eq_left lt.le]
  rcases gap with ⟨h, hn, hu⟩ | ⟨h, hd⟩
  · simp [h, hn, Nat.not_lt.mpr hu]
  · simp [h, hd]

private theorem pay {x y : ℕ} (hx : x ∈ outside M d) (hy : y ∈ outside M d)
    (lt : x < y) (gap : (y-x = f ∧ ¬ d ∣ f ∧ f ≤ N) ∨
      (y-x = 2*f ∧ (d ∣ 2*f ∨ N < 2*f))) : f ∈ paid N d M := by
  apply mem_image.mpr
  exact ⟨{x,y}, decode_pair hx hy lt gap⟩

private def Accounts (N d f : ℕ) (T : Finset ℕ) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, x < y ∧ f ∣ x ∧
    ((y-x = f ∧ ¬ d ∣ f ∧ f ≤ N) ∨ (y-x = 2*f ∧ d ∣ x+f ∧ (d ∣ 2*f ∨ 3*N ≤ 4*f)))

private theorem account {x y : ℕ} {T : Finset ℕ} (hx : x ∈ T) (hy : y ∈ T)
    (lt : x < y) (dx : f ∣ x) (gap : (y-x = f ∧ ¬ d ∣ f ∧ f ≤ N) ∨
      (y-x = 2*f ∧ d ∣ x+f ∧ (d ∣ 2*f ∨ 3*N ≤ 4*f))) : Accounts N d f T :=
  ⟨x,hx,y,hy,lt,dx,gap⟩

private theorem Accounts.paid_row (h : Accounts N d f (outside M d)) (fp : 0 < f) :
    f ∈ paid N d M := by
  obtain ⟨x,hx,y,hy,lt,_,g⟩ := h
  exact pay hx hy lt (by omega)

/-- Either an adjacent pair pays, or the alternating pattern pays
with its outer pair. Only very short rows can escape. -/
private theorem charge_pair (C : Cover A N S M) (hf : f ∈ S) (hn : f = N → ¬ N ∣ A) (nd : ¬ d ∣ f)
    (short : d ∣ 2*f → 3*N ≤ 4*f → False) : Accounts N d f (outside M d) := by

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
      exact account y w (by omega) dy (.inr ⟨by omega, j, .inl dd⟩)
    · exact account y (mem _ (by omega) (by omega) dz j) (by omega) dy (.inl ⟨by omega, nd, fu⟩)
  have a := mem _ lo (by omega) dx h
  by_cases j : d ∣ x+f
  · have z := mem _ (by omega) (by omega) dz (next _ j)
    by_cases k : d ∣ 2*f ∨ 3*N ≤ 4*f
    · exact account a z (by omega) dx (.inr ⟨by omega, j, k⟩)
    have w := mem (x+f+f+f) (by omega) (by omega) (Nat.dvd_add dz (dvd_refl f)) (fun e =>
      k (.inl ((Nat.dvd_add_iff_right j).mpr (by rw [two_mul, ← Nat.add_assoc]; exact e))))
    exact account z w (by omega) dz (.inl ⟨by omega, nd, fu⟩)
  exact account a (mem _ (by omega) (by omega) dy j) (by omega) dx (.inl ⟨by omega, nd, fu⟩)

theorem charge (C : Cover A N S M) (hf : f ∈ S) (hn : f = N → ¬ N ∣ A) (nd : ¬ d ∣ f)
    (short : d ∣ 2*f → 3*N ≤ 4*f → False) : f ∈ paid N d M := by

  exact (charge_pair C hf hn nd short).paid_row (C.steps f hf).1

/-- A row left unpaid must be a whole multiple or a short half multiple. -/
private theorem slot_pair (C : Cover A N S M) (smallD : d ≤ N) (hf : f ∈ S)
    (hn : f = N → ¬ N ∣ A) (unpaid : ¬ Accounts N d f (outside M d)) :
    ∃ k, 2*f = d*k ∧ 2 ≤ k ∧ (3*N ≤ 2*(d*k) ∨ ∃ j, k = 2*j) := by
  obtain ⟨fp,fu⟩ := C.steps f hf
  by_cases h : d ∣ f
  · obtain ⟨j,rfl⟩ := h
    have jp : j ≠ 0 := by intro e; simp [e] at fp
    exact ⟨2*j, by rw [Nat.mul_left_comm], by omega, .inr ⟨j,rfl⟩⟩
  have both : d ∣ 2*f ∧ 3*N ≤ 4*f := by
    by_contra bad
    exact unpaid (charge_pair C hf hn h (fun a b => bad ⟨a,b⟩))
  obtain ⟨⟨k,e⟩,l⟩ := both
  refine ⟨k,e,?_,.inl (by omega)⟩
  by_contra small
  have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
  rw [Nat.mul_one] at this
  omega

private theorem slot (C : Cover A N S M) (smallD : d ≤ N) (hf : f ∈ S)
    (hn : f = N → ¬ N ∣ A) (unpaid : f ∉ paid N d M) :
    ∃ k, 2*f = d*k ∧ 2 ≤ k ∧ (3*N ≤ 2*(d*k) ∨ ∃ j, k = 2*j) := by
  exact slot_pair C smallD hf hn (fun a => unpaid (a.paid_row (C.steps f hf).1))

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
private theorem aligned_account (C : Cover A N S M) (hd : d ∈ S)
    (nine : (inside M d).card = 9) (al : N ∣ A) (sel : N ∈ S)
    (lt : 3*d < N) : Accounts N d N (outside M d) := by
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
  exact account ox oy (by omega) (Nat.dvd_add al (dvd_refl N)) (.inl ⟨by omega,nd,le_rfl⟩)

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
      have h : ¬ 3*d < N := fun e => hp ((aligned_account C hd nine al sel e).paid_row (C.steps N sel).1)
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

/-! ## Pairs among marks on a second lattice -/

/-- Any collection of outside marks must account for nearly all its pairs.
Only three pairs can be lost among the six marks. -/
private theorem loss (C : Cover A N S M) (hd : d ∈ S)
    (nine : (inside M d).card ≤ 9) (six : (outside M d).card = 6) (q : S.card = 16)
    (T B : Finset ℕ) (sub : T ⊆ outside M d)
    (localize : ∀ g ∈ S, Accounts N d g T → g ∈ B ∨ g = 2*d) :
    T.card.choose 2 ≤ B.card + 3 := by
  have up := span C hd
  have up := up.trans (Nat.mul_le_mul_right d (Nat.succ_le_succ nine))
  have force : 3*d < N → (inside M d).card = 9 := by
    intro lt
    by_contra h
    have := (span C hd).trans (Nat.mul_le_mul_right d (show (inside M d).card+1 ≤ 9 by omega))
    omega
  obtain ⟨dp,du⟩ := C.steps d hd
  let K : Finset ℕ := {d, 2*d, (if N ≤ 2*d then 3*d/2 else 5*d/2),
    (if 3*d < N then 3*d else N)}
  let U := (outside M d).powersetCard 2
  let V := T.powersetCard 2
  have union : S ⊆ (U \ V).image (decode N d) ∪ B ∪ K := by
    intro f hf
    by_cases hp : Accounts N d f (outside M d)
    · obtain ⟨x,hx,y,hy,lt,dx,g⟩ := hp
      have fp := (C.steps f hf).1
      obtain ⟨pair,eq⟩ := decode_pair (N := N) (f := f) hx hy lt (by omega)
      by_cases hv : ({x,y} : Finset ℕ) ∈ V
      · have t := (mem_powersetCard.mp hv).1
        rcases localize f hf ⟨x,t (by simp),y,t (by simp),lt,dx,g⟩ with h|h
        · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ (by simp [K,h])
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨pair,hv⟩,eq⟩))
    apply mem_union_right
    by_cases eq : f = N ∧ N ∣ A
    · obtain ⟨rfl,al⟩ := eq
      have h : ¬ 3*d < f := fun e => hp (aligned_account C hd (force e) al hf e)
      simp [K,h]
    obtain ⟨k,e,l,o⟩ := slot_pair C du hf (fun h v => eq ⟨h,v⟩) hp
    have fu := (C.steps f hf).2
    have mem := in_slots dp (by omega : 3*N ≤ 16*d) l (by omega) o
    simp only [K,mem_insert,mem_singleton]
    unfold slots at mem
    split at mem
    · simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl <;> split_ifs <;> omega
    · simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> split_ifs <;> omega
  have cap : K.card ≤ 4 := by
    unfold K
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have vu : V ⊆ U := by
    intro p hp
    obtain ⟨t,c⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨t.trans sub,c⟩
  have diff := card_sdiff_add_card_eq_card vu
  have vc : V.card = T.card.choose 2 := card_powersetCard _ _
  have uc : U.card = 15 := by unfold U; rw [card_powersetCard, six]; decide
  have count := (card_le_card union).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le (Nat.le_refl _))) cap))
  omega

private theorem two_of_three {u : ℕ} (nd : ¬ d ∣ 2*f) (fp : 0 < f)
    (C : Cover A N S M) (hf : f ∈ S) (dv : f ∣ u)
    (lo : A < u) (hi : u+2*f < A+3*N) :
    ∃ a b, a ∈ outside M d ∧ b ∈ outside M d ∧ f ∣ a ∧ f ∣ b ∧
      u ≤ a ∧ a < b ∧ b ≤ u+2*f := by
  have nf : ¬ d ∣ f := fun h => nd (dvd_mul_of_dvd_right h _)
  have v := Nat.dvd_add dv (dvd_refl f)
  have w := Nat.dvd_add dv (dvd_mul_left f 2)
  have m : ∀ z, u ≤ z → z ≤ u+2*f → f ∣ z → ¬ d ∣ z → z ∈ outside M d :=
    fun z l h a b => mem_filter.mpr ⟨C.full f hf z (by omega) (by omega) a,b⟩
  by_cases h : d ∣ u
  · have nv : ¬ d ∣ u+f := fun e => nf ((Nat.dvd_add_iff_right h).mpr e)
    have nw : ¬ d ∣ u+2*f := fun e => nd ((Nat.dvd_add_iff_right h).mpr e)
    exact ⟨_,_,m _ (by omega) (by omega) v nv,m _ (by omega) (by omega) w nw,v,w,
      by omega,by omega,by omega⟩
  have a := m _ (by omega) (by omega) dv h
  by_cases j : d ∣ u+f
  · have nw : ¬ d ∣ u+2*f := fun e => nf ((Nat.dvd_add_iff_right j).mpr (by
      rw [Nat.add_assoc, ← two_mul]; exact e))
    exact ⟨_,_,a,m _ (by omega) (by omega) w nw,dv,w,by omega,by omega,by omega⟩
  exact ⟨_,_,a,m _ (by omega) (by omega) v j,dv,v,by omega,by omega,by omega⟩

private theorem four_of_six {u : ℕ} (nd : ¬ d ∣ 2*f) (fp : 0 < f)
    (C : Cover A N S M) (hf : f ∈ S) (dv : f ∣ u)
    (lo : A < u) (hi : u+5*f < A+3*N) :
    ∃ T : Finset ℕ, T.card = 4 ∧ T ⊆ outside M d ∧
      ∀ z ∈ T, f ∣ z ∧ u ≤ z ∧ z ≤ u+5*f := by
  obtain ⟨a,b,ma,mb,da,db,la,ab,hb⟩ := two_of_three nd fp C hf dv lo (by omega)
  obtain ⟨c,e,mc,me,dc,de,lc,ce,he⟩ := two_of_three nd fp C hf
    (Nat.dvd_add dv (dvd_mul_left f 3)) (by omega) (by omega)
  refine ⟨{a,b,c,e}, ?_, ?_, ?_⟩
  · simp [show a ≠ b by omega, show a ≠ c by omega, show a ≠ e by omega,
      show b ≠ c by omega, show b ≠ e by omega, show c ≠ e by omega]
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> exact ⟨by assumption,by omega,by omega⟩

private def Budget (N d : ℕ) (S M : Finset ℕ) : Prop :=
  M.card < S.card ∧ S.card ≤ 16 ∧ ∀ T B : Finset ℕ, T ⊆ outside M d →
    (∀ g ∈ S, Accounts N d g T → g ∈ B ∨ g = 2*d) →
    T.card.choose 2 ≤ B.card + 3

/-- No second selected lattice can contain five outside marks. -/
private theorem at_most_four (C : Cover A N S M) (hf : f ∈ S)
    (six : (outside M d).card = 6) (q : Budget N d S M)
    (T : Finset ℕ) (sub : T ⊆ outside M d) (dv : ∀ z ∈ T, f ∣ z) : T.card ≤ 4 := by
  have lower := (span C hf).trans (Nat.mul_le_mul_right f
    (Nat.succ_le_succ (no_ten C hf q.1 q.2.1)))
  have fp := (C.steps f hf).1
  let B := (range 6).image (fun i => f*(i+1)/2)
  have cap : B.card ≤ 6 := card_image_le.trans (card_range _).le
  have count := q.2.2 T B (by assumption) (by
    intro g hg acc
    obtain ⟨x,hx,y,hy,lt,_,gap⟩ := acc
    have gu := (C.steps g hg).2
    have fg : f ∣ 2*g := by
      have h := Nat.dvd_sub (dv y hy) (dv x hx)
      rcases gap with ⟨e,_⟩|⟨e,_⟩
      · rw [e] at h; exact dvd_mul_of_dvd_right h _
      · rwa [e] at h
    obtain ⟨k,e⟩ := fg
    have kp : k ≠ 0 := by intro h; rw [h,Nat.mul_zero] at e; omega
    have ku : k < 7 := Nat.lt_of_mul_lt_mul_left (show f*k < f*7 by omega)
    left
    exact mem_image.mpr ⟨k-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel (by omega)]; omega⟩)
  have size := card_le_card sub
  by_contra h
  have cases : T.card = 5 ∨ T.card = 6 := by omega
  rcases cases with e|e <;> rw [e,Nat.choose_two_right] at count <;> omega

private theorem spread (C : Cover A N S M) (hd : d ∈ S) (hf : f ∈ S)
    (nine : (inside M d).card ≤ 9) (six : (outside M d).card = 6) (q : Budget N d S M)
    (nd : ¬ d ∣ 2*f) (small : 2*f < N) (du : 8*d < 3*N ∨ 2*d < 3*f) :
    2*N ≤ 5*f ∧ ∃ T : Finset ℕ, T.card = 4 ∧ T ⊆ outside M d ∧
      (∀ z ∈ T, f ∣ z) ∧ ∀ x ∈ T, ∀ y ∈ T, y-x < 5*f ∨ 2*N < 5*f := by
  have fp := (C.steps f hf).1
  let u := f * (A/f + 1)
  have lo : A < u := Nat.lt_mul_div_succ A fp
  have up : u ≤ A+f := by
    unfold u
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le A f
    omega
  have dv : f ∣ u := dvd_mul_right _ _
  obtain ⟨T,ct,sub,prop⟩ := four_of_six nd fp C hf dv lo (by omega)
  have allf : ∀ z ∈ T, f ∣ z := fun z h => (prop z h).1
  by_cases wide : 2*N < 5*f
  · exact ⟨by omega,T,ct,sub,allf,fun _ _ _ _ => .inr wide⟩
  have force : ∀ z, f ∣ z → A < z → z < A+3*N → z ∉ T → d ∣ z := by
    intro z a b c e
    by_contra bad
    have bound := at_most_four C hf six q (insert z T)
      (insert_subset (mem_filter.mpr ⟨C.full f hf z b c a,bad⟩) sub) (by
        intro w hw
        rcases mem_insert.mp hw with rfl|h
        · exact a
        · exact allf w h)
    rw [card_insert_of_notMem e] at bound
    omega
  have endOn := force (u+6*f) (Nat.dvd_add dv (dvd_mul_left f 6)) (by omega) (by omega)
    (fun h => by have := prop _ h; omega)
  have front : d ∣ u := by
    obtain ⟨U,cu,su,pu⟩ := four_of_six nd fp C hf (Nat.dvd_add dv (dvd_refl f)) (by omega) (by omega)
    by_contra bad
    have bound := at_most_four C hf six q (insert u U)
      (insert_subset (mem_filter.mpr ⟨C.full f hf u lo (by omega) dv,bad⟩) su) (by
        intro w hw
        rcases mem_insert.mp hw with rfl|h
        · exact dv
        · exact (pu w h).1)
    rw [card_insert_of_notMem (fun h => by have := pu _ h; omega)] at bound
    omega
  have mid : d ∣ u+3*f := by
    by_contra bad
    have left : ¬ d ∣ f := fun h => nd (dvd_mul_of_dvd_right h _)
    have out : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 → u+i*f ∈ T := by
      intro i hi
      by_contra miss
      have ub : i*f ≤ 5*f := Nat.mul_le_mul_right _ (by omega)
      have h := force _ (Nat.dvd_add dv (dvd_mul_left f i)) (by omega) (by omega) miss
      have j := (Nat.dvd_add_iff_right front).mpr h
      have k := (Nat.dvd_add_iff_right front).mpr endOn
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact left (by simpa using j)
      · exact nd j
      · exact bad h
      · exact nd (by rw [show 2*f = 6*f - 4*f by omega]; exact Nat.dvd_sub k j)
      · exact left (by convert Nat.dvd_sub k j using 1; omega)
    have sub5 : (range 5).image (fun i => u+(i+1)*f) ⊆ T := by
      intro z hz
      obtain ⟨i,h,rfl⟩ := mem_image.mp hz
      exact out _ (by have := mem_range.mp h; omega)
    have b := card_le_card sub5
    rw [card_image_of_injective _ (by
      intro i j eq
      have := Nat.eq_of_mul_eq_mul_right fp (Nat.add_left_cancel eq)
      omega),card_range] at b
    omega
  obtain ⟨k,e⟩ := (Nat.dvd_add_iff_right front).mpr mid
  have bound := span C hd
  have bound := bound.trans (Nat.mul_le_mul_right d (Nat.succ_le_succ nine))
  have fl := span C hf
  have lim := no_ten C hf q.1 q.2.1
  have flow := fl.trans (Nat.mul_le_mul_right f (Nat.succ_le_succ lim))
  have kl : 2 < k := Nat.lt_of_mul_lt_mul_left (show d*2 < d*k by omega)
  have ku : k < 5 := Nat.lt_of_mul_lt_mul_left (show d*k < d*5 by omega)
  have eq : k = 4 := by
    by_contra ne
    rw [show k = 3 by omega] at e
    exact nd (by rw [show f = d by omega]; exact dvd_mul_left _ _)
  rw [eq] at e
  refine ⟨by omega,T,ct,sub,allf,?_⟩
  intro x hx y hy
  have a := prop x hx
  have b := prop y hy
  have ne : x ≠ u := fun h => (mem_filter.mp (sub hx)).2 (h.symm ▸ front)
  omega

private theorem half_cut (C : Cover A N S M) (hd : d ∈ S) (hf : f ∈ S)
    (nine : (inside M d).card ≤ 9) (six : (outside M d).card = 6) (q : Budget N d S M)
    (small : 2*f < N) (du : 8*d < 3*N ∨ 2*d < 3*f) : d ∣ 2*f := by
  by_contra nd
  obtain ⟨lower,T,ct,sub,divs,sep⟩ := spread C hd hf nine six q nd small du
  have dp := (C.steps d hd).1
  have up := span C hd
  have up := up.trans (Nat.mul_le_mul_right d (Nat.succ_le_succ nine))
  have count := q.2.2 T {f,2*f} sub (by
    intro g hg acc
    obtain ⟨x,hx,y,hy,lt,_,gap⟩ := acc
    have gu := (C.steps g hg).2
    obtain ⟨k,e⟩ := Nat.dvd_sub (divs y hy) (divs x hx)
    have close := sep x hx y hy
    have kp : k ≠ 0 := by intro z; rw [z,Nat.mul_zero] at e; omega
    have ku : k < 5 := Nat.lt_of_mul_lt_mul_left (show f*k < f*5 by omega)
    simp only [mem_insert,mem_singleton]
    have ks : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases ks with rfl|rfl|rfl|rfl
    · rcases gap with h|⟨eq,_,dv|large⟩
      · omega
      · exact (nd (dvd_mul_of_dvd_right (show d ∣ f by rwa [show f = 2*g by omega]) _)).elim
      · omega
    · omega
    · have dv : d ∣ 2*g := by omega
      obtain ⟨j,ej⟩ := dv
      have jl : 2 < j := Nat.lt_of_mul_lt_mul_left (show d*2 < d*j by omega)
      have ju : j < 5 := Nat.lt_of_mul_lt_mul_left (show d*j < d*5 by omega)
      have ne : j ≠ 3 := by
        intro h
        rw [h] at ej
        exact nd (by rw [show f = d by omega]; exact dvd_mul_left _ _)
      rw [show j = 4 by omega] at ej
      omega
    · omega)
  rw [ct,Nat.choose_two_right,card_pair (by omega)] at count
  omega

private theorem anchor_width (W : Window x N S M) (hd : d ∈ S)
    {k : ℕ} (nine : k < (inside M d).card) (l : (A : ℝ) ≤ x) (r : x < (A : ℝ)+1) :
    k*d < 3*N := by
  have dp := (W.steps d hd).1
  by_contra bad
  have bounds : ∀ m ∈ inside M d, A/d < m/d ∧ m/d ≤ A/d+k ∧ d*(m/d) = m := by
    intro m hm
    obtain ⟨mark,dv⟩ := mem_filter.mp hm
    obtain ⟨a,b,_⟩ := (W.marks m).mp mark
    have lo : A < m := Nat.cast_lt.mp (l.trans_lt a)
    have hi : m < A+3*N+1 := by
      apply (Nat.cast_lt (α := ℝ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      linarith
    have e := Nat.mul_div_cancel' dv
    have u := Nat.mul_div_le A d
    have v := Nat.lt_mul_div_succ A dp
    rw [Nat.mul_add,Nat.mul_one] at v
    refine ⟨Nat.lt_of_mul_lt_mul_left (show d*(A/d) < d*(m/d) by omega),?_,e⟩
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_comm d k]
    omega
  have h : (inside M d).card ≤ (range k).card := by
    apply card_le_card_of_injOn (fun m => m/d - (A/d+1))
    · intro m hm
      have := bounds m hm
      exact mem_range.mpr (by dsimp; omega)
    · intro i hi j hj e
      have a := bounds i hi
      have b := bounds j hj
      have eq : i/d = j/d := by dsimp at e; omega
      exact a.2.2.symm.trans ((congrArg (d * ·) eq).trans b.2.2)
  rw [card_range] at h
  omega

/-! ## Two colors of outside pairs -/

private theorem consecutive {u : ℕ} (dv : f ∣ u) (h : d ∣ 2*f) :
    d ∣ u ∨ d ∣ u+f := by
  obtain ⟨k,rfl⟩ := dv
  have even : ∀ j, d ∣ f*(2*j) := by
    intro j
    rw [← Nat.mul_assoc, Nat.mul_comm f 2]
    exact dvd_mul_of_dvd_left h _
  rcases (show k = 2*(k/2) ∨ k+1 = 2*((k+1)/2) by omega) with e|e
  · exact .inl (by conv => rhs; rhs; rw [e]
                   exact even _)
  · right
    rw [← Nat.mul_succ,show k.succ = 2*((k+1)/2) from e]
    exact even _

private def Red (N d f : ℕ) (P : Finset ℕ) : Prop :=
  ∃ a b : ℕ, P = {a,b} ∧ a < b ∧ b-a = f ∧ N ≤ 2*f ∧ f ≤ N ∧ ¬ d ∣ f

private def Blue (N d f : ℕ) (P : Finset ℕ) : Prop :=
  ∃ a b : ℕ, P = {a,b} ∧ a < b ∧ b-a = 2*f ∧ d ∣ a+f ∧ f ≤ N ∧
    (2*f = 3*d ∨ (3*N ≤ 4*f ∧ ¬ d ∣ 2*f))

private def free (N d : ℕ) : Finset ℕ :=
  {d,2*d,5*d/2,if 3*d < N then 3*d else N}

private theorem edge_exists (C : Cover A N S M) (hd : d ∈ S)
    (nine : (inside M d).card = 9) (six : (outside M d).card = 6) (q : S.card = 16)
    (du : 8*d < 3*N) (hf : f ∈ S) (cost : f ∉ free N d) :
    ∃ P : Finset ℕ, P ⊆ outside M d ∧ P.card = 2 ∧ (Red N d f P ∨ Blue N d f P) := by
  have up := span C hd
  rw [nine] at up
  obtain ⟨dp,ds⟩ := C.steps d hd
  obtain ⟨fp,fu⟩ := C.steps f hf
  simp only [free,mem_insert,mem_singleton] at cost
  have acc : Accounts N d f (outside M d) := by
    by_contra hp
    by_cases eq : f = N ∧ N ∣ A
    · obtain ⟨rfl,al⟩ := eq
      have h : ¬ 3*d < f := fun e => hp (aligned_account C hd nine al hf e)
      simp [h] at cost
    obtain ⟨k,e,l,o⟩ := slot_pair C ds hf (fun h v => eq ⟨h,v⟩) hp
    have mem := in_slots dp (by omega : 3*N ≤ 16*d) l (by omega) o
    unfold slots at mem
    rw [if_neg (by omega),if_pos (by omega)] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> split at cost <;> omega
  obtain ⟨a,ha,b,hb,lt,fa,gap⟩ := acc
  have da := (mem_filter.mp ha).2
  have db := (mem_filter.mp hb).2
  refine ⟨{a,b},?_,card_pair lt.ne,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  rcases gap with ⟨e,nd,_⟩|⟨e,mid,dbl⟩
  · refine .inl ⟨a,b,rfl,lt,e,?_,fu,nd⟩
    by_contra small
    have total : (inside M d).card + (outside M d).card = M.card :=
      card_filter_add_card_filter_not (fun x => d ∣ x)
    have room : Budget N d S M := ⟨by omega,q.le,loss C hd nine.le six q⟩
    have dv := half_cut C hd hf nine.le six room (by omega) (.inl du)
    rcases consecutive fa dv with v|v
    · exact da v
    · exact db (by rwa [show b = a+f by omega])
  refine .inr ⟨a,b,rfl,lt,e,mid,fu,?_⟩
  by_cases dv : d ∣ 2*f
  · left
    have nd : ¬ d ∣ f := fun h => da ((Nat.dvd_add_iff_left h).mpr mid)
    obtain ⟨k,ek⟩ := dv
    have low := (span C hf).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (no_ten C hf (by
      have total : (inside M d).card + (outside M d).card = M.card :=
        card_filter_add_card_filter_not (fun x => d ∣ x)
      omega) (by omega))))
    have kl : 1 < k := Nat.lt_of_mul_lt_mul_left (show d*1 < d*k by omega)
    have ku : k < 7 := Nat.lt_of_mul_lt_mul_left (show d*k < d*7 by omega)
    have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> split at cost <;> omega
  · exact .inr ⟨dbl.resolve_left dv,dv⟩

private theorem red_distance {a b : ℕ} (r : Red N d f {a,b}) :
    (a+f = b ∨ b+f = a) ∧ N ≤ 2*f ∧ f ≤ N ∧ ¬ d ∣ f := by
  obtain ⟨u,v,eq,lt,e,l,h,nd⟩ := r
  have m : u ∈ ({a,b} : Finset ℕ) := by rw [eq]; simp
  have n : v ∈ ({a,b} : Finset ℕ) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at m n
  exact ⟨by omega,l,h,nd⟩

private theorem red_triangle {x y z g h : ℕ} {P : ℕ → Finset ℕ}
    (a : Red N d f (P f)) (b : Red N d g (P g)) (c : Red N d h (P h))
    (e : P f = {x,y}) (i : P g = {x,z}) (j : P h = {y,z})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : False := by
  have fg : f ≠ g := by
    intro eq
    subst g
    have m : y ∈ ({x,z} : Finset ℕ) := by rw [← i,e]; simp
    simp only [mem_insert,mem_singleton] at m
    omega
  have fh : f ≠ h := by
    intro eq
    subst h
    have m : x ∈ ({y,z} : Finset ℕ) := by rw [← j,e]; simp
    simp only [mem_insert,mem_singleton] at m
    omega
  have gh : g ≠ h := by
    intro eq
    subst h
    have m : x ∈ ({y,z} : Finset ℕ) := by rw [← j,i]; simp
    simp only [mem_insert,mem_singleton] at m
    omega
  rw [e] at a
  rw [i] at b
  rw [j] at c
  have u := red_distance a
  have v := red_distance b
  have w := red_distance c
  omega

private theorem double_test {z a b : ℕ} (lt : a < b) (e : b-a = 2*f)
    (mid : d ∣ a+f) (atEnd : z = a ∨ z = b) : d ∣ 2*z ↔ d ∣ 2*f := by
  have h := dvd_mul_of_dvd_right mid 2
  rcases atEnd with rfl|rfl
  · rw [show 2*(z+f) = 2*z+2*f by omega] at h
    exact ⟨fun v => (Nat.dvd_add_iff_right v).mpr h,fun v => (Nat.dvd_add_iff_left v).mpr h⟩
  · rw [show 2*z = 2*(a+f)+2*f by omega]
    exact (Nat.dvd_add_iff_right h).symm

private theorem blue_matching {g z : ℕ} {P Q T : Finset ℕ}
    (sep : ∀ i ∈ T, ∀ j ∈ T, i < j+3*N)
    (up : 3*N ≤ 10*d) (p : P ⊆ T) (q : Q ⊆ T)
    (s : Blue N d f P) (t : Blue N d g Q) (a : z ∈ P) (b : z ∈ Q) : f = g := by
  obtain ⟨i,j,rfl,ij,u,m,hf,cf⟩ := s
  obtain ⟨k,l,rfl,kl,v,n,hg,cg⟩ := t
  simp only [mem_insert,mem_singleton] at a b
  have equiv := (double_test ij u m a).symm.trans (double_test kl v n b)
  by_cases dv : d ∣ 2*f
  · have := equiv.mp dv
    omega
  have nd := mt equiv.mpr dv
  have lf := (cf.resolve_left (fun e => dv (by rw [e]; exact dvd_mul_left _ _))).1
  have lg := (cg.resolve_left (fun e => nd (by rw [e]; exact dvd_mul_left _ _))).1
  have left := sep j (p (by simp)) k (q (by simp))
  have right := sep l (q (by simp)) i (p (by simp))
  have close : i+f = k+g := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · have := Nat.le_of_dvd (show 0 < k+g-(i+f) by omega) (Nat.dvd_sub n m)
      omega
    · have := Nat.le_of_dvd (show 0 < i+f-(k+g) by omega) (Nat.dvd_sub m n)
      omega
  omega

private theorem colored_bound {T R : Finset ℕ} (six : T.card ≤ 6) (pos : 0 < T.card)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i < j+3*N) (up : 3*N ≤ 10*d)
    (assign : ∀ f ∈ R, ∃ P : Finset ℕ, P ⊆ T ∧ P.card = 2 ∧
      (Red N d f P ∨ Blue N d f P)) : R.card ≤ (if T.card ≤ 5 then 8 else 11) := by
  classical
  have chooseP : ∀ f, ∃ P : Finset ℕ, f ∈ R → P ⊆ T ∧ P.card = 2 ∧
      (Red N d f P ∨ Blue N d f P) := by
    intro f
    by_cases h : f ∈ R
    · obtain ⟨p,hp⟩ := assign f h
      exact ⟨p,fun _ => hp⟩
    exact ⟨∅,fun e => (h e).elim⟩
  let P := fun f => Classical.choose (chooseP f)
  have spec : ∀ f ∈ R, P f ⊆ T ∧ (P f).card = 2 ∧ (Red N d f (P f) ∨ Blue N d f (P f)) :=
    fun f => Classical.choose_spec (chooseP f)
  let E := R.filter fun f => Red N d f (P f)
  let L := R.filter fun f => ¬ Red N d f (P f)
  have red : ∀ f ∈ E, Red N d f (P f) := fun _ hf => (mem_filter.mp hf).2
  have blue : ∀ f ∈ L, Blue N d f (P f) := fun f hf =>
    (spec f (mem_filter.mp hf).1).2.2.resolve_left (mem_filter.mp hf).2
  have es : ∀ f ∈ E, P f ⊆ T ∧ (P f).card = 2 := by
    intro f hf
    have w := spec f (mem_filter.mp hf).1
    exact ⟨w.1,w.2.1⟩
  have ls : ∀ f ∈ L, P f ⊆ T ∧ (P f).card = 2 := by
    intro f hf
    have w := spec f (mem_filter.mp hf).1
    exact ⟨w.1,w.2.1⟩
  rw [← card_filter_add_card_filter_not (s := R) (fun f => Red N d f (P f))]
  apply six_graph T E L P six pos es ls
  · intro f hf g hg eq
    obtain ⟨a,b,e,lt,sub,_⟩ := red f hf
    have r := red g hg
    rw [← eq,e] at r
    have := red_distance r
    omega
  · intro x y z hy hz h
    obtain ⟨_,xy,f,hf,e⟩ := mem_filter.mp hy
    obtain ⟨_,xz,g,hg,i⟩ := mem_filter.mp hz
    obtain ⟨_,yz,k,hk,j⟩ := mem_filter.mp h
    exact red_triangle (red f hf) (red g hg) (red k hk) e i j xy xz yz
  · intro z _
    apply card_le_one.mpr
    intro f hf g hg
    obtain ⟨r,a⟩ := mem_filter.mp hf
    obtain ⟨s,b⟩ := mem_filter.mp hg
    exact blue_matching sep up (ls f r).1 (ls g s).1 (blue f r) (blue g s) a b
  · intro f hf g hg eq
    obtain ⟨a,b,e,lt,sub,_,_,cases⟩ := blue g hg
    have r := red f hf
    rw [eq,e] at r
    obtain ⟨w,_,lim,nd⟩ := red_distance r
    rcases cases with c|c
    · exact nd (by rw [show f = 3*d by omega]; exact dvd_mul_left _ _)
    · omega

private theorem window_setup (W : Window x N S M) (_hd : d ∈ S)
    (posHits : 0 < (inside M d).card) :
    ∃ a : ℕ, Cover a N S M ∧ (a : ℝ) ≤ x ∧ x < (a : ℝ)+1 := by
  obtain ⟨m,hm⟩ := card_pos.mp posHits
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
  exact ⟨a,core W (A := a) (by linarith) h,lower,h⟩

private theorem separation (W : Window x N S M) :
    ∀ i ∈ outside M d, ∀ j ∈ outside M d, i < j+3*N := by
  intro i hi j hj
  have u := ((W.marks i).mp (mem_filter.mp hi).1).2.1
  have l := ((W.marks j).mp (mem_filter.mp hj).1).1
  apply (Nat.cast_lt (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith

/-- The nine-hit obstruction is impossible in the exact real open window. -/
theorem window_no_nine (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) :
    (inside M d).card ≤ 8 := by
  by_contra h
  obtain ⟨nine,six,q⟩ := window_boundary W hd deficit small (by omega)
  obtain ⟨a,C,l,r⟩ := window_setup W hd (by omega)
  have du := anchor_width W hd (k := 8) (by omega) l r
  have up := span C hd
  rw [nine] at up
  have cut := colored_bound six.le (by omega) (separation W) (show 3*N ≤ 10*d by omega)
    (R := S \ free N d) (fun f hf =>
      edge_exists C hd nine six q du (mem_sdiff.mp hf).1 (mem_sdiff.mp hf).2)
  rw [if_neg (by omega)] at cut
  have cap : (free N d).card ≤ 4 := by
    unfold free
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have bound : S ⊆ (S \ free N d) ∪ free N d := by
    intro f hf
    by_cases m : f ∈ free N d
    · exact mem_union_right _ m
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hf,m⟩)
  have := (card_le_card bound).trans (card_union_le _ _)
  omega

/-! ## Consequences for rows with at most eight hits -/

/-- The same compression argument for any family of charged labels. -/
private theorem local_loss {R T : Finset ℕ}
    (charges : ∀ f ∈ R, Accounts N d f (outside M d) ∧ 0 < f)
    (sub : T ⊆ outside M d) (B : Finset ℕ)
    (localize : ∀ g ∈ R, Accounts N d g T → g ∈ B) :
    R.card + T.card.choose 2 ≤ (outside M d).card.choose 2 + B.card := by
  let U := (outside M d).powersetCard 2
  let V := T.powersetCard 2
  have union : R ⊆ (U \ V).image (decode N d) ∪ B := by
    intro f hf
    obtain ⟨⟨x,hx,y,hy,lt,dx,g⟩,fp⟩ := charges f hf
    obtain ⟨pair,eq⟩ := decode_pair (N := N) (f := f) hx hy lt (by omega)
    by_cases hv : ({x,y} : Finset ℕ) ∈ V
    · have t := (mem_powersetCard.mp hv).1
      exact mem_union_right _ (localize f hf ⟨x,t (by simp),y,t (by simp),lt,dx,g⟩)
    exact mem_union_left _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨pair,hv⟩,eq⟩)
  have vu : V ⊆ U := by
    intro p hp
    obtain ⟨t,c⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨t.trans sub,c⟩
  have diff := card_sdiff_add_card_eq_card vu
  have vc : V.card = T.card.choose 2 := card_powersetCard _ _
  have uc : U.card = (outside M d).card.choose 2 := card_powersetCard _ _
  have count := (card_le_card union).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (Nat.le_refl _)))
  omega

private def reserve (N d : ℕ) : Finset ℕ :=
  if N ≤ 2*d then {d,3*d/2,N}
  else if 2*N < 5*d then {d,2*d,N}
  else {d,2*d,5*d/2,N}

private theorem available (C : Cover A N S M) (hd : d ∈ S)
    (low : N ≤ 3*d) (hf : f ∈ S) (cost : f ∉ reserve N d) :
    Accounts N d f (outside M d) ∧ f < N := by
  obtain ⟨dp,ds⟩ := C.steps d hd
  have fu := (C.steps f hf).2
  have lt : f < N := by
    unfold reserve at cost
    split_ifs at cost <;> simp only [mem_insert,mem_singleton] at cost <;> omega
  refine ⟨?_,lt⟩
  by_contra bad
  obtain ⟨k,e,l,o⟩ := slot_pair C ds hf (fun h => by omega) bad
  have m := in_slots dp (by omega : 3*N ≤ 16*d) l (by omega) o
  unfold slots at m
  unfold reserve at cost
  split at m
  · rw [if_pos (by omega)] at cost
    simp only [mem_insert,mem_singleton] at cost m
    rcases m with rfl|rfl|rfl <;> omega
  · rw [if_pos (by omega)] at m
    simp only [mem_insert,mem_singleton] at m
    rw [if_neg (by omega)] at cost
    split at cost <;> simp only [mem_insert,mem_singleton] at cost <;>
      rcases m with rfl|rfl|rfl|rfl <;> omega

private theorem five_half {R : Finset ℕ} (C : Cover A N S M)
    (charges : ∀ g ∈ R, Accounts N d g (outside M d) ∧ 0 < g)
    (lt : ∀ g ∈ R, g < N) (many : 9 ≤ R.card) (five : (outside M d).card = 5)
    (hf : f ∈ S) (low : N ≤ 3*f) (small : 2*f < N) : d ∣ 2*f := by
  by_contra nd
  have fp := (C.steps f hf).1
  let u := f * (A/f + 1)
  have lo : A < u := Nat.lt_mul_div_succ A fp
  have up : u ≤ A+f := by
    unfold u
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le A f
    omega
  have dv : f ∣ u := dvd_mul_right _ _
  obtain ⟨T,ct,sub,prop⟩ := four_of_six nd fp C hf dv lo (by omega)
  let B := (range 4).image (fun i => f*(i+2)/2)
  have cap : B.card ≤ 4 := card_image_le.trans (card_range _).le
  have loss' := local_loss charges sub B (by
    intro g hg acc
    obtain ⟨x,hx,y,hy,xy,_,gap⟩ := acc
    have gu := lt g hg
    have h := Nat.dvd_sub (prop y hy).1 (prop x hx).1
    have fg : f ∣ 2*g := by
      rcases gap with ⟨e,_⟩|⟨e,_⟩
      · rw [e] at h; exact dvd_mul_of_dvd_right h _
      · rwa [e] at h
    obtain ⟨k,e⟩ := fg
    have kl : 2 ≤ k := by
      by_contra a
      have b := Nat.mul_le_mul_left f (show k ≤ 1 by omega)
      have yx := Nat.le_of_dvd (show 0 < y-x by omega) h
      rcases gap with c|⟨eq,_,v|v⟩
      · omega
      · exact nd (dvd_mul_of_dvd_right (show d ∣ f by rwa [show f = 2*g by omega]) _)
      · omega
    have ku : k < 6 := Nat.lt_of_mul_lt_mul_left (show f*k < f*6 by omega)
    exact mem_image.mpr ⟨k-2,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel kl]; omega⟩)
  rw [ct,five,Nat.choose_two_right,Nat.choose_two_right] at loss'
  omega

private theorem next_edge (hf : 2*f ≠ 5*d) (lo : N ≤ 3*f) (lt : f < N)
    (low : N ≤ 3*d) (high : 5*d < 3*N)
    (acc : Accounts N d f (outside M d)) (half : 2*f < N → d ∣ 2*f) :
    ∃ P : Finset ℕ, P ⊆ outside M d ∧ P.card = 2 ∧ (Red N d f P ∨ Blue N d f P) := by
  obtain ⟨a,ha,b,hb,ab,fa,gap⟩ := acc
  have da := (mem_filter.mp ha).2
  have db := (mem_filter.mp hb).2
  refine ⟨{a,b},?_,card_pair ab.ne,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  rcases gap with ⟨e,nd,_⟩|⟨e,mid,dbl⟩
  · refine .inl ⟨a,b,rfl,ab,e,?_,lt.le,nd⟩
    by_contra small
    rcases consecutive fa (half (by omega)) with v|v
    · exact da v
    · exact db (by rwa [show b = a+f by omega])
  refine .inr ⟨a,b,rfl,ab,e,mid,lt.le,?_⟩
  by_cases dv : d ∣ 2*f
  · left
    obtain ⟨k,ek⟩ := dv
    have kl : 1 < k := Nat.lt_of_mul_lt_mul_left (show d*1 < d*k by omega)
    have ku : k < 6 := Nat.lt_of_mul_lt_mul_left (show d*k < d*6 by omega)
    have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    have notDiv : ¬ d ∣ f := fun h => da ((Nat.dvd_add_iff_left h).mpr mid)
    have ne : f ≠ d := fun h => notDiv (by rw [h])
    have ne' : f ≠ 2*d := fun h => notDiv (by rw [h]; exact dvd_mul_left _ _)
    rcases cases with rfl|rfl|rfl|rfl <;> omega
  · exact .inr ⟨dbl.resolve_left dv,dv⟩

/-- For a nonempty mark union, each selected step is at least one third of N. -/
theorem window_third (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (hasMark : M.Nonempty) :
    N ≤ 3*d := by
  obtain ⟨m,hm⟩ := hasMark
  obtain ⟨f,hf,dv⟩ := ((W.marks m).mp hm).2.2
  obtain ⟨a,C,_,_⟩ := window_setup W hf
    (card_pos.mpr ⟨m,mem_filter.mpr ⟨hm,dv⟩⟩)
  have b := (span C hd).trans (Nat.mul_le_mul_right d
    (Nat.succ_le_succ (window_no_nine W hd deficit small)))
  omega

/-- In the all-short regime even six hits need six outside marks. -/
theorem window_six_outside (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (heavy : 6 ≤ (inside M d).card) :
    6 ≤ (outside M d).card := by
  by_contra bad
  obtain ⟨a,C,l,r⟩ := window_setup W hd (by omega)
  have high := anchor_width W hd (k := 5) (by omega) l r
  have total : (inside M d).card + (outside M d).card = M.card :=
    card_filter_add_card_filter_not (fun z => d ∣ z)
  have low : ∀ g ∈ S, N ≤ 3*g :=
    fun _ h => window_third W h deficit small (card_pos.mp (by omega))
  have dl := low d hd
  let R := S \ reserve N d
  have bounds : R.card + (reserve N d).card ≥ S.card := by
    have cover : S ⊆ R ∪ reserve N d := by
      intro g hg
      by_cases m : g ∈ reserve N d
      · exact mem_union_right _ m
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hg,m⟩)
    exact (card_le_card cover).trans (card_union_le _ _)
  have cap : (reserve N d).card + 3 ≤ (inside M d).card := by
    have span' := span C hd
    unfold reserve
    split_ifs
    · have h := card_insert_le d ({3*d/2,N} : Finset ℕ)
      have := card_insert_le (3*d/2) ({N} : Finset ℕ)
      rw [card_singleton] at this
      omega
    · have h := card_insert_le d ({2*d,N} : Finset ℕ)
      have := card_insert_le (2*d) ({N} : Finset ℕ)
      rw [card_singleton] at this
      omega
    · have hits : 7 ≤ (inside M d).card := by
        by_contra h
        rw [show (inside M d).card = 6 by omega] at span'
        omega
      have h := card_insert_le d ({2*d,5*d/2,N} : Finset ℕ)
      have h' := card_insert_le (2*d) ({5*d/2,N} : Finset ℕ)
      have := card_insert_le (5*d/2) ({N} : Finset ℕ)
      rw [card_singleton] at this
      omega
  have acc : ∀ f ∈ R, Accounts N d f (outside M d) ∧ f < N :=
    fun _ hf => available C hd dl (mem_sdiff.mp hf).1 (mem_sdiff.mp hf).2
  have charges : ∀ f ∈ R, Accounts N d f (outside M d) ∧ 0 < f :=
    fun f hf => ⟨(acc f hf).1,(C.steps f (mem_sdiff.mp hf).1).1⟩
  have sub : R ⊆ paid N d M := fun f hf => (charges f hf).1.paid_row (charges f hf).2
  have paidCap := (card_le_card sub).trans (show (paid N d M).card ≤
    (outside M d).card.choose 2 from card_image_le.trans (card_powersetCard _ _).le)
  have five : (outside M d).card = 5 := by
    by_contra h
    have cases : (outside M d).card = 0 ∨ (outside M d).card = 1 ∨
        (outside M d).card = 2 ∨ (outside M d).card = 3 ∨ (outside M d).card = 4 := by omega
    rcases cases with e|e|e|e|e <;> rw [e,Nat.choose_two_right] at paidCap <;> omega
  have many : 9 ≤ R.card := by omega
  have cut := colored_bound (show (outside M d).card ≤ 6 by omega)
    (by omega) (separation W) (show 3*N ≤ 10*d by omega) (R := R) (by
      intro f hf
      have sf := (mem_sdiff.mp hf).1
      have neq : 2*f ≠ 5*d := by
        have h := (mem_sdiff.mp hf).2
        have lt := (acc f hf).2
        unfold reserve at h
        split_ifs at h <;> simp only [mem_insert,mem_singleton] at h <;> omega
      exact next_edge neq (low f sf) (acc f hf).2 dl high (acc f hf).1
        (five_half C charges (fun g h => (acc g h).2) many five sf (low f sf)))
  rw [if_pos (by omega)] at cut
  omega

/-- At half-multiple slot five, integrality matters. -/
private def allowed (N d g : ℕ) : Prop :=
  g ≠ d ∧ g ≠ 2*d ∧ 2*g ≠ 5*d ∧ g ≠ N

private theorem residual_bound (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16)
    (heavy : 7 ≤ (inside M d).card) (six : (outside M d).card = 6)
    (R : Finset ℕ) (sub : R ⊆ S) (ok : ∀ g ∈ R, allowed N d g) : R.card ≤ 11 := by
  by_contra many
  obtain ⟨a,C,l,r⟩ := window_setup W hd (by omega)
  have high := anchor_width W hd (k := 6) (by omega) l r
  have total : (inside M d).card + (outside M d).card = M.card :=
    card_filter_add_card_filter_not (fun z => d ∣ z)
  have low : ∀ g ∈ S, N ≤ 3*g :=
    fun _ k => window_third W k deficit small (card_pos.mp (by omega))
  have dl := low d hd
  have nine := window_no_ten W hd deficit small
  have charges : ∀ g ∈ R, Accounts N d g (outside M d) ∧ 0 < g := by
    intro g hg
    obtain ⟨gp,gu⟩ := C.steps g (sub hg)
    obtain ⟨e1,e2,e5,en⟩ := ok g hg
    refine ⟨?_,gp⟩
    by_contra miss
    obtain ⟨k,e,kl,o⟩ := slot_pair C (C.steps d hd).2 (sub hg) (fun h => (en h).elim) miss
    have ku : k < 6 := Nat.lt_of_mul_lt_mul_left (show d*k < d*6 by omega)
    have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> omega
  have room : Budget N d S M := by
    refine ⟨deficit,small,?_⟩
    intro T B ts h
    have b := local_loss charges ts B (fun g hg acc =>
      (h g (sub hg) acc).resolve_right (ok g hg).2.1)
    rw [six, show Nat.choose 6 2 = 15 by decide] at b
    omega
  have cut := colored_bound six.le (by omega) (separation W)
    (show 3*N ≤ 10*d by omega) (R := R) (by
      intro f hf
      have sf := sub hf
      have fl := low f sf
      obtain ⟨_,_,ne,fn'⟩ := ok f hf
      exact next_edge ne fl (lt_of_le_of_ne (C.steps f sf).2 fn') dl (by omega) (charges f hf).1
        (fun s => half_cut C hd sf nine six room s (.inr (by omega))))
  rw [if_neg (by omega)] at cut
  omega

/-- Seven or eight hits on six outside marks at fifteen or more labels
require all four exceptional steps, including the exact half multiple. -/
theorem window_six_slots (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (large : 15 ≤ S.card)
    (heavy : 7 ≤ (inside M d).card) (six : (outside M d).card = 6) :
    S.card = 15 ∧ 2*d ∈ S ∧ N ∈ S ∧ ∃ g ∈ S, 2*g = 5*d ∧ g < N := by
  classical
  let R := S.filter (allowed N d)
  let K := S.filter (fun f => ¬ allowed N d f)
  have cap := residual_bound W hd deficit small heavy six R (filter_subset _ _)
    (fun _ hf => (mem_filter.mp hf).2)
  have total : R.card + K.card = S.card := card_filter_add_card_filter_not _
  let F : Finset ℕ := {d,2*d,N,5*d/2}
  have cover : K ⊆ F := by
    intro f hf
    have h := (mem_filter.mp hf).2
    unfold allowed at h
    simp only [F,mem_insert,mem_singleton]
    omega
  have sz := card_le_card cover
  have a := card_insert_le d ({2*d,N,5*d/2} : Finset ℕ)
  have b := card_insert_le (2*d) ({N,5*d/2} : Finset ℕ)
  have c := card_insert_le N ({5*d/2} : Finset ℕ)
  rw [card_singleton] at c
  unfold F at sz
  have eq : K = F := eq_of_subset_of_card_le cover (by unfold F; omega)
  have all : F ⊆ S := eq ▸ (show K ⊆ S from filter_subset _ _)
  have choose : ∃ g ∈ S, 2*g = 5*d ∧ g < N := by
    by_contra no
    have sub : K ⊆ ({d,2*d,N} : Finset ℕ) := by
      intro g hg
      obtain ⟨sg,ng⟩ := mem_filter.mp hg
      have gu := (W.steps g sg).2
      have ne : ¬ (2*g = 5*d ∧ g < N) := fun h => no ⟨g,sg,h⟩
      simp only [mem_insert,mem_singleton]
      unfold allowed at ng
      omega
    have u := card_le_card sub
    have v := card_insert_le d ({2*d,N} : Finset ℕ)
    have w := card_insert_le (2*d) ({N} : Finset ℕ)
    rw [card_singleton] at w
    omega
  exact ⟨by omega,all (by simp [F]),all (by simp [F]),choose⟩

theorem window_sixteen_outside (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (q : S.card = 16) (heavy : 7 ≤ (inside M d).card) :
    7 ≤ (outside M d).card := by
  have prev := window_six_outside W hd deficit q.le (by omega)
  by_contra h
  have := (window_six_slots W hd deficit q.le (by omega) heavy (by omega)).1
  omega

/-- The complete size-dependent reduction to short rows. -/
theorem window_row_bounds (W : Window x N S M) (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) :
    (inside M d).card ≤ 8 ∧
    (S.card ≤ 14 → (inside M d).card ≤ 7) ∧
    (S.card ≤ 13 → (inside M d).card ≤ 6) ∧
    (S.card ≤ 12 → (inside M d).card ≤ 5) ∧
    ((inside M d).card = 8 → M.card + 1 = S.card) := by
  have bound := window_no_nine W hd deficit small
  have total : (inside M d).card + (outside M d).card = M.card :=
    card_filter_add_card_filter_not (fun z => d ∣ z)
  by_cases h : 6 ≤ (inside M d).card
  · have six := window_six_outside W hd deficit small h
    have seven : S.card = 16 → 7 ≤ (inside M d).card → 7 ≤ (outside M d).card :=
      fun q => window_sixteen_outside W hd deficit q
    omega
  · omega

end F3Book

#print axioms F3Book.window_no_ten
#print axioms F3Book.window_boundary
#print axioms F3Book.window_fifteen
#print axioms F3Book.window_no_nine
#print axioms F3Book.window_third
#print axioms F3Book.window_six_outside
#print axioms F3Book.window_six_slots
#print axioms F3Book.window_sixteen_outside
#print axioms F3Book.window_row_bounds

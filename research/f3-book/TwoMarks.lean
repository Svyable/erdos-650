import F3Book.WindowAnchor

/-!
# Two outside marks: the eight-hit minimum and the pair ledger

Companion to `WindowAnchor.lean`. Every statement is about the exact real open window
`Window x N S M`: `M` is the union of the multiples of the steps in `S` strictly inside
`(x, x + 3N)`.

* `window_eight_minimum`: in a deficient family with at most sixteen steps, a row with eight
  hits is the smallest selected step.
* `window_pair_ledger`: if every mark lies on the `d`-lattice, on the `e`-lattice or in a finite
  set `Y`, then every step `g` has `d ∣ 2g`, has `e ∣ 2g`, equals `N`, or meets `Y` in every
  three consecutive hits (`Threaded`).
* `window_half_six`, `window_half_eight`, `window_half_seven`, `window_half_five_six`: how many
  steps can satisfy `d ∣ 2g` next to a row with the given number of hits.
* `window_pair_wall_eight`, `window_pair_wall_seven`: in the 13-mark pair shapes (8,5), (8,6)
  and (7,6), at most nine (resp. eight) steps are not threaded through `Y`.
* `threaded_meets`: a threaded step below `N` divides a mark of `Y`.
-/

namespace F3Book
open Finset

variable {x : ℝ} {N : ℕ} {S M : Finset ℕ}

/-- A step is threaded through `Y` when every three consecutive hits meet `Y`. -/
def Threaded (x : ℝ) (N : ℕ) (Y : Finset ℕ) (g : ℕ) : Prop :=
  ∀ u : ℕ, g ∣ u → x < u → (u : ℝ) + 2*g < x + 3*N → u ∈ Y ∨ u + g ∈ Y ∨ u + 2*g ∈ Y

/-! ## Window plumbing -/

private theorem base (W : Window x N S M) (ne : M.Nonempty) :
    ∃ a : ℕ, (a : ℝ) ≤ x ∧ x < (a : ℝ) + 1 := by
  obtain ⟨m, hm⟩ := ne
  have ex : ∃ n : ℕ, x < n := ⟨m, ((W.marks m).mp hm).1⟩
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
  exact ⟨a, lower, h⟩

private theorem cover_of (W : Window x N S M) {a : ℕ} (l : (a : ℝ) ≤ x)
    (r : x < (a : ℝ) + 1) : Cover a N S M := by
  refine ⟨W.steps, fun f hf m lo hi dv => (W.marks m).mpr ⟨?_, ?_, f, hf, dv⟩⟩
  · have h : ((a+1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr lo
    rw [Nat.cast_add, Nat.cast_one] at h
    exact r.trans_le h
  · have h : ((m+1 : ℕ) : ℝ) ≤ ((a+3*N : ℕ) : ℝ) := Nat.cast_le.mpr hi
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h
    linarith

private theorem mem_between (W : Window x N S M) {g a b z : ℕ} (hg : g ∈ S)
    (ha : a ∈ M) (hb : b ∈ M) (az : a ≤ z) (zb : z ≤ b) (dv : g ∣ z) : z ∈ M := by
  have l := ((W.marks a).mp ha).1
  have r := ((W.marks b).mp hb).2.1
  have az' : (a : ℝ) ≤ z := Nat.cast_le.mpr az
  have zb' : (z : ℝ) ≤ b := Nat.cast_le.mpr zb
  exact (W.marks z).mpr ⟨by linarith, by linarith, g, hg, dv⟩

private theorem le_of_mul_le' {p u v : ℕ} (hp : 0 < p) (h : p * u ≤ p * v) : u ≤ v := by
  by_contra c
  have k := Nat.mul_le_mul_left p (show v + 1 ≤ u by omega)
  rw [Nat.mul_add, Nat.mul_one] at k
  omega

private theorem lt_of_mul_lt' {p u v : ℕ} (h : p * u < p * v) : u < v := by
  by_contra c
  have k := Nat.mul_le_mul_left p (show v ≤ u by omega)
  omega

/-- A row with `h + 1` hits has two hits at distance at least `h` steps. -/
private theorem far_pair {p h : ℕ} (hp : 0 < p) (hc : (inside M p).card = h + 1) :
    ∃ a ∈ inside M p, ∃ b ∈ inside M p, a + p*h ≤ b := by
  have ne : (inside M p).Nonempty := card_pos.mp (by omega)
  let a := (inside M p).min' ne
  have ha : a ∈ inside M p := min'_mem _ _
  obtain ⟨ca, hca⟩ := (mem_filter.mp ha).2
  have key : ∀ z ∈ inside M p, ca ≤ z / p ∧ z = p * (z / p) := by
    intro z hz
    obtain ⟨c, hc'⟩ := (mem_filter.mp hz).2
    have q : z / p = c := by rw [hc']; exact Nat.mul_div_cancel_left c hp
    refine ⟨?_, by rw [q]; exact hc'⟩
    rw [q]
    apply le_of_mul_le' hp
    rw [← hca, ← hc']
    exact min'_le _ _ hz
  by_contra none
  have close : ∀ z ∈ inside M p, z < a + p*h := by
    intro z hz
    by_contra c
    exact none ⟨a, ha, z, hz, by omega⟩
  have sub : (inside M p).image (fun z => z / p) ⊆ (range h).image (fun i => i + ca) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    obtain ⟨lo, eqz⟩ := key z hz
    refine mem_image.mpr ⟨z / p - ca, mem_range.mpr ?_, show z / p - ca + ca = z / p by omega⟩
    by_contra big
    have k := Nat.mul_le_mul_left p (show ca + h ≤ z / p by omega)
    rw [Nat.mul_add] at k
    have := close z hz
    omega
  have inj : Set.InjOn (fun z => z / p) (inside M p : Set ℕ) := by
    intro z hz w hw e
    have e' : z / p = w / p := e
    calc z = p * (z / p) := (key z (mem_coe.mp hz)).2
      _ = p * (w / p) := by rw [e']
      _ = w := (key w (mem_coe.mp hw)).2.symm
  have c1 := card_image_of_injOn inj
  have c2 := (card_le_card sub).trans card_image_le
  rw [c1, card_range] at c2
  omega

/-- A row with `h + 1` hits spans less than the window. -/
private theorem row_span (W : Window x N S M) {p h : ℕ} (hp : 0 < p)
    (hc : (inside M p).card = h + 1) : p * h < 3 * N := by
  obtain ⟨a, ha, b, hb, ab⟩ := far_pair hp hc
  have l := ((W.marks a).mp (mem_filter.mp ha).1).1
  have r := ((W.marks b).mp (mem_filter.mp hb).1).2.1
  have ab' : ((a + p*h : ℕ) : ℝ) ≤ b := Nat.cast_le.mpr ab
  push_cast at ab'
  have : (p : ℝ) * h < 3 * N := by linarith
  exact_mod_cast this

/-- Every step below `N` has three consecutive hits. -/
private theorem three_hits (W : Window x N S M) (ne : M.Nonempty) {g : ℕ} (hg : g ∈ S)
    (lt : g < N) : ∃ u, g ∣ u ∧ x < u ∧ (u : ℝ) + 2*g < x + 3*N := by
  obtain ⟨a, l, r⟩ := base W ne
  have gp := (W.steps g hg).1
  have h1 := Nat.lt_mul_div_succ a gp
  have h0 := Nat.mul_div_le a g
  generalize a / g = q at h1 h0
  refine ⟨g * (q + 1), dvd_mul_right _ _, ?_, ?_⟩
  · have h2 : ((a + 1 : ℕ) : ℝ) ≤ ((g * (q + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2 ⊢
    linarith
  · have h3 : g * (q + 1) + 2*g + 1 ≤ a + 3*N := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h4 := (Nat.cast_le (α := ℝ)).mpr h3
    push_cast at h4 ⊢
    linarith

/-! ## Three consecutive hits on two lattices -/

private theorem two_of_three_lattices {d e g u : ℕ}
    (hu : d ∣ u ∨ e ∣ u) (hv : d ∣ u + g ∨ e ∣ u + g) (hw : d ∣ u + 2*g ∨ e ∣ u + 2*g) :
    d ∣ 2*g ∨ e ∣ 2*g := by
  have one : ∀ p, p ∣ u → p ∣ u + g → p ∣ 2*g := fun p a b =>
    Dvd.dvd.mul_left ((Nat.dvd_add_iff_right a).mpr b) 2
  have two : ∀ p, p ∣ u + g → p ∣ u + 2*g → p ∣ 2*g := fun p a b => by
    have c : p ∣ (u + g) + g := by rw [Nat.add_assoc, ← two_mul]; exact b
    exact Dvd.dvd.mul_left ((Nat.dvd_add_iff_right a).mpr c) 2
  have three : ∀ p, p ∣ u → p ∣ u + 2*g → p ∣ 2*g := fun p a b =>
    (Nat.dvd_add_iff_right a).mpr b
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact .inl (one d hu hv)
  · exact .inl (one d hu hv)
  · exact .inl (three d hu hw)
  · exact .inr (two e hv hw)
  · exact .inl (two d hv hw)
  · exact .inr (three e hu hw)
  · exact .inr (one e hu hv)
  · exact .inr (one e hu hv)

/-- Three consecutive hits on the two lattices force half-commensurability or a mark of `Y`. -/
private theorem forcing (W : Window x N S M) {d e g u : ℕ} {Y : Finset ℕ}
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (hg : g ∈ S) (dv : g ∣ u)
    (lo : x < u) (hi : (u : ℝ) + 2*g < x + 3*N) :
    d ∣ 2*g ∨ e ∣ 2*g ∨ u ∈ Y ∨ u + g ∈ Y ∨ u + 2*g ∈ Y := by
  have g0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have m0 : u ∈ M := (W.marks u).mpr ⟨lo, by linarith, g, hg, dv⟩
  have m1 : u + g ∈ M := (W.marks _).mpr
    ⟨by push_cast; linarith, by push_cast; linarith, g, hg, Nat.dvd_add dv (dvd_refl g)⟩
  have m2 : u + 2*g ∈ M := (W.marks _).mpr
    ⟨by push_cast; linarith, by push_cast; linarith, g, hg, Nat.dvd_add dv (dvd_mul_left g 2)⟩
  have c0 := cover u m0
  have c1 := cover _ m1
  have c2 := cover _ m2
  by_cases y0 : u ∈ Y
  · exact .inr (.inr (.inl y0))
  by_cases y1 : u + g ∈ Y
  · exact .inr (.inr (.inr (.inl y1)))
  by_cases y2 : u + 2*g ∈ Y
  · exact .inr (.inr (.inr (.inr y2)))
  rcases two_of_three_lattices (c0.imp_right fun h => h.resolve_right y0)
    (c1.imp_right fun h => h.resolve_right y1) (c2.imp_right fun h => h.resolve_right y2)
    with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- A threaded step below `N` divides some mark of `Y`. -/
theorem threaded_meets (W : Window x N S M) (ne : M.Nonempty) {Y : Finset ℕ} {g : ℕ}
    (hg : g ∈ S) (lt : g < N) (th : Threaded x N Y g) : ∃ y ∈ Y, g ∣ y := by
  obtain ⟨u, dv, lo, hi⟩ := three_hits W ne hg lt
  rcases th u dv lo hi with h | h | h
  · exact ⟨u, h, dv⟩
  · exact ⟨u + g, h, Nat.dvd_add dv (dvd_refl g)⟩
  · exact ⟨u + 2*g, h, Nat.dvd_add dv (dvd_mul_left g 2)⟩

/-! ## The ledger -/

/-- Every step is half-commensurate with `d` or `e`, equals `N`, or is threaded through `Y`. -/
theorem window_pair_ledger (W : Window x N S M) {d e : ℕ} (Y : Finset ℕ)
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) :
    ∃ T ⊆ S, (∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) ∧
      S.card ≤ (S.filter fun g => d ∣ 2*g).card + (S.filter fun g => e ∣ 2*g).card + 1 +
        T.card := by
  classical
  refine ⟨S.filter fun g => g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g,
    filter_subset _ _, fun g hg => (mem_filter.mp hg).2, ?_⟩
  have sub : S ⊆ ((S.filter fun g => d ∣ 2*g) ∪ (S.filter fun g => e ∣ 2*g) ∪ {N}) ∪
      (S.filter fun g => g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) := by
    intro g hg
    have gN := (W.steps g hg).2
    by_cases hd : d ∣ 2*g
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg, hd⟩)))
    by_cases he : e ∣ 2*g
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg, he⟩)))
    by_cases hN : g = N
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr hN))
    refine mem_union_right _ (mem_filter.mpr ⟨hg, by omega, hd, he, ?_⟩)
    unfold Threaded
    intro u dv lo hi
    rcases forcing W cover hg dv lo hi with h | h | h
    · exact (hd h).elim
    · exact (he h).elim
    · exact h
  have c1 := card_union_le ((S.filter fun g => d ∣ 2*g) ∪ (S.filter fun g => e ∣ 2*g) ∪ {N})
    (S.filter fun g => g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g)
  have c2 := card_union_le ((S.filter fun g => d ∣ 2*g) ∪ (S.filter fun g => e ∣ 2*g)) {N}
  have c3 := card_union_le (S.filter fun g => d ∣ 2*g) (S.filter fun g => e ∣ 2*g)
  have c4 := card_le_card sub
  rw [card_singleton] at c2
  omega

/-! ## Counting half-commensurate steps -/

private theorem half_count {d : ℕ} (K L : Finset ℕ) (hK : ∀ g ∈ L, ∀ k, 2*g = d*k → k ∈ K) :
    (L.filter fun g => d ∣ 2*g).card ≤ K.card := by
  have sub : L.filter (fun g => d ∣ 2*g) ⊆ K.image (fun k => d*k/2) := by
    intro g hg
    obtain ⟨hgL, k, hk⟩ := mem_filter.mp hg
    exact mem_image.mpr ⟨k, hK g hgL k hk, show d*k/2 = g by omega⟩
  exact (card_le_card sub).trans card_image_le

private theorem half_window {d : ℕ} {L : Finset ℕ} (s c : ℕ)
    (hK : ∀ g ∈ L, ∀ k, 2*g = d*k → s ≤ k ∧ k < s + c) :
    (L.filter fun g => d ∣ 2*g).card ≤ c := by
  have h := half_count ((range c).image (· + s)) L (fun g hg k hk => by
    obtain ⟨l, r⟩ := hK g hg k hk
    exact mem_image.mpr ⟨k - s, mem_range.mpr (by omega), show k - s + s = k by omega⟩)
  exact h.trans (card_image_le.trans (card_range c).le)

/-- Any selected step has at most six half-commensurate steps. -/
theorem window_half_six (W : Window x N S M) {d : ℕ} (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (ne : M.Nonempty) :
    (S.filter fun g => d ∣ 2*g).card ≤ 6 := by
  have dp := (W.steps d hd).1
  have hN := window_third W hd deficit small ne
  refine half_window 1 6 (fun g hg k hk => ?_)
  have g0 := (W.steps g hg).1
  have gN := (W.steps g hg).2
  constructor
  · by_contra c
    have k0 : k = 0 := by omega
    subst k0
    omega
  · by_contra c
    have := Nat.mul_le_mul_left d (show 7 ≤ k by omega)
    omega

/-- An eight-hit row has at most five half-commensurate steps: `2g/d ∈ {2,…,6}`. -/
theorem window_half_eight (W : Window x N S M) {d : ℕ} (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (eight : (inside M d).card = 8) :
    (S.filter fun g => d ∣ 2*g).card ≤ 5 := by
  have dp := (W.steps d hd).1
  obtain ⟨a, ha, -, -, -⟩ := far_pair (h := 7) dp (by omega)
  have ne : M.Nonempty := ⟨a, (mem_filter.mp ha).1⟩
  have hN := window_third W hd deficit small ne
  have sp := row_span W (h := 7) dp (by omega)
  refine half_window 2 5 (fun g hg k hk => ?_)
  have gN := (W.steps g hg).2
  have g3 := window_third W hg deficit small ne
  constructor
  · by_contra c
    have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
    omega
  · by_contra c
    have := Nat.mul_le_mul_left d (show 7 ≤ k by omega)
    omega

/-- A seven-hit row has at most four half-commensurate steps: `2g/d ∈ {2,…,5}`. -/
theorem window_half_seven (W : Window x N S M) {d : ℕ} (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (seven : (inside M d).card = 7) :
    (S.filter fun g => d ∣ 2*g).card ≤ 4 := by
  have dp := (W.steps d hd).1
  obtain ⟨a, ha, -, -, -⟩ := far_pair (h := 6) dp (by omega)
  have ne : M.Nonempty := ⟨a, (mem_filter.mp ha).1⟩
  obtain ⟨a0, l, r⟩ := base W ne
  have up := span (cover_of W l r) hd
  rw [seven] at up
  have sp := row_span W (h := 6) dp (by omega)
  refine half_window 2 4 (fun g hg k hk => ?_)
  have gN := (W.steps g hg).2
  have g3 := window_third W hg deficit small ne
  constructor
  · by_contra c
    have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
    omega
  · by_contra c
    have := Nat.mul_le_mul_left d (show 6 ≤ k by omega)
    omega

/-- A row with five or six hits has at most three half-commensurate steps. -/
theorem window_half_five_six (W : Window x N S M) {e : ℕ} (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16)
    (mid : (inside M e).card = 5 ∨ (inside M e).card = 6) :
    (S.filter fun g => e ∣ 2*g).card ≤ 3 := by
  have ep := (W.steps e he).1
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (inside M e).card by omega)
  have ne : M.Nonempty := ⟨a, (mem_filter.mp ha).1⟩
  obtain ⟨a0, l, r⟩ := base W ne
  have up := span (cover_of W l r) he
  have lo : 3*N ≤ 7*e ∧ 4*e < 3*N := by
    rcases mid with m | m
    · have sp := row_span W (h := 4) ep (by omega)
      rw [m] at up
      omega
    · have sp := row_span W (h := 5) ep (by omega)
      rw [m] at up
      omega
  by_cases two : 2*e ≤ N
  · refine half_window 2 3 (fun g hg k hk => ?_)
    have gN := (W.steps g hg).2
    have g3 := window_third W hg deficit small ne
    constructor
    · by_contra c
      have := Nat.mul_le_mul_left e (show k ≤ 1 by omega)
      omega
    · by_contra c
      have := Nat.mul_le_mul_left e (show 5 ≤ k by omega)
      omega
  · refine half_window 1 3 (fun g hg k hk => ?_)
    have g0 := (W.steps g hg).1
    have gN := (W.steps g hg).2
    constructor
    · by_contra c
      have k0 : k = 0 := by omega
      subst k0
      omega
    · by_contra c
      have := Nat.mul_le_mul_left e (show 4 ≤ k by omega)
      omega

/-! ## The eight-hit minimum -/

/-- In a deficient family with at most sixteen steps, an eight-hit row is the smallest step.
A smaller step would put one of its multiples in each of the seven gaps, so the fifteen marks
would all lie on two lattices; then every step is half-commensurate with one of them or equals
`N`, which leaves room for at most `6 + 6 + 1 = 13` steps. -/
theorem window_eight_minimum (W : Window x N S M) {d f : ℕ} (hd : d ∈ S) (hf : f ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (eight : (inside M d).card = 8) :
    d ≤ f := by
  classical
  by_contra lt
  have flt : f < d := by omega
  have dp := (W.steps d hd).1
  have fp := (W.steps f hf).1
  obtain ⟨a, ha, b, hb, ab⟩ := far_pair (h := 7) dp (by omega)
  have haM := (mem_filter.mp ha).1
  have hbM := (mem_filter.mp hb).1
  obtain ⟨ca, hca⟩ := (mem_filter.mp ha).2
  let z : ℕ → ℕ := fun i => f * ((a + d*i) / f + 1)
  have zlo : ∀ i, a + d*i < z i := fun i => Nat.lt_mul_div_succ (a + d*i) fp
  have zhi : ∀ i, z i < a + d*(i+1) := by
    intro i
    have h0 := Nat.mul_div_le (a + d*i) f
    show f * ((a + d*i) / f + 1) < a + d*(i+1)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add d i 1, Nat.mul_one]
    omega
  have znd : ∀ i, ¬ d ∣ z i := by
    intro i ⟨c, hc⟩
    have l := zlo i
    have r := zhi i
    rw [hc, hca, ← Nat.mul_add] at l
    rw [hc, hca, ← Nat.mul_add] at r
    have := lt_of_mul_lt' l
    have := lt_of_mul_lt' r
    omega
  have zmono : ∀ i j, i < j → z i < z j := by
    intro i j ij
    have h1 := zhi i
    have h2 := zlo j
    have h3 := Nat.mul_le_mul_left d (show i + 1 ≤ j by omega)
    omega
  have zmem : ∀ i, i < 7 → z i ∈ M := by
    intro i hi
    have h1 := zhi i
    have h2 := Nat.mul_le_mul_left d (show i + 1 ≤ 7 by omega)
    have h3 := zlo i
    exact mem_between W hf haM hbM (by omega) (by omega) (dvd_mul_right _ _)
  have Tcard : ((range 7).image z).card = 7 := by
    rw [card_image_of_injOn, card_range]
    intro i _ j _ e
    rcases Nat.lt_or_ge i j with l | l
    · have := zmono i j l
      omega
    · rcases Nat.lt_or_ge j i with l' | l'
      · have := zmono j i l'
        omega
      · omega
  have Tsub : (range 7).image z ⊆ outside M d := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨zmem i (mem_range.mp hi), znd i⟩
  have total : (inside M d).card + (outside M d).card = M.card :=
    card_filter_add_card_filter_not (fun m => d ∣ m)
  have o7 := card_le_card Tsub
  rw [Tcard] at o7
  have Seq : S.card = 16 := by omega
  have Teq : (range 7).image z = outside M d := eq_of_subset_of_card_le Tsub (by omega)
  have cover : ∀ m ∈ M, d ∣ m ∨ f ∣ m ∨ m ∈ (∅ : Finset ℕ) := by
    intro m hm
    by_cases h : d ∣ m
    · exact .inl h
    · have hm' : m ∈ outside M d := mem_filter.mpr ⟨hm, h⟩
      rw [← Teq] at hm'
      obtain ⟨i, _, rfl⟩ := mem_image.mp hm'
      exact .inr (.inl (dvd_mul_right _ _))
  have ne : M.Nonempty := ⟨a, haM⟩
  have sub : S ⊆ ((S.filter fun g => d ∣ 2*g) ∪ (S.filter fun g => f ∣ 2*g)) ∪ {N} := by
    intro g hg
    have gN := (W.steps g hg).2
    by_cases hN : g = N
    · exact mem_union_right _ (mem_singleton.mpr hN)
    obtain ⟨u, dv, lo, hi⟩ := three_hits W ne hg (by omega)
    rcases forcing W cover hg dv lo hi with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg, h⟩))
    · simp at h
  have cd := window_half_six W hd deficit small ne
  have cf := window_half_six W hf deficit small ne
  have c1 := card_union_le ((S.filter fun g => d ∣ 2*g) ∪ (S.filter fun g => f ∣ 2*g)) {N}
  have c2 := card_union_le (S.filter fun g => d ∣ 2*g) (S.filter fun g => f ∣ 2*g)
  have c3 := card_le_card sub
  rw [card_singleton] at c1
  omega

/-! ## The 13-mark pair shapes -/

/-- Shapes (8,5) and (8,6): at most nine steps avoid threading through `Y`. -/
theorem window_pair_wall_eight (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (Y : Finset ℕ)
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (eight : (inside M d).card = 8)
    (mid : (inside M e).card = 5 ∨ (inside M e).card = 6) :
    ∃ T ⊆ S, (∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) ∧
      S.card ≤ 9 + T.card := by
  obtain ⟨T, sub, prop, le⟩ := window_pair_ledger W Y cover
  have c1 := window_half_eight W hd deficit small eight
  have c2 := window_half_five_six W he deficit small mid
  exact ⟨T, sub, prop, by omega⟩

/-- Shape (7,6): at most eight steps avoid threading through `Y`. -/
theorem window_pair_wall_seven (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (Y : Finset ℕ)
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (seven : (inside M d).card = 7)
    (six : (inside M e).card = 6) :
    ∃ T ⊆ S, (∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) ∧
      S.card ≤ 8 + T.card := by
  obtain ⟨T, sub, prop, le⟩ := window_pair_ledger W Y cover
  have c1 := window_half_seven W hd deficit small seven
  have c2 := window_half_five_six W he deficit small (.inr six)
  exact ⟨T, sub, prop, by omega⟩

/-! ## The neck

The single statement that would close the three 13-mark pairs: a bound on the steps threaded
through the two outside marks. Stated as a hypothesis, it gives fifteen steps at most, so the
pair cannot carry the sixteen that `window_fifteen` and the single-anchor residual force. -/

/-- The neck for shapes (8,5) and (8,6): six threaded steps at most leave at most fifteen steps. -/
theorem window_pair_neck_eight (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (Y : Finset ℕ)
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (eight : (inside M d).card = 8)
    (mid : (inside M e).card = 5 ∨ (inside M e).card = 6)
    (neck : ∀ T ⊆ S, (∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) →
      T.card ≤ 6) :
    S.card ≤ 15 := by
  obtain ⟨T, sub, prop, le⟩ := window_pair_wall_eight W hd he deficit small Y cover eight mid
  have := neck T sub prop
  omega

/-- The neck for shape (7,6): seven threaded steps at most leave at most fifteen steps. -/
theorem window_pair_neck_seven (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (Y : Finset ℕ)
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (seven : (inside M d).card = 7)
    (six : (inside M e).card = 6)
    (neck : ∀ T ⊆ S, (∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) →
      T.card ≤ 7) :
    S.card ≤ 15 := by
  obtain ⟨T, sub, prop, le⟩ := window_pair_wall_seven W hd he deficit small Y cover seven six
  have := neck T sub prop
  omega

/-! ## Two outside marks: at most six threaded steps

Let the outside marks be `y1 < y2`. A threaded step meets `Y` at one or both marks.

* `window_both_marks_two`: at most two steps meet both marks. Such a step divides
  `D = y2 - y1` with `D ∈ {g, 2g, 3g}`, and `D = g` and `D = 3g'` cannot both happen because
  `g < N ≤ 3g'`.
* `window_single_point_two`: at most two steps meet `Y` only at a given mark `y`. Such a step is
  a forward end (`y - g` is not a hit), a backward end (`y + g` is not a hit) or a mirror (both
  are hits). Two ends of one direction sit on opposite lattices, forward and backward ends never
  share a mark, two mirrors sit on opposite lattices, and an end and a mirror never share a mark
  (otherwise `g - f` or `2g - f` is a short common multiple of the two lattices).
* `window_threaded_six`: hence at most `2 + 2 + 2 = 6` threaded steps.
* `window_pair_eight_closed`, `window_pair_seven_closed`: the neck holds, so each 13-mark pair
  shape carries at most fifteen steps.
-/

/-- The step `g` meets `Y` inside the window only at the mark `y`. -/
structure SingleAt (x : ℝ) (N : ℕ) (Y : Finset ℕ) (g y : ℕ) : Prop where
  mem : y ∈ Y
  dvd : g ∣ y
  lo : x < y
  hi : (y : ℝ) < x + 3*N
  only : ∀ u ∈ Y, g ∣ u → x < u → (u : ℝ) < x + 3*N → u = y

/-- What a threaded step that meets `Y` only at `y` looks like near `y`. -/
structure SingleProfile (x : ℝ) (N d e y g : ℕ) : Prop where
  pos : 0 < g
  lt : g < N
  third : N ≤ 3*g
  nd : ¬ d ∣ 2*g
  ne : ¬ e ∣ 2*g
  ylo : x < y
  yhi : (y : ℝ) < x + 3*N
  dvd : g ∣ y
  low : (y : ℝ) ≤ x + 3*g
  high : x + 3*N ≤ (y : ℝ) + 3*g
  lat : ∀ u : ℕ, g ∣ u → x < u → (u : ℝ) < x + 3*N → u ≠ y → d ∣ u ∨ e ∣ u

private theorem step_gap {X a b t : ℕ} (e : b = a + t) (h1 : X ∣ a) (h2 : X ∣ b) : X ∣ t :=
  (Nat.dvd_add_iff_right h1).mpr (by rw [← e]; exact h2)

private theorem iff_swap {P Q : Prop} (h : Q ↔ ¬ P) : P ↔ ¬ Q :=
  ⟨fun hp hq => h.mp hq hp, fun hq => Classical.byContradiction fun hp => hq (h.mpr hp)⟩

private theorem no_three {P Q R : Prop} (h1 : P ↔ ¬ Q) (h2 : P ↔ ¬ R) (h3 : Q ↔ ¬ R) :
    False := by
  tauto

/-- Under `c ≤ 1`, no positive common multiple of the two lattices is shorter than `3N/2`. -/
private theorem two_common (W : Window x N S M) (ne : M.Nonempty) {d e : ℕ} (hd : d ∈ S)
    (common : ∀ u ∈ M, ∀ v ∈ M, d ∣ u → e ∣ u → d ∣ v → e ∣ v → u = v)
    {δ : ℕ} (pos : 0 < δ) (bnd : 2*δ < 3*N) (hdδ : d ∣ δ) (heδ : e ∣ δ) : False := by
  obtain ⟨a, l, r⟩ := base W ne
  have h1 := Nat.lt_mul_div_succ a pos
  have h0 := Nat.mul_div_le a δ
  generalize a / δ = q at h1 h0
  have h3 : δ * (q + 1) + δ + 1 ≤ a + 3*N := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have lo : x < ((δ * (q + 1) : ℕ) : ℝ) := by
    have h2 : ((a + 1 : ℕ) : ℝ) ≤ ((δ * (q + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2 ⊢
    linarith
  have hi : ((δ * (q + 1) + δ : ℕ) : ℝ) < x + 3*N := by
    have h4 := (Nat.cast_le (α := ℝ)).mpr h3
    push_cast at h4 ⊢
    linarith
  have d0 : (0:ℝ) ≤ δ := Nat.cast_nonneg δ
  have du : d ∣ δ * (q + 1) := dvd_trans hdδ (dvd_mul_right δ _)
  have eu : e ∣ δ * (q + 1) := dvd_trans heδ (dvd_mul_right δ _)
  have mu : δ * (q + 1) ∈ M :=
    (W.marks _).mpr ⟨lo, by push_cast at hi ⊢; linarith, d, hd, du⟩
  have mv : δ * (q + 1) + δ ∈ M :=
    (W.marks _).mpr ⟨by push_cast at lo ⊢; linarith, hi, d, hd, Nat.dvd_add du hdδ⟩
  have := common _ mu _ mv du eu (Nat.dvd_add du hdδ) (Nat.dvd_add eu heδ)
  omega

private theorem single_lat (W : Window x N S M) {d e g y : ℕ} {Y : Finset ℕ}
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (hg : g ∈ S) (sg : SingleAt x N Y g y) :
    ∀ u : ℕ, g ∣ u → x < u → (u : ℝ) < x + 3*N → u ≠ y → d ∣ u ∨ e ∣ u := by
  intro u dv lo hi hne
  rcases cover u ((W.marks u).mpr ⟨lo, hi, g, hg, dv⟩) with h | h | h
  · exact .inl h
  · exact .inr h
  · exact (hne (sg.only u h dv lo hi)).elim

private theorem single_low (W : Window x N S M) {g y : ℕ} {Y : Finset ℕ} (hg : g ∈ S)
    (th : Threaded x N Y g) (sg : SingleAt x N Y g y) : (y : ℝ) ≤ x + 3*g := by
  have g0 := (W.steps g hg).1
  have hx := W.left
  have yhi := sg.hi
  have gpos : (0:ℝ) < g := by exact_mod_cast g0
  by_contra c
  rw [not_le] at c
  have le : 3*g ≤ y := by
    have : ((3*g : ℕ) : ℝ) ≤ y := by push_cast; linarith
    exact_mod_cast this
  have hu : ((y - 3*g : ℕ) : ℝ) + 3*g = y := by
    exact_mod_cast (show y - 3*g + 3*g = y by omega)
  have dv : g ∣ y - 3*g := (Nat.dvd_add_iff_right (dvd_mul_left g 3)).mpr
    (by rw [show 3*g + (y - 3*g) = y by omega]; exact sg.dvd)
  have lo : x < ((y - 3*g : ℕ) : ℝ) := by linarith
  have hi : ((y - 3*g : ℕ) : ℝ) + 2*g < x + 3*N := by linarith
  rcases th _ dv lo hi with h | h | h
  · have := sg.only _ h dv lo (by linarith)
    omega
  · have := sg.only _ h (Nat.dvd_add dv (dvd_refl g)) (by push_cast; linarith)
      (by push_cast; linarith)
    omega
  · have := sg.only _ h (Nat.dvd_add dv (dvd_mul_left g 2)) (by push_cast; linarith)
      (by push_cast; linarith)
    omega

private theorem single_high (W : Window x N S M) {g y : ℕ} {Y : Finset ℕ} (hg : g ∈ S)
    (th : Threaded x N Y g) (sg : SingleAt x N Y g y) : x + 3*N ≤ (y : ℝ) + 3*g := by
  have g0 := (W.steps g hg).1
  have gpos : (0:ℝ) < g := by exact_mod_cast g0
  have ylo := sg.lo
  by_contra c
  rw [not_le] at c
  have dv : g ∣ y + g := Nat.dvd_add sg.dvd (dvd_refl g)
  rcases th (y + g) dv (by push_cast; linarith) (by push_cast; linarith) with h | h | h
  · have := sg.only _ h dv (by push_cast; linarith) (by push_cast; linarith)
    omega
  · have := sg.only _ h (Nat.dvd_add dv (dvd_refl g)) (by push_cast; linarith)
      (by push_cast; linarith)
    omega
  · have := sg.only _ h (Nat.dvd_add dv (dvd_mul_left g 2)) (by push_cast; linarith)
      (by push_cast; linarith)
    omega

private theorem profile_of (W : Window x N S M) (deficit : M.card < S.card)
    (small : S.card ≤ 16) (ne : M.Nonempty) {d e g y : ℕ} {Y : Finset ℕ}
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (hg : g ∈ S) (lt : g < N) (nd : ¬ d ∣ 2*g)
    (nE : ¬ e ∣ 2*g) (th : Threaded x N Y g) (sg : SingleAt x N Y g y) :
    SingleProfile x N d e y g :=
  ⟨(W.steps g hg).1, lt, window_third W hg deficit small ne, nd, nE, sg.lo, sg.hi, sg.dvd,
    single_low W hg th sg, single_high W hg th sg, single_lat W cover hg sg⟩

private theorem up_hit {d e y g k : ℕ} (P : SingleProfile x N d e y g) (k0 : 0 < k)
    (hi : (y : ℝ) + k*g < x + 3*N) : d ∣ y + k*g ∨ e ∣ y + k*g := by
  have g0 : (0:ℝ) ≤ k*g := mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg g)
  have ylo := P.ylo
  have kg := Nat.mul_pos k0 P.pos
  exact P.lat (y + k*g) (Nat.dvd_add P.dvd (dvd_mul_left g k)) (by push_cast; linarith)
    (by push_cast; exact hi) (by omega)

private theorem down_hit {d e y g k : ℕ} (P : SingleProfile x N d e y g) (k0 : 0 < k)
    (hx : 0 ≤ x) (lo : x < (y : ℝ) - k*g) : k*g ≤ y ∧ (d ∣ y - k*g ∨ e ∣ y - k*g) := by
  have g0 : (0:ℝ) ≤ k*g := mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg g)
  have le : k*g ≤ y := by
    have : ((k*g : ℕ) : ℝ) ≤ y := by push_cast; linarith
    exact_mod_cast this
  have kg := Nat.mul_pos k0 P.pos
  have yhi := P.yhi
  refine ⟨le, P.lat (y - k*g) ?_ ?_ ?_ (by omega)⟩
  · exact (Nat.dvd_add_iff_right (dvd_mul_left g k)).mpr
      (by rw [show k*g + (y - k*g) = y by omega]; exact P.dvd)
  · rw [Nat.cast_sub le]
    push_cast
    exact lo
  · rw [Nat.cast_sub le]
    push_cast
    linarith

private theorem up1 {d e y g : ℕ} (P : SingleProfile x N d e y g)
    (hi : (y : ℝ) + g < x + 3*N) : d ∣ y + g ∨ e ∣ y + g := by
  simpa using up_hit (k := 1) P one_pos (by simpa using hi)

private theorem up2 {d e y g : ℕ} (P : SingleProfile x N d e y g)
    (hi : (y : ℝ) + 2*g < x + 3*N) : d ∣ y + 2*g ∨ e ∣ y + 2*g :=
  up_hit (k := 2) P (by norm_num) (by push_cast; exact hi)

private theorem down1 {d e y g : ℕ} (P : SingleProfile x N d e y g) (hx : 0 ≤ x)
    (lo : x < (y : ℝ) - g) : g ≤ y ∧ (d ∣ y - g ∨ e ∣ y - g) := by
  simpa using down_hit (k := 1) P one_pos hx (by simpa using lo)

private theorem down2 {d e y g : ℕ} (P : SingleProfile x N d e y g) (hx : 0 ≤ x)
    (lo : x < (y : ℝ) - 2*g) : 2*g ≤ y ∧ (d ∣ y - 2*g ∨ e ∣ y - 2*g) :=
  down_hit (k := 2) P (by norm_num) hx (by push_cast; exact lo)

/-! ### Arithmetic cores -/

/-- Two ends of one direction lie on opposite lattices. -/
private theorem core_ends {d e N δ pa pb : ℕ} (la : d ∣ pa ∨ e ∣ pa) (lb : d ∣ pb ∨ e ∣ pb)
    (r : ∀ X, X ∣ pa → X ∣ pb → X ∣ δ) (pos : 0 < δ) (sm : 4*δ < N) (hd3 : N ≤ 3*d)
    (he3 : N ≤ 3*e) : (d ∣ pa ↔ ¬ d ∣ pb) := by
  constructor
  · intro ha hb
    have := Nat.le_of_dvd pos (r d ha hb)
    omega
  · intro hb
    by_contra ha
    have := Nat.le_of_dvd pos (r e (la.resolve_left ha) (lb.resolve_left hb))
    omega

/-- Two mirrors lie on opposite lattices. -/
private theorem core_mirrors {d e N s s' δ m1 p1 m2 p2 : ℕ} (lm1 : d ∣ m1 ∨ e ∣ m1)
    (lp1 : d ∣ p1 ∨ e ∣ p1) (lm2 : d ∣ m2 ∨ e ∣ m2) (lp2 : d ∣ p2 ∨ e ∣ p2)
    (s1 : ∀ X, X ∣ m1 → X ∣ p1 → X ∣ s) (ds : ¬ d ∣ s) (es : ¬ e ∣ s)
    (s2 : ∀ X, X ∣ m2 → X ∣ p2 → X ∣ s') (ds' : ¬ d ∣ s') (es' : ¬ e ∣ s')
    (rm : ∀ X, X ∣ m1 → X ∣ m2 → X ∣ δ) (rp : ∀ X, X ∣ p1 → X ∣ p2 → X ∣ δ)
    (pos : 0 < δ) (bnd : 3*δ < 4*N)
    (hc : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False) : (d ∣ m1 ↔ ¬ d ∣ m2) := by
  constructor
  · intro h1 h2
    have ep1 : e ∣ p1 := lp1.resolve_left (fun h => ds (s1 d h1 h))
    have ep2 : e ∣ p2 := lp2.resolve_left (fun h => ds' (s2 d h2 h))
    exact hc δ pos bnd (rm d h1 h2) (rp e ep1 ep2)
  · intro h2
    by_contra h1
    have em1 : e ∣ m1 := lm1.resolve_left h1
    have em2 : e ∣ m2 := lm2.resolve_left h2
    have dp1 : d ∣ p1 := lp1.resolve_right (fun h => es (s1 e em1 h))
    have dp2 : d ∣ p2 := lp2.resolve_right (fun h => es' (s2 e em2 h))
    exact hc δ pos bnd (rp d dp1 dp2) (rm e em1 em2)

/-- An end `g` and a mirror `f` at one mark: the five hits `A, B` (end) and `m, p, q`
(mirror) cannot be placed on two lattices. -/
private theorem core_end_mirror {d e N g f A B m p q : ℕ}
    (lA : d ∣ A ∨ e ∣ A) (lB : d ∣ B ∨ e ∣ B) (lm : d ∣ m ∨ e ∣ m) (lp : d ∣ p ∨ e ∣ p)
    (lq : d ∣ q ∨ e ∣ q)
    (rAB : ∀ X, X ∣ A → X ∣ B → X ∣ g) (rmp : ∀ X, X ∣ m → X ∣ p → X ∣ 2*f)
    (rpq : ∀ X, X ∣ p → X ∣ q → X ∣ f) (rAp : ∀ X, X ∣ A → X ∣ p → X ∣ g - f)
    (rAm : ∀ X, X ∣ A → X ∣ m → X ∣ g + f) (rmq : ∀ X, X ∣ m → X ∣ q → X ∣ 3*f)
    (rBp : ∀ X, X ∣ B → X ∣ p → X ∣ 2*g - f)
    (dg : ¬ d ∣ 2*g) (eg : ¬ e ∣ 2*g) (df : ¬ d ∣ 2*f) (ef : ¬ e ∣ 2*f)
    (fg : f < g) (gN : g < N) (big : 3*N ≤ 3*f + g) (hd3 : N ≤ 3*d) (he3 : N ≤ 3*e)
    (hc : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False) : False := by
  have dg1 : ¬ d ∣ g := fun h => dg (Dvd.dvd.mul_left h 2)
  have eg1 : ¬ e ∣ g := fun h => eg (Dvd.dvd.mul_left h 2)
  have df1 : ¬ d ∣ f := fun h => df (Dvd.dvd.mul_left h 2)
  have ef1 : ¬ e ∣ f := fun h => ef (Dvd.dvd.mul_left h 2)
  have short : ∀ X, N ≤ 3*X → X ∣ g - f → False := fun X hX h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have comb : ∀ X, X ∣ A → X ∣ m → X ∣ q → X ∣ 2*g - f := fun X hA hm hq => by
    have h1 := rAm X hA hm
    have h2 := rmq X hm hq
    have h3 : X ∣ 3*f + (2*g - f) := by
      rw [show 3*f + (2*g - f) = 2*(g + f) by omega]
      exact Dvd.dvd.mul_left h1 2
    exact (Nat.dvd_add_iff_right h2).mpr h3
  have pos : 0 < 2*g - f := by omega
  have bnd : 3*(2*g - f) < 4*N := by omega
  rcases lA with hA | hA <;> rcases lB with hB | hB <;> rcases lm with hm | hm <;>
    rcases lp with hp | hp <;> rcases lq with hq | hq
  all_goals first
    | exact dg1 (rAB _ hA hB)
    | exact eg1 (rAB _ hA hB)
    | exact df (rmp _ hm hp)
    | exact ef (rmp _ hm hp)
    | exact df1 (rpq _ hp hq)
    | exact ef1 (rpq _ hp hq)
    | exact short _ hd3 (rAp _ hA hp)
    | exact short _ he3 (rAp _ hA hp)
    | exact hc _ pos bnd (comb _ hA hm hq) (rBp _ hB hp)
    | exact hc _ pos bnd (rBp _ hB hp) (comb _ hA hm hq)

/-! ### Pairs of one-mark steps at the same mark -/

private theorem pair_fb {d e y a b : ℕ} (Pa : SingleProfile x N d e y a)
    (Pb : SingleProfile x N d e y b) (fa : (y : ℝ) - a ≤ x) (bb : x + 3*N ≤ (y : ℝ) + b) :
    False := by
  have a' : (a : ℝ) < N := by exact_mod_cast Pa.lt
  have b' : (b : ℝ) < N := by exact_mod_cast Pb.lt
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  linarith

private theorem pair_ff {d e y a b : ℕ} (hd3 : N ≤ 3*d) (he3 : N ≤ 3*e)
    (Pa : SingleProfile x N d e y a) (Pb : SingleProfile x N d e y b) (hab : a ≠ b)
    (fa : (y : ℝ) - a ≤ x) (fb : (y : ℝ) - b ≤ x) : (d ∣ y + a ↔ ¬ d ∣ y + b) := by
  have a' : (a : ℝ) < N := by exact_mod_cast Pa.lt
  have b' : (b : ℝ) < N := by exact_mod_cast Pb.lt
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have a4 : 3*N ≤ 4*a := by
    have h := Pa.high
    have : ((3*N : ℕ) : ℝ) ≤ ((4*a : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have b4 : 3*N ≤ 4*b := by
    have h := Pb.high
    have : ((3*N : ℕ) : ℝ) ≤ ((4*b : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have la := up1 Pa (by linarith)
  have lb := up1 Pb (by linarith)
  have aN := Pa.lt
  have bN := Pb.lt
  rcases lt_or_gt_of_ne hab with l | l
  · exact core_ends la lb
      (fun X h1 h2 => step_gap (show y + b = (y + a) + (b - a) by omega) h1 h2)
      (by omega) (by omega) hd3 he3
  · exact iff_swap (core_ends lb la
      (fun X h1 h2 => step_gap (show y + a = (y + b) + (a - b) by omega) h1 h2)
      (by omega) (by omega) hd3 he3)

private theorem pair_bb {d e y a b : ℕ} (hx : 0 ≤ x) (hd3 : N ≤ 3*d) (he3 : N ≤ 3*e)
    (Pa : SingleProfile x N d e y a) (Pb : SingleProfile x N d e y b) (hab : a ≠ b)
    (ba : x < (y : ℝ) - a) (ba' : x + 3*N ≤ (y : ℝ) + a)
    (bb : x < (y : ℝ) - b) (bb' : x + 3*N ≤ (y : ℝ) + b) : (d ∣ y - a ↔ ¬ d ∣ y - b) := by
  have a4 : 3*N ≤ 4*a := by
    have h := Pa.low
    have : ((3*N : ℕ) : ℝ) ≤ ((4*a : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have b4 : 3*N ≤ 4*b := by
    have h := Pb.low
    have : ((3*N : ℕ) : ℝ) ≤ ((4*b : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨ale, la⟩ := down1 Pa hx ba
  obtain ⟨ble, lb⟩ := down1 Pb hx bb
  have aN := Pa.lt
  have bN := Pb.lt
  rcases lt_or_gt_of_ne hab with l | l
  · exact core_ends la lb
      (fun X h1 h2 => step_gap (show y - a = (y - b) + (b - a) by omega) h2 h1)
      (by omega) (by omega) hd3 he3
  · exact iff_swap (core_ends lb la
      (fun X h1 h2 => step_gap (show y - b = (y - a) + (a - b) by omega) h2 h1)
      (by omega) (by omega) hd3 he3)

private theorem pair_mm {d e y a b : ℕ} (hx : 0 ≤ x)
    (hc : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False)
    (Pa : SingleProfile x N d e y a) (Pb : SingleProfile x N d e y b) (hab : a ≠ b)
    (ma : x < (y : ℝ) - a) (ma' : (y : ℝ) + a < x + 3*N)
    (mb : x < (y : ℝ) - b) (mb' : (y : ℝ) + b < x + 3*N) : (d ∣ y - a ↔ ¬ d ∣ y - b) := by
  obtain ⟨ale, lma⟩ := down1 Pa hx ma
  have lpa := up1 Pa ma'
  obtain ⟨ble, lmb⟩ := down1 Pb hx mb
  have lpb := up1 Pb mb'
  have aN := Pa.lt
  have bN := Pb.lt
  rcases lt_or_gt_of_ne hab with l | l
  · exact core_mirrors lma lpa lmb lpb
      (fun X h1 h2 => step_gap (show y + a = (y - a) + 2*a by omega) h1 h2) Pa.nd Pa.ne
      (fun X h1 h2 => step_gap (show y + b = (y - b) + 2*b by omega) h1 h2) Pb.nd Pb.ne
      (fun X h1 h2 => step_gap (show y - a = (y - b) + (b - a) by omega) h2 h1)
      (fun X h1 h2 => step_gap (show y + b = (y + a) + (b - a) by omega) h1 h2)
      (by omega) (by omega) hc
  · exact iff_swap (core_mirrors lmb lpb lma lpa
      (fun X h1 h2 => step_gap (show y + b = (y - b) + 2*b by omega) h1 h2) Pb.nd Pb.ne
      (fun X h1 h2 => step_gap (show y + a = (y - a) + 2*a by omega) h1 h2) Pa.nd Pa.ne
      (fun X h1 h2 => step_gap (show y - b = (y - a) + (a - b) by omega) h2 h1)
      (fun X h1 h2 => step_gap (show y + a = (y + b) + (a - b) by omega) h1 h2)
      (by omega) (by omega) hc)

/-- A forward end and a mirror never share a mark. -/
private theorem pair_fm {d e y g f : ℕ} (hx : 0 ≤ x) (hd3 : N ≤ 3*d) (he3 : N ≤ 3*e)
    (hc : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False)
    (Pg : SingleProfile x N d e y g) (Pf : SingleProfile x N d e y f)
    (fg : (y : ℝ) - g ≤ x) (mf : x < (y : ℝ) - f) (mf' : (y : ℝ) + f < x + 3*N) : False := by
  have g' : (g : ℝ) < N := by exact_mod_cast Pg.lt
  have g0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have flt : (f : ℝ) < g := by linarith
  have lt : f < g := by exact_mod_cast flt
  have big : 3*N ≤ 3*f + g := by
    have h := Pf.high
    have : ((3*N : ℕ) : ℝ) ≤ ((3*f + g : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have lA := up1 Pg (by linarith)
  have lB := up2 Pg (by linarith)
  obtain ⟨fle, lm⟩ := down1 Pf hx mf
  have lp := up1 Pf mf'
  have lq := up2 Pf (by linarith)
  exact core_end_mirror lA lB lm lp lq
    (fun X h1 h2 => step_gap (show y + 2*g = (y + g) + g by omega) h1 h2)
    (fun X h1 h2 => step_gap (show y + f = (y - f) + 2*f by omega) h1 h2)
    (fun X h1 h2 => step_gap (show y + 2*f = (y + f) + f by omega) h1 h2)
    (fun X h1 h2 => step_gap (show y + g = (y + f) + (g - f) by omega) h2 h1)
    (fun X h1 h2 => step_gap (show y + g = (y - f) + (g + f) by omega) h2 h1)
    (fun X h1 h2 => step_gap (show y + 2*f = (y - f) + 3*f by omega) h1 h2)
    (fun X h1 h2 => step_gap (show y + 2*g = (y + f) + (2*g - f) by omega) h2 h1)
    Pg.nd Pg.ne Pf.nd Pf.ne lt Pg.lt big hd3 he3 hc

/-- A backward end and a mirror never share a mark. -/
private theorem pair_bm {d e y g f : ℕ} (hx : 0 ≤ x) (hd3 : N ≤ 3*d) (he3 : N ≤ 3*e)
    (hc : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False)
    (Pg : SingleProfile x N d e y g) (Pf : SingleProfile x N d e y f)
    (bg : x < (y : ℝ) - g) (bg' : x + 3*N ≤ (y : ℝ) + g)
    (mf : x < (y : ℝ) - f) (mf' : (y : ℝ) + f < x + 3*N) : False := by
  have g' : (g : ℝ) < N := by exact_mod_cast Pg.lt
  have g0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have flt : (f : ℝ) < g := by linarith
  have lt : f < g := by exact_mod_cast flt
  have big : 3*N ≤ 3*f + g := by
    have h := Pf.low
    have : ((3*N : ℕ) : ℝ) ≤ ((3*f + g : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨gle, lA⟩ := down1 Pg hx bg
  obtain ⟨g2le, lB⟩ := down2 Pg hx (by linarith)
  have lm := up1 Pf mf'
  obtain ⟨fle, lp⟩ := down1 Pf hx mf
  obtain ⟨f2le, lq⟩ := down2 Pf hx (by linarith)
  exact core_end_mirror lA lB lm lp lq
    (fun X h1 h2 => step_gap (show y - g = (y - 2*g) + g by omega) h2 h1)
    (fun X h1 h2 => step_gap (show y + f = (y - f) + 2*f by omega) h2 h1)
    (fun X h1 h2 => step_gap (show y - f = (y - 2*f) + f by omega) h2 h1)
    (fun X h1 h2 => step_gap (show y - f = (y - g) + (g - f) by omega) h1 h2)
    (fun X h1 h2 => step_gap (show y + f = (y - g) + (g + f) by omega) h1 h2)
    (fun X h1 h2 => step_gap (show y + f = (y - 2*f) + 3*f by omega) h2 h1)
    (fun X h1 h2 => step_gap (show y - f = (y - 2*g) + (2*g - f) by omega) h1 h2)
    Pg.nd Pg.ne Pf.nd Pf.ne lt Pg.lt big hd3 he3 hc

/-! ### The three bounds -/

/-- At most two threaded steps meet both outside marks. -/
theorem window_both_marks_two (W : Window x N S M) (deficit : M.card < S.card)
    (small : S.card ≤ 16) (ne : M.Nonempty) {Y : Finset ℕ} {y1 y2 : ℕ}
    (hY : ∀ m ∈ Y, m = y1 ∨ m = y2) (lt : y1 < y2) (B : Finset ℕ) (sub : B ⊆ S)
    (hB : ∀ g ∈ B, g < N ∧ Threaded x N Y g ∧ g ∣ y1 ∧ g ∣ y2 ∧ x < y1 ∧
      (y2 : ℝ) < x + 3*N) :
    B.card ≤ 2 := by
  have key : ∀ g ∈ B, y2 - y1 = g ∨ y2 - y1 = 2*g ∨ y2 - y1 = 3*g := by
    intro g hg
    obtain ⟨gN, th, h1, h2, lo, hi⟩ := hB g hg
    have g0 := (W.steps g (sub hg)).1
    have dv : g ∣ y2 - y1 := step_gap (show y2 = y1 + (y2 - y1) by omega) h1 h2
    have le : y2 - y1 ≤ 3*g := by
      by_contra c
      have gpos : (0:ℝ) < g := by exact_mod_cast g0
      have c' : ((y1 + g + 2*g : ℕ) : ℝ) < y2 := by
        exact_mod_cast (show y1 + g + 2*g < y2 by omega)
      push_cast at c'
      rcases th (y1 + g) (Nat.dvd_add h1 (dvd_refl g)) (by push_cast; linarith)
        (by push_cast; linarith) with h | h | h
      · rcases hY _ h with e | e <;> omega
      · rcases hY _ h with e | e <;> omega
      · rcases hY _ h with e | e <;> omega
    obtain ⟨k, hk⟩ := dv
    have k1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, Nat.mul_zero] at hk
        omega
      · exact h
    have k3 : k ≤ 3 := by
      by_contra c
      have := Nat.mul_le_mul_left g (show 4 ≤ k by omega)
      omega
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with h | h | h <;> subst h <;> omega
  by_contra big
  rw [not_le] at big
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp big
  have ta := window_third W (sub ha) deficit small ne
  have tb := window_third W (sub hb) deficit small ne
  have tc := window_third W (sub hc) deficit small ne
  have la := (hB a ha).1
  have lb := (hB b hb).1
  have lc := (hB c hc).1
  have ka := key a ha
  have kb := key b hb
  have kc := key c hc
  omega

/-- The one-mark bound with the common-mark condition weakened to: no common multiple `δ` of
the two lattices with `3δ < 4N`. -/
private theorem single_point_gen (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (ne : M.Nonempty) {Y : Finset ℕ}
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y)
    (hcom : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False) (y : ℕ)
    (A : Finset ℕ) (sub : A ⊆ S)
    (hA : ∀ g ∈ A, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g ∧ SingleAt x N Y g y) :
    A.card ≤ 2 := by
  by_contra big
  rw [not_le] at big
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp big
  have hx : 0 ≤ x := by linarith [W.left]
  have hd3 := window_third W hd deficit small ne
  have he3 := window_third W he deficit small ne
  have P : ∀ g ∈ A, SingleProfile x N d e y g := fun g hg => by
    obtain ⟨gN, nd, nE, th, sg⟩ := hA g hg
    exact profile_of W deficit small ne cover (sub hg) gN nd nE th sg
  have Pa := P a ha
  have Pb := P b hb
  have Pc := P c hc
  have kind : ∀ g : ℕ, (y : ℝ) - g ≤ x ∨ (x < (y : ℝ) - g ∧ x + 3*N ≤ (y : ℝ) + g) ∨
      (x < (y : ℝ) - g ∧ (y : ℝ) + g < x + 3*N) := by
    intro g
    rcases le_or_gt ((y : ℝ) - g) x with h | h
    · exact .inl h
    · rcases le_or_gt (x + 3*N) ((y : ℝ) + g) with h' | h'
      · exact .inr (.inl ⟨h, h'⟩)
      · exact .inr (.inr ⟨h, h'⟩)
  rcases kind a with ka | ka | ka
  · have kf : ∀ g : ℕ, SingleProfile x N d e y g → (y : ℝ) - g ≤ x := fun g Pg => by
      rcases kind g with h | h | h
      · exact h
      · exact (pair_fb Pa Pg ka h.2).elim
      · exact (pair_fm hx hd3 he3 hcom Pa Pg ka h.1 h.2).elim
    exact no_three (pair_ff hd3 he3 Pa Pb hab ka (kf b Pb))
      (pair_ff hd3 he3 Pa Pc hac ka (kf c Pc)) (pair_ff hd3 he3 Pb Pc hbc (kf b Pb) (kf c Pc))
  · have kb : ∀ g : ℕ, SingleProfile x N d e y g →
        x < (y : ℝ) - g ∧ x + 3*N ≤ (y : ℝ) + g := fun g Pg => by
      rcases kind g with h | h | h
      · exact (pair_fb Pg Pa h ka.2).elim
      · exact h
      · exact (pair_bm hx hd3 he3 hcom Pa Pg ka.1 ka.2 h.1 h.2).elim
    exact no_three (pair_bb hx hd3 he3 Pa Pb hab ka.1 ka.2 (kb b Pb).1 (kb b Pb).2)
      (pair_bb hx hd3 he3 Pa Pc hac ka.1 ka.2 (kb c Pc).1 (kb c Pc).2)
      (pair_bb hx hd3 he3 Pb Pc hbc (kb b Pb).1 (kb b Pb).2 (kb c Pc).1 (kb c Pc).2)
  · have km : ∀ g : ℕ, SingleProfile x N d e y g →
        x < (y : ℝ) - g ∧ (y : ℝ) + g < x + 3*N := fun g Pg => by
      rcases kind g with h | h | h
      · exact (pair_fm hx hd3 he3 hcom Pg Pa h ka.1 ka.2).elim
      · exact (pair_bm hx hd3 he3 hcom Pg Pa h.1 h.2 ka.1 ka.2).elim
      · exact h
    exact no_three (pair_mm hx hcom Pa Pb hab ka.1 ka.2 (km b Pb).1 (km b Pb).2)
      (pair_mm hx hcom Pa Pc hac ka.1 ka.2 (km c Pc).1 (km c Pc).2)
      (pair_mm hx hcom Pb Pc hbc (km b Pb).1 (km b Pb).2 (km c Pc).1 (km c Pc).2)

/-- At most two threaded steps meet the outside marks only at a given mark `y`. -/
theorem window_single_point_two (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (ne : M.Nonempty) {Y : Finset ℕ}
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y)
    (common : ∀ u ∈ M, ∀ v ∈ M, d ∣ u → e ∣ u → d ∣ v → e ∣ v → u = v) (y : ℕ)
    (A : Finset ℕ) (sub : A ⊆ S)
    (hA : ∀ g ∈ A, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g ∧ SingleAt x N Y g y) :
    A.card ≤ 2 :=
  single_point_gen W hd he deficit small ne cover
    (fun δ p q h1 h2 => two_common W ne hd common p (by omega) h1 h2) y A sub hA

private theorem threaded_hit (W : Window x N S M) (ne : M.Nonempty) {g : ℕ} {Y : Finset ℕ}
    (hg : g ∈ S) (lt : g < N) (th : Threaded x N Y g) :
    ∃ u ∈ Y, g ∣ u ∧ x < u ∧ (u : ℝ) < x + 3*N := by
  obtain ⟨u, dv, lo, hi⟩ := three_hits W ne hg lt
  have g0 : (0:ℝ) ≤ g := Nat.cast_nonneg g
  rcases th u dv lo hi with h | h | h
  · exact ⟨u, h, dv, lo, by linarith⟩
  · exact ⟨u + g, h, Nat.dvd_add dv (dvd_refl g), by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨u + 2*g, h, Nat.dvd_add dv (dvd_mul_left g 2), by push_cast; linarith,
      by push_cast; linarith⟩

private theorem threaded_six_lt (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (ne : M.Nonempty) {Y : Finset ℕ}
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) {y1 y2 : ℕ} (hY : ∀ m ∈ Y, m = y1 ∨ m = y2)
    (lt : y1 < y2) (hcom : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False)
    (T : Finset ℕ) (sub : T ⊆ S)
    (hT : ∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) : T.card ≤ 6 := by
  classical
  let B := T.filter fun g => g ∣ y1 ∧ g ∣ y2 ∧ x < y1 ∧ (y2 : ℝ) < x + 3*N
  let A1 := T.filter fun g => SingleAt x N Y g y1
  let A2 := T.filter fun g => SingleAt x N Y g y2
  have cB : B.card ≤ 2 := window_both_marks_two W deficit small ne hY lt B
    (fun g hg => sub (mem_filter.mp hg).1)
    (fun g hg => by
      obtain ⟨hgT, h⟩ := mem_filter.mp hg
      exact ⟨(hT g hgT).1, (hT g hgT).2.2.2, h⟩)
  have c1 : A1.card ≤ 2 := single_point_gen W hd he deficit small ne cover hcom y1 A1
    (fun g hg => sub (mem_filter.mp hg).1)
    (fun g hg => by
      obtain ⟨hgT, h⟩ := mem_filter.mp hg
      exact ⟨(hT g hgT).1, (hT g hgT).2.1, (hT g hgT).2.2.1, (hT g hgT).2.2.2, h⟩)
  have c2 : A2.card ≤ 2 := single_point_gen W hd he deficit small ne cover hcom y2 A2
    (fun g hg => sub (mem_filter.mp hg).1)
    (fun g hg => by
      obtain ⟨hgT, h⟩ := mem_filter.mp hg
      exact ⟨(hT g hgT).1, (hT g hgT).2.1, (hT g hgT).2.2.1, (hT g hgT).2.2.2, h⟩)
  have cov : T ⊆ B ∪ A1 ∪ A2 := by
    intro g hg
    obtain ⟨gN, -, -, th⟩ := hT g hg
    obtain ⟨u, hu, dv, lo, hi⟩ := threaded_hit W ne (sub hg) gN th
    rcases hY u hu with e | e
    · rw [e] at hu dv lo hi
      by_cases hb : g ∣ y2 ∧ (y2 : ℝ) < x + 3*N
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg, dv, hb.1, lo, hb.2⟩))
      · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg, hu, dv, lo, hi, ?_⟩))
        intro v hv dvv lov hiv
        rcases hY v hv with e' | e'
        · exact e'
        · rw [e'] at dvv hiv
          exact (hb ⟨dvv, hiv⟩).elim
    · rw [e] at hu dv lo hi
      by_cases hb : g ∣ y1 ∧ x < y1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg, hb.1, dv, hb.2, hi⟩))
      · refine mem_union_right _ (mem_filter.mpr ⟨hg, hu, dv, lo, hi, ?_⟩)
        intro v hv dvv lov hiv
        rcases hY v hv with e' | e'
        · rw [e'] at dvv lov
          exact (hb ⟨dvv, lov⟩).elim
        · exact e'
  have k1 := card_le_card cov
  have k2 := card_union_le (B ∪ A1) A2
  have k3 := card_union_le B A1
  omega

/-- The six-step bound under the weakened common-mark condition. -/
private theorem threaded_six_gen (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (ne : M.Nonempty) {Y : Finset ℕ}
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (y1 y2 : ℕ) (hY : ∀ m ∈ Y, m = y1 ∨ m = y2)
    (hcom : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False)
    (T : Finset ℕ) (sub : T ⊆ S)
    (hT : ∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) : T.card ≤ 6 := by
  rcases lt_trichotomy y1 y2 with l | l | l
  · exact threaded_six_lt W hd he deficit small ne cover hY l hcom T sub hT
  · refine threaded_six_lt W hd he deficit small ne cover (y1 := y1) (y2 := y1 + 1)
      (fun m hm => ?_) (by omega) hcom T sub hT
    rcases hY m hm with h | h
    · exact .inl h
    · exact .inl (h.trans l.symm)
  · exact threaded_six_lt W hd he deficit small ne cover (fun m hm => (hY m hm).symm) l
      hcom T sub hT

/-- With the outside marks among `y1, y2` and at most one common mark of the two lattices,
at most six steps are threaded through the outside marks. -/
theorem window_threaded_six (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (ne : M.Nonempty) {Y : Finset ℕ}
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (y1 y2 : ℕ) (hY : ∀ m ∈ Y, m = y1 ∨ m = y2)
    (common : ∀ u ∈ M, ∀ v ∈ M, d ∣ u → e ∣ u → d ∣ v → e ∣ v → u = v)
    (T : Finset ℕ) (sub : T ⊆ S)
    (hT : ∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) : T.card ≤ 6 :=
  threaded_six_gen W hd he deficit small ne cover y1 y2 hY
    (fun δ p q h1 h2 => two_common W ne hd common p (by omega) h1 h2) T sub hT

/-- Shapes (8,5) and (8,6) close: with the outside marks among `y1, y2` and at most one common
mark of the two lattices, the family has at most fifteen steps. -/
theorem window_pair_eight_closed (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (Y : Finset ℕ)
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (eight : (inside M d).card = 8)
    (mid : (inside M e).card = 5 ∨ (inside M e).card = 6) (y1 y2 : ℕ)
    (hY : ∀ m ∈ Y, m = y1 ∨ m = y2)
    (common : ∀ u ∈ M, ∀ v ∈ M, d ∣ u → e ∣ u → d ∣ v → e ∣ v → u = v) :
    S.card ≤ 15 := by
  have ne : M.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (inside M d).card by omega)
    exact ⟨a, (mem_filter.mp ha).1⟩
  exact window_pair_neck_eight W hd he deficit small Y cover eight mid
    (fun T sub prop => window_threaded_six W hd he deficit small ne cover y1 y2 hY common T sub prop)

/-- Shape (7,6) closes: with the outside marks among `y1, y2` and at most one common mark of
the two lattices, the family has at most fifteen steps. -/
theorem window_pair_seven_closed (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (Y : Finset ℕ)
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (seven : (inside M d).card = 7)
    (six : (inside M e).card = 6) (y1 y2 : ℕ) (hY : ∀ m ∈ Y, m = y1 ∨ m = y2)
    (common : ∀ u ∈ M, ∀ v ∈ M, d ∣ u → e ∣ u → d ∣ v → e ∣ v → u = v) :
    S.card ≤ 15 := by
  have ne : M.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (inside M d).card by omega)
    exact ⟨a, (mem_filter.mp ha).1⟩
  exact window_pair_neck_seven W hd he deficit small Y cover seven six
    (fun T sub prop => (window_threaded_six W hd he deficit small ne cover y1 y2 hY common T sub
      prop).trans (by norm_num))

/-! ## From a deficient family to the pair picture

No shape hypotheses: two selected rows that share at most one mark cover at most twelve marks.
The outside marks are whatever is left of `M`, the common-mark condition is the intersection
bound, and the threaded count scales with the number of outside marks. With the eight-hit
minimum this gives the pair cap: two distinct rows cover at most 13 marks, and 13 only with
eight and seven hits sharing two marks. -/

/-- Half-commensurate steps of a row with five to eight hits. -/
private theorem half_le_hits (W : Window x N S M) {d : ℕ} (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (lo : 5 ≤ (inside M d).card) :
    (S.filter fun g => d ∣ 2*g).card + 3 ≤ (inside M d).card ∨
      ((inside M d).card = 5 ∧ (S.filter fun g => d ∣ 2*g).card ≤ 3) := by
  have hi := window_no_nine W hd deficit small
  rcases (show (inside M d).card = 5 ∨ (inside M d).card = 6 ∨ (inside M d).card = 7 ∨
      (inside M d).card = 8 by omega) with h | h | h | h
  · exact .inr ⟨h, window_half_five_six W hd deficit small (.inl h)⟩
  · have := window_half_five_six W hd deficit small (.inr h)
    omega
  · have := window_half_seven W hd deficit small h
    omega
  · have := window_half_eight W hd deficit small h
    omega

/-- Threaded steps are at most three per outside mark (none, two, or six for zero, one or two
outside marks). -/
private theorem threaded_by_marks (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (ne : M.Nonempty) {Y : Finset ℕ}
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) (YM : ∀ m ∈ Y, m ∈ M) (two : Y.card ≤ 2)
    (hcom : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False)
    (T : Finset ℕ) (sub : T ⊆ S)
    (hT : ∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) :
    T.card ≤ 3 * Y.card := by
  rcases (show Y.card = 0 ∨ Y.card = 1 ∨ Y.card = 2 by omega) with h0 | h1 | h2
  · by_contra c
    obtain ⟨g, hg⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨gN, -, -, th⟩ := hT g hg
    obtain ⟨y, hy, -⟩ := threaded_meets W ne (sub hg) gN th
    rw [card_eq_zero.mp h0] at hy
    simp at hy
  · obtain ⟨y, hy⟩ := card_eq_one.mp h1
    have yY : y ∈ Y := by
      rw [hy]
      exact mem_singleton_self y
    have one : ∀ u ∈ Y, u = y := fun u hu => by
      rw [hy, mem_singleton] at hu
      exact hu
    obtain ⟨ylo, yhi, -⟩ := (W.marks y).mp (YM y yY)
    have c2 := single_point_gen W hd he deficit small ne cover hcom y T sub
      (fun g hg => by
        obtain ⟨gN, nd, nE, th⟩ := hT g hg
        obtain ⟨u, hu, dv⟩ := threaded_meets W ne (sub hg) gN th
        have uy := one u hu
        rw [uy] at dv
        exact ⟨gN, nd, nE, th, ⟨yY, dv, ylo, yhi, fun v hv _ _ _ => one v hv⟩⟩)
    omega
  · obtain ⟨a, b, -, hab⟩ := card_eq_two.mp h2
    have c6 := threaded_six_gen W hd he deficit small ne cover a b
      (fun m hm => by
        rw [hab, mem_insert, mem_singleton] at hm
        exact hm) hcom T sub hT
    omega

/-- **No 13-mark pair with at most one common mark.** Two selected rows of a deficient family
that share at most one mark cover at most twelve marks. No shape hypotheses: the outside marks
are the rest of `M`. This covers the shapes (8,6), (8,5), (7,6) and also (7,7) with one common
mark. -/
theorem window_pair_cap_common (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16)
    (inter : (inside M d ∩ inside M e).card ≤ 1) :
    (inside M d ∪ inside M e).card ≤ 12 := by
  classical
  by_contra big
  rw [not_le] at big
  have ui := card_union_add_card_inter (inside M d) (inside M e)
  have bd := window_no_nine W hd deficit small
  have be := window_no_nine W he deficit small
  have ne : M.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (inside M d ∪ inside M e).card by omega)
    rcases mem_union.mp ha with h | h
    · exact ⟨a, (mem_filter.mp h).1⟩
    · exact ⟨a, (mem_filter.mp h).1⟩
  have usub : inside M d ∪ inside M e ⊆ M := fun m hm => by
    rcases mem_union.mp hm with h | h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have cY := card_sdiff_add_card_eq_card usub
  have cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ M \ (inside M d ∪ inside M e) := by
    intro m hm
    by_cases h1 : d ∣ m
    · exact .inl h1
    by_cases h2 : e ∣ m
    · exact .inr (.inl h2)
    refine .inr (.inr (mem_sdiff.mpr ⟨hm, fun h => ?_⟩))
    rcases mem_union.mp h with h | h
    · exact h1 (mem_filter.mp h).2
    · exact h2 (mem_filter.mp h).2
  have common : ∀ u ∈ M, ∀ v ∈ M, d ∣ u → e ∣ u → d ∣ v → e ∣ v → u = v :=
    fun u hu v hv du eu dv ev => card_le_one.mp inter u
      (mem_inter.mpr ⟨mem_filter.mpr ⟨hu, du⟩, mem_filter.mpr ⟨hu, eu⟩⟩) v
      (mem_inter.mpr ⟨mem_filter.mpr ⟨hv, dv⟩, mem_filter.mpr ⟨hv, ev⟩⟩)
  obtain ⟨T, sub, prop, le⟩ := window_pair_ledger W (M \ (inside M d ∪ inside M e)) cover
  have tT := threaded_by_marks W hd he deficit small ne cover (fun m hm => (mem_sdiff.mp hm).1)
    (by omega) (fun δ p q h1 h2 => two_common W ne hd common p (by omega) h1 h2) T sub prop
  have h1 := half_le_hits W hd deficit small (by omega)
  have h2 := half_le_hits W he deficit small (by omega)
  omega

/-- Two eight-hit rows of a deficient family are the same row. -/
theorem window_two_eight (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (ed : (inside M d).card = 8)
    (ee : (inside M e).card = 8) : d = e :=
  le_antisymm (window_eight_minimum W hd he deficit small ed)
    (window_eight_minimum W he hd deficit small ee)

/-- **Pair cap.** Two distinct selected rows of a deficient family cover at most 13 marks, and
13 only when they have eight and seven hits and share exactly two marks. -/
theorem window_pair_cap (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (de : d ≠ e) :
    (inside M d ∪ inside M e).card ≤ 13 ∧
      ((inside M d ∪ inside M e).card = 13 → (inside M d ∩ inside M e).card = 2 ∧
        ((inside M d).card = 8 ∧ (inside M e).card = 7 ∨
          (inside M d).card = 7 ∧ (inside M e).card = 8)) := by
  have ui := card_union_add_card_inter (inside M d) (inside M e)
  have bd := window_no_nine W hd deficit small
  have be := window_no_nine W he deficit small
  have two8 : ¬ ((inside M d).card = 8 ∧ (inside M e).card = 8) := fun h =>
    de (window_two_eight W hd he deficit small h.1 h.2)
  by_cases c : (inside M d ∩ inside M e).card ≤ 1
  · have := window_pair_cap_common W hd he deficit small c
    omega
  · omega

/-! ## The (8,7) pair

`window_pair_cap` leaves one 13-mark shape: an eight-hit row `d` and a seven-hit row `e`
sharing two marks. Here `d < e` (eight-hit minimum), `N ≤ 3d` and `6e < 3N`, so every
positive common multiple of the two lattices is at least `4N/3`. That is all the one-mark
bound needs. The eight-hit row also absorbs the step `N` into its slots: `2g/d = 6` forces
`g = 3d = N`. -/

private theorem far_common {N d e δ : ℕ} (hd3 : N ≤ 3*d) (he6 : e * 6 < 3*N) (de : d < e)
    (pos : 0 < δ) (h1 : d ∣ δ) (h2 : e ∣ δ) : 4*N ≤ 3*δ := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨j, hj⟩ := h2
  by_contra c
  have k3 : k ≤ 3 := by
    by_contra c'
    have := Nat.mul_le_mul_left d (show 4 ≤ k by omega)
    omega
  have j1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, Nat.mul_zero] at hj
      omega
    · exact h
  have j2 : j ≤ 2 := by
    by_contra c'
    have h3 := Nat.mul_le_mul_left e (show 3 ≤ j by omega)
    have h4 := Nat.mul_le_mul_left d k3
    omega
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with h | h | h | h <;>
    rcases (show j = 1 ∨ j = 2 by omega) with h' | h' <;> subst h <;> subst h' <;> omega

/-- An eight-hit row's half-commensurate steps together with `N` number at most five. -/
private theorem half_eight_N (W : Window x N S M) {d : ℕ} (hd : d ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (eight : (inside M d).card = 8) :
    (S.filter fun g => d ∣ 2*g ∨ g = N).card ≤ 5 := by
  have dp := (W.steps d hd).1
  obtain ⟨a, ha, -, -, -⟩ := far_pair (h := 7) dp (by omega)
  have ne : M.Nonempty := ⟨a, (mem_filter.mp ha).1⟩
  have hN := window_third W hd deficit small ne
  have sp := row_span W (h := 7) dp (by omega)
  have sub : S.filter (fun g => d ∣ 2*g ∨ g = N) ⊆
      insert N ((range 4).image fun k => d*(k+2)/2) := by
    intro g hg
    obtain ⟨hgS, h⟩ := mem_filter.mp hg
    have gN := (W.steps g hgS).2
    have g3 := window_third W hgS deficit small ne
    rcases h with ⟨k, hk⟩ | h
    · by_cases k6 : k = 6
      · subst k6
        exact mem_insert.mpr (.inl (by omega))
      · have k2 : 2 ≤ k := by
          by_contra c
          have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
          omega
        have k5 : k ≤ 5 := by
          by_contra c
          have := Nat.mul_le_mul_left d (show 7 ≤ k by omega)
          omega
        refine mem_insert.mpr (.inr (mem_image.mpr ⟨k - 2, mem_range.mpr (by omega), ?_⟩))
        show d * (k - 2 + 2) / 2 = g
        rw [show k - 2 + 2 = k by omega]
        omega
    · exact mem_insert.mpr (.inl h)
  have c1 := card_le_card sub
  have c2 := card_insert_le N ((range 4).image fun k => d*(k+2)/2)
  have c3 : ((range 4).image fun k => d*(k+2)/2).card ≤ 4 :=
    card_image_le.trans (card_range 4).le
  omega

/-- The ledger with `N` charged to the row `d`. -/
private theorem pair_ledger_N (W : Window x N S M) {d e : ℕ} (Y : Finset ℕ)
    (cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ Y) :
    ∃ T ⊆ S, (∀ g ∈ T, g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) ∧
      S.card ≤ (S.filter fun g => d ∣ 2*g ∨ g = N).card + (S.filter fun g => e ∣ 2*g).card +
        T.card := by
  classical
  refine ⟨S.filter fun g => g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g,
    filter_subset _ _, fun g hg => (mem_filter.mp hg).2, ?_⟩
  have sub : S ⊆ ((S.filter fun g => d ∣ 2*g ∨ g = N) ∪ (S.filter fun g => e ∣ 2*g)) ∪
      (S.filter fun g => g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g) := by
    intro g hg
    have gN := (W.steps g hg).2
    by_cases hd : d ∣ 2*g ∨ g = N
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg, hd⟩))
    by_cases he : e ∣ 2*g
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg, he⟩))
    rw [not_or] at hd
    refine mem_union_right _ (mem_filter.mpr ⟨hg, by omega, hd.1, he, ?_⟩)
    unfold Threaded
    intro u dv lo hi
    rcases forcing W cover hg dv lo hi with h | h | h
    · exact (hd.1 h).elim
    · exact (he h).elim
    · exact h
  have c1 := card_union_le
    ((S.filter fun g => d ∣ 2*g ∨ g = N) ∪ (S.filter fun g => e ∣ 2*g))
    (S.filter fun g => g < N ∧ ¬ d ∣ 2*g ∧ ¬ e ∣ 2*g ∧ Threaded x N Y g)
  have c3 := card_union_le (S.filter fun g => d ∣ 2*g ∨ g = N) (S.filter fun g => e ∣ 2*g)
  have c4 := card_le_card sub
  omega

/-- **The (8,7) pair.** An eight-hit row and a seven-hit row of a deficient family cover at
most twelve marks. -/
theorem window_pair_eight_seven (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (eight : (inside M d).card = 8)
    (seven : (inside M e).card = 7) :
    (inside M d ∪ inside M e).card ≤ 12 := by
  classical
  by_contra big
  rw [not_le] at big
  have dp := (W.steps d hd).1
  have ep := (W.steps e he).1
  obtain ⟨a, ha, -, -, -⟩ := far_pair (h := 7) dp (by omega)
  have ne : M.Nonempty := ⟨a, (mem_filter.mp ha).1⟩
  have hd3 := window_third W hd deficit small ne
  have he6 := row_span W (h := 6) ep (by omega)
  have de : d < e := by
    have le := window_eight_minimum W hd he deficit small eight
    rcases Nat.lt_or_ge d e with h | h
    · exact h
    · have eq : d = e := by omega
      subst eq
      omega
  have hcom : ∀ δ : ℕ, 0 < δ → 3*δ < 4*N → d ∣ δ → e ∣ δ → False := fun δ p q h1 h2 => by
    have := far_common hd3 he6 de p h1 h2
    omega
  have usub : inside M d ∪ inside M e ⊆ M := fun m hm => by
    rcases mem_union.mp hm with h | h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have cY := card_sdiff_add_card_eq_card usub
  have cover : ∀ m ∈ M, d ∣ m ∨ e ∣ m ∨ m ∈ M \ (inside M d ∪ inside M e) := by
    intro m hm
    by_cases h1 : d ∣ m
    · exact .inl h1
    by_cases h2 : e ∣ m
    · exact .inr (.inl h2)
    refine .inr (.inr (mem_sdiff.mpr ⟨hm, fun h => ?_⟩))
    rcases mem_union.mp h with h | h
    · exact h1 (mem_filter.mp h).2
    · exact h2 (mem_filter.mp h).2
  obtain ⟨T, sub, prop, le⟩ := pair_ledger_N W (M \ (inside M d ∪ inside M e)) cover
  have tT := threaded_by_marks W hd he deficit small ne cover (fun m hm => (mem_sdiff.mp hm).1)
    (by omega) hcom T sub prop
  have h1 := half_eight_N W hd deficit small eight
  have h2 := window_half_seven W he deficit small seven
  omega

/-- **No 13-mark pair.** Two distinct selected rows of a deficient family of at most sixteen
steps cover at most twelve marks. -/
theorem window_pair_twelve (W : Window x N S M) {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
    (deficit : M.card < S.card) (small : S.card ≤ 16) (de : d ≠ e) :
    (inside M d ∪ inside M e).card ≤ 12 := by
  obtain ⟨c13, eq⟩ := window_pair_cap W hd he deficit small de
  by_contra big
  rw [not_le] at big
  obtain ⟨-, h | h⟩ := eq (by omega)
  · have := window_pair_eight_seven W hd he deficit small h.1 h.2
    omega
  · have := window_pair_eight_seven W he hd deficit small h.2 h.1
    rw [union_comm] at this
    omega

end F3Book

#print axioms F3Book.threaded_meets
#print axioms F3Book.window_pair_ledger
#print axioms F3Book.window_half_six
#print axioms F3Book.window_half_eight
#print axioms F3Book.window_half_seven
#print axioms F3Book.window_half_five_six
#print axioms F3Book.window_eight_minimum
#print axioms F3Book.window_pair_wall_eight
#print axioms F3Book.window_pair_wall_seven
#print axioms F3Book.window_pair_neck_eight
#print axioms F3Book.window_pair_neck_seven
#print axioms F3Book.window_both_marks_two
#print axioms F3Book.window_single_point_two
#print axioms F3Book.window_threaded_six
#print axioms F3Book.window_pair_eight_closed
#print axioms F3Book.window_pair_seven_closed
#print axioms F3Book.window_pair_cap_common
#print axioms F3Book.window_two_eight
#print axioms F3Book.window_pair_cap
#print axioms F3Book.window_pair_eight_seven
#print axioms F3Book.window_pair_twelve

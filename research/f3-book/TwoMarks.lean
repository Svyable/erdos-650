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

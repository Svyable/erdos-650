import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Phase

/-- Multiples in a common integer window must have compatible phases.
No coprimality or magnitude bound on the two strides is needed. -/
theorem commensurate_phase {a b k x y r s : ℤ}
    (hx : a ∣ k+x) (hy : b ∣ k+y) (hr : r*a=s*b) :
    a ∣ s*(y-x) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  refine ⟨r*j-s*i,?_⟩
  calc
    s*(y-x) = s*((k+y)-(k+x)) := by ring
    _ = s*(b*j-a*i) := by rw [hj,hi]
    _ = (s*b)*j-a*(s*i) := by ring
    _ = (r*a)*j-a*(s*i) := by rw [hr]
    _ = a*(r*j-s*i) := by ring

/-- If a complete open window contains fewer than q marks then every
stride represented by its complete menu satisfies L ≤ q*a.
The strict right endpoint is essential for the weak inequality. -/
theorem spacing_lower_bound (G : Finset ℤ) (k L a : ℤ) (q : ℕ)
    (ha : 0<a) (hc : G.card<q)
    (hcover : ∀ z : ℤ, k<z → z<k+L → a∣z → z∈G) :
    L ≤ (q:ℤ)*a := by
  classical
  by_contra! hbad
  let w := k-k%a
  have hm0 := Int.emod_nonneg k (by omega : a≠0)
  have hma := Int.emod_lt_of_pos k ha
  have hwle : w≤k := by dsimp [w]; omega
  have hwgt : k<w+a := by dsimp [w]; omega
  have hw : a∣w := by
    refine ⟨k/a,?_⟩
    dsimp [w]
    have he := Int.emod_add_mul_ediv k a
    omega
  have hcard : (Finset.range q).card ≤ G.card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => w+((i:ℤ)+1)*a)
    · intro i hi
      have hit := Finset.mem_range.mp hi
      have hiq : (i:ℤ)+1≤(q:ℤ) := by exact_mod_cast (show i+1≤q by omega)
      have hm := mul_le_mul_of_nonneg_right hiq ha.le
      have hi0 : 0≤(i:ℤ)*a := mul_nonneg (by positivity) ha.le
      apply hcover
      · change k < w + ((i : ℤ) + 1) * a
        rw [add_mul,one_mul]
        omega
      · change w + ((i : ℤ) + 1) * a < k + L
        omega
      · exact Int.dvd_add hw (Int.dvd_mul_left _ _)
    · intro i _ j _ he
      change w+((i:ℤ)+1)*a=w+((j:ℤ)+1)*a at he
      have hij : (i:ℤ)=(j:ℤ) := by
        rcases lt_trichotomy (i:ℤ) (j:ℤ) with h|h|h
        · have hh := mul_lt_mul_of_pos_right (show (i:ℤ)+1<(j:ℤ)+1 by omega) ha
          omega
        · exact h
        · have hh := mul_lt_mul_of_pos_right (show (j:ℤ)+1<(i:ℤ)+1 by omega) ha
          omega
      exact_mod_cast hij
  rw [Finset.card_range] at hcard
  omega

/-- The commensurate phase is a positive bounded integer index when the
two first-cut anchors are ordered in a band of width N. -/
theorem bounded_phase {a b k x y r s N : ℤ} {q : ℕ}
    (ha : 0<a) (hs : 0<s) (hxy : x<y) (hband : y-x<N)
    (hsize : 3*N≤(q:ℤ)*a)
    (hx : a∣k+x) (hy : b∣k+y) (hr : r*a=s*b) :
    ∃ j : ℤ, 0<j ∧ 3*j<(q:ℤ)*s ∧ s*(y-x)=a*j := by
  obtain ⟨j,hj⟩ := commensurate_phase hx hy hr
  have hp : 0<s*(y-x) := mul_pos hs (by omega)
  have hjpos : 0<j := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos ha.le hn
    rw [←hj] at hh
    exact (not_le_of_gt hp) hh
  have hu : a*(3*j)<a*((q:ℤ)*s) := calc
    a*(3*j) = 3*(s*(y-x)) := by rw [hj]; ring
    _ < 3*(s*N) := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left hband hs) (by decide)
    _ = s*(3*N) := by ring
    _ ≤ s*((q:ℤ)*a) := mul_le_mul_of_nonneg_left hsize hs.le
    _ = a*((q:ℤ)*s) := by ring
  refine ⟨j,hjpos,?_,hj⟩
  by_contra! hn
  exact (not_le_of_gt hu) (mul_le_mul_of_nonneg_left hn ha.le)

/-- Actual window adapter: the finite phase disjunction is necessary for
all commensurate first-cut edges. There is no Hall-minimality premise. -/
theorem phase_cut_from_window (G : Finset ℤ) {a b k x y r s N : ℤ}
    {q : ℕ} (ha : 0<a) (hs : 0<s) (hG : G.card<q)
    (hcover : ∀ z : ℤ, k<z → z<k+3*N → a∣z → z∈G)
    (hx0 : 0<x) (hxy : x<y) (hyN : y≤N)
    (hx : a∣k+x) (hy : b∣k+y) (hr : r*a=s*b) :
    ∃ j : ℤ, 0<j ∧ 3*j<(q:ℤ)*s ∧ s*(y-x)=a*j :=
  bounded_phase ha hs hxy (by omega)
    (spacing_lower_bound G k (3*N) a q ha hG hcover) hx hy hr

/-- Two complete progression menus can exist geometrically but cannot
arise from one absolute integer origin. -/
theorem incompatible_pair (k : ℤ) :
    ¬ ((4:ℤ)∣k+1 ∧ (6:ℤ)∣k+2) := by
  rintro ⟨h1,h2⟩
  have hh := commensurate_phase (r:=3) (s:=2) h1 h2 (by decide)
  norm_num at hh

end Erdos650Phase

#print axioms Erdos650Phase.commensurate_phase
#print axioms Erdos650Phase.spacing_lower_bound
#print axioms Erdos650Phase.bounded_phase
#print axioms Erdos650Phase.phase_cut_from_window
#print axioms Erdos650Phase.incompatible_pair

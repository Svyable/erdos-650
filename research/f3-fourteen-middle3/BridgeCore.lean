import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BridgeLab

def pack (B : Int) : List Int → Int
  | [] => 0
  | a :: as => a + B * pack B as

def add : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: add xs ys

def scale (c : Int) (xs : List Int) : List Int := xs.map (c * ·)

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x*y + dot xs ys

theorem pack_add (B : Int) (xs ys : List Int) :
    pack B (add xs ys) = pack B xs + pack B ys := by
  induction xs generalizing ys with
  | nil => simp [add, pack]
  | cons a xs ih =>
    cases ys with
    | nil => simp [add, pack]
    | cons b ys => simp only [add, pack, ih]; ring

theorem pack_scale (B c : Int) (xs : List Int) :
    pack B (scale c xs) = c * pack B xs := by
  induction xs with
  | nil => simp [pack, scale]
  | cons a xs ih =>
    simp only [scale, List.map_cons, pack] at ih ⊢
    rw [ih]
    ring

theorem dot_add (xs ys v : List Int) :
    dot (add xs ys) v = dot xs v + dot ys v := by
  induction xs generalizing ys v with
  | nil => simp [add, dot]
  | cons a xs ih =>
    cases ys with
    | nil => cases v <;> simp [add, dot]
    | cons b ys =>
      cases v with
      | nil => simp [add, dot]
      | cons t v => simp only [add, dot, ih]; ring

theorem dot_scale (c : Int) (xs v : List Int) :
    dot (scale c xs) v = c * dot xs v := by
  induction xs generalizing v with
  | nil => simp [scale, dot]
  | cons a xs ih =>
    cases v with
    | nil => simp [scale, dot]
    | cons t v =>
      simp only [scale, List.map_cons, dot] at ih ⊢
      rw [ih]
      ring

/-- Balanced signed-digit decoding. Bounds are strict, not half-base bounds. -/
theorem pack_zero (B : Int) (hB : 0 < B) (xs : List Int)
    (hb : ∀ d ∈ xs, -B < d ∧ d < B) (hz : pack B xs = 0) :
    ∀ d ∈ xs, d = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hb a (by simp)
    have he : a + B * pack B xs = 0 := hz
    have hp : pack B xs = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · have ht : pack B xs ≤ -1 := by omega
        have hh := mul_le_mul_of_nonneg_left ht hB.le
        nlinarith [ha.2]
      · have ht : 1 ≤ pack B xs := by omega
        have hh := mul_le_mul_of_nonneg_left ht hB.le
        nlinarith [ha.1]
    have az : a = 0 := by simpa [hp] using he
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact az
    · exact ih (fun e he => hb e (List.mem_cons_of_mem _ he)) hp d hd

theorem dot_zero (xs v : List Int) (hz : ∀ d ∈ xs, d = 0) :
    dot xs v = 0 := by
  induction xs generalizing v with
  | nil => simp [dot]
  | cons a xs ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      have ha := hz a (by simp)
      simp only [dot, ha, zero_mul, zero_add]
      exact ih v (fun d hd => hz d (List.mem_cons_of_mem _ hd))

def combine : List (Int × List Int) → List Int
  | [] => []
  | (c,r) :: rs => add (scale c r) (combine rs)

def packedSum (B : Int) (rs : List (Int × List Int)) : Int :=
  (rs.map fun q => q.1 * pack B q.2).sum

def evaluated (v : List Int) (rs : List (Int × List Int)) : List Int :=
  rs.map fun q => q.1 * dot q.2 v

theorem pack_combine (B : Int) (rs : List (Int × List Int)) :
    pack B (combine rs) = packedSum B rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨c,r⟩
    simp only [combine, pack_add, pack_scale, ih, packedSum, List.map_cons, List.sum_cons]

theorem dot_combine (v : List Int) (rs : List (Int × List Int)) :
    dot (combine rs) v = (evaluated v rs).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨c,r⟩
    simp only [combine, dot_add, dot_scale, ih, evaluated, List.map_cons, List.sum_cons]

theorem sum_nonneg (xs : List Int) (hn : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons]
    exact add_nonneg (hn a (by simp)) (ih (fun x hx => hn x (List.mem_cons_of_mem _ hx)))

theorem sum_pos (xs : List Int) (hn : ∀ x ∈ xs, 0 ≤ x)
    (hp : ∃ x ∈ xs, 0 < x) : 0 < xs.sum := by
  induction xs with
  | nil => simp at hp
  | cons a xs ih =>
    rw [List.sum_cons]
    obtain ⟨x,hx,hp⟩ := hp
    rcases List.mem_cons.mp hx with rfl | hx
    · exact add_pos_of_pos_of_nonneg hp (sum_nonneg xs (fun d hd => hn d (List.mem_cons_of_mem _ hd)))
    · exact add_pos_of_nonneg_of_pos (hn a (by simp))
        (ih (fun d hd => hn d (List.mem_cons_of_mem _ hd)) ⟨x,hx,hp⟩)

/-- The packed certificate transports to every integer valuation, not just
the particular base-B valuation used by a numerical checker. -/
theorem packed_transport (B : Int) (rs : List (Int × List Int)) (v : List Int)
    (hB : 0 < B) (hb : ∀ d ∈ combine rs, -B < d ∧ d < B)
    (hz : packedSum B rs = 0) : (evaluated v rs).sum = 0 := by
  rw [← dot_combine]
  apply dot_zero
  apply pack_zero B hB (combine rs) hb
  rwa [pack_combine]

/-- A decoded zero certificate contradicts a valuation making all
weighted rows nonnegative and at least one strictly positive. -/
theorem packed_farkas (B : Int) (rs : List (Int × List Int)) (v : List Int)
    (hB : 0 < B) (hb : ∀ d ∈ combine rs, -B < d ∧ d < B)
    (hz : packedSum B rs = 0)
    (hn : ∀ x ∈ evaluated v rs, 0 ≤ x)
    (hp : ∃ x ∈ evaluated v rs, 0 < x) : False := by
  have h := sum_pos _ hn hp
  rw [packed_transport B rs v hB hb hz] at h
  omega

/-- Dual slack rigidity: any individual nonnegative integer contribution
larger than the entire slack is impossible. -/
theorem term_le_sum (xs : List Int) (hn : ∀ x ∈ xs, 0 ≤ x)
    (x : Int) (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have h := sum_nonneg xs (fun d hd => hn d (List.mem_cons_of_mem _ hd))
      omega
    · have h := ih (fun d hd => hn d (List.mem_cons_of_mem _ hd)) hx
      have ha := hn a (by simp)
      omega

theorem rigid_slack (xs : List Int) (hn : ∀ x ∈ xs, 0 ≤ x)
    (w d : Int) (h : w*d ∈ xs) (hd : 0 ≤ d) (hw : xs.sum < w) : d = 0 := by
  by_contra hne
  have hd1 : 1 ≤ d := by omega
  have hs := sum_nonneg xs hn
  have wp : 0 ≤ w := by omega
  have q := term_le_sum xs hn (w*d) h
  have p := mul_le_mul_of_nonneg_left hd1 wp
  nlinarith

end BridgeLab
#print axioms BridgeLab.pack_zero
#print axioms BridgeLab.packed_transport
#print axioms BridgeLab.packed_farkas
#print axioms BridgeLab.rigid_slack

import F3Book.Fiber456
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! Exact row reduction for the four-by-six grid. No division, floating point,
or trusted search oracle: every rejected prefix is justified by an integer
row-span certificate and positivity or a forced equality. -/
namespace F3Book.Sharp456

open Finset

abbrev Row := Fin 8 → ℤ

def ev (g v : Row) : ℤ := ∑ i, v i * g i

def mix (a b : ℤ) (v w : Row) : Row := fun i => a*v i-b*w i

theorem ev_mix (g v w : Row) (a b : ℤ) :
    ev g (mix a b v w) = a*ev g v-b*ev g w := by
  simp only [ev,mix,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

def rowKey (v : Row) : List ℤ := List.ofFn v

def zeroRow (v : Row) : Bool := decide (∀ i, v i = 0)

def signedRow (v : Row) : Bool :=
  decide (((∀ i, 0 ≤ v i) ∧ ∃ i, 0 < v i) ∨
    ((∀ i, v i ≤ 0) ∧ ∃ i, v i < 0))

def pivot (w : Row) : Option (Fin 8) :=
  (List.finRange 8).find? fun i => decide (w i ≠ 0)

def step (w v : Row) : Row :=
  match pivot w with
  | none => v
  | some i => if w i = 0 then v else mix (w i) (v i) v w

def reduce : List Row → Row → Row
  | [], v => v
  | w::ws, v => reduce ws (step w v)

def zeroEval (g : Row) (B : List Row) : Prop := ∀ w ∈ B, ev g w = 0

theorem ev_step_zero {g w v : Row} (hw : ev g w = 0) (hv : ev g v = 0) :
    ev g (step w v) = 0 := by
  unfold step
  split
  · exact hv
  · split
    · exact hv
    · rw [ev_mix,hw,hv]
      simp

theorem ev_step_inj {g w v u : Row} (hw : ev g w = 0)
    (h : ev g (step w v) = ev g (step w u)) : ev g v = ev g u := by
  unfold step at h
  split at h
  · exact h
  · rename_i i hp
    by_cases hz : w i = 0
    · simpa [hz] using h
    · simp only [hz,if_false,ev_mix,hw,mul_zero,sub_zero] at h
      exact mul_left_cancel₀ hz h

theorem ev_reduce_zero {g : Row} {B : List Row} (hB : zeroEval g B)
    {v : Row} (hv : ev g v = 0) : ev g (reduce B v) = 0 := by
  induction B generalizing v with
  | nil => exact hv
  | cons w ws ih =>
    exact ih (fun r hr => hB r (List.mem_cons_of_mem _ hr))
      (ev_step_zero (hB w (by simp)) hv)

theorem ev_reduce_inj {g : Row} {B : List Row} (hB : zeroEval g B)
    {v u : Row} (h : ev g (reduce B v) = ev g (reduce B u)) :
    ev g v = ev g u := by
  induction B generalizing v u with
  | nil => exact h
  | cons w ws ih =>
    exact ev_step_inj (hB w (by simp))
      (ih (fun r hr => hB r (List.mem_cons_of_mem _ hr)) h)

def extend (B : List Row) (r : Row) : List Row :=
  let v := reduce B r
  if zeroRow v then B else B ++ [v]

def basis (B : List Row) (rows : List Row) : List Row := rows.foldl extend B

theorem basis_zero {g : Row} {B rows : List Row} (hB : zeroEval g B)
    (hr : zeroEval g rows) : zeroEval g (basis B rows) := by
  induction rows generalizing B with
  | nil => exact hB
  | cons r rs ih =>
    apply ih _ (fun w hw => hr w (List.mem_cons_of_mem _ hw))
    intro w hw
    change w ∈ extend B r at hw
    unfold extend at hw
    split at hw
    · exact hB _ hw
    · rcases List.mem_append.mp hw with h | h
      · exact hB _ h
      · simp only [List.mem_singleton] at h
        rw [h]
        exact ev_reduce_zero hB (hr r (by simp))

theorem signed_false {g v : Row} (hg : ∀ i, 0 < g i) (hz : ev g v = 0) :
    signedRow v = false := by
  unfold signedRow
  apply decide_eq_false
  intro h
  rcases h with ⟨hn, i, hi⟩ | ⟨hn, i, hi⟩
  · have hp : 0 < ev g v := by
      unfold ev
      apply Finset.sum_pos'
      · intro j _
        exact mul_nonneg (hn j) (le_of_lt (hg j))
      · exact ⟨i,mem_univ _,mul_pos hi (hg i)⟩
    omega
  · have hp : ev g v < 0 := by
      unfold ev
      have hn' : ∑ j : Fin 8, v j * g j ≤ 0 :=
        Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hn j) (le_of_lt (hg j)))
      have hlt : (∑ j : Fin 8, v j * g j) < ∑ _j : Fin 8, (0 : ℤ) := by
        apply Finset.sum_lt_sum
        · intro j _
          exact mul_nonpos_of_nonpos_of_nonneg (hn j) (le_of_lt (hg j))
        · exact ⟨i,mem_univ _,mul_neg_of_neg_of_pos hi (hg i)⟩
      simpa using hlt
    omega

def sumRow (c : ℕ) : Row := fun i =>
  if i.val<3 then (if i.val<c/6 then 1 else 0) else
    (if i.val-3<c%6 then 1 else 0)

def diffRow (c : ℕ) : Row := fun i =>
  if i.val<3 then (if i.val<c/6 then -1 else 0) else
    (if i.val-3<c%6 then 1 else 0)

def eqRows (G : List ℕ) : List Row :=
  G.tail.map fun c => mix 1 1 (sumRow c) (sumRow (G.headD 0))

def groupRows (gs : List (List ℕ)) : List Row := gs.flatMap eqRows

def cells (gs : List (List ℕ)) : List ℕ := gs.flatten

def reps (gs : List (List ℕ)) : List ℕ := gs.map fun G => G.headD 0

def keys (B : List Row) (f : ℕ → Row) (cs : List ℕ) : List (List ℤ) :=
  cs.map fun c => rowKey (reduce B (f c))

def good (gs : List (List ℕ)) : Bool :=
  let B := basis [] (groupRows gs)
  !(B.any signedRow) &&
    decide (keys B diffRow (cells gs)).Nodup &&
    decide (keys B sumRow (reps gs)).Nodup

structure Valid (g : Row) (gs : List (List ℕ)) : Prop where
  positive : ∀ i, 0 < g i
  eqs : ∀ G ∈ gs, ∀ c ∈ G, ev g (sumRow c) = ev g (sumRow (G.headD 0))
  diff : (cells gs).Nodup
  diffInj : ∀ c ∈ cells gs, ∀ c' ∈ cells gs, ev g (diffRow c) = ev g (diffRow c') → c = c'
  sum : (reps gs).Nodup
  sumInj : ∀ c ∈ reps gs, ∀ c' ∈ reps gs, ev g (sumRow c) = ev g (sumRow c') → c = c'

theorem key_inj {g : Row} {B : List Row} (hB : zeroEval g B)
    {f : ℕ → Row} {cs : List ℕ} (hn : cs.Nodup)
    (hi : ∀ c ∈ cs, ∀ c' ∈ cs, ev g (f c) = ev g (f c') → c = c') :
    (keys B f cs).Nodup := by
  apply hn.map_on
  intro c hc c' hc' h
  exact hi c hc c' hc' (ev_reduce_inj hB (congrArg (ev g) (List.ofFn_injective h)))

theorem Valid.good {g : Row} {gs : List (List ℕ)} (h : Valid g gs) : good gs = true := by
  have hz : zeroEval g (groupRows gs) := by
    intro r hr
    obtain ⟨G,hG,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    rw [ev_mix,h.eqs G hG c (List.mem_of_mem_tail hc)]
    ring
  have hB : zeroEval g (basis [] (groupRows gs)) := basis_zero (by simp [zeroEval]) hz
  have sign : (basis [] (groupRows gs)).any signedRow = false := by
    apply List.any_eq_false.mpr
    intro v hv
    exact signed_false h.positive (hB v hv)
  unfold good
  rw [sign]
  simp [key_inj hB h.diff h.diffInj,key_inj hB h.sum h.sumInj]

/-- Thirteen exact separated cells: this is an abstract witness, not a CRT window. -/
theorem sharp_witness :
    ∃ L R T : Finset ℕ, ∃ E : Finset (ℕ×ℕ),
      L.card=4 ∧ T.card=5 ∧ R.card=6 ∧ E.card=13 ∧
      E ⊆ L ×ˢ R ∧
      (∀ a∈L, ∀ r∈R, a < r) ∧
      (∀ e∈E, e.1+e.2∈T) ∧
      (∀ e∈E, ∀ f∈E, e.2-e.1=f.2-f.1 → e=f) := by
  refine ⟨{1,3,5,11},{20,22,24,30,32,34},{23,25,31,33,35},
    {(11,20),(11,22),(11,24),(5,20),(3,20),(3,22),(1,22),
     (1,24),(5,30),(3,30),(1,30),(1,32),(1,34)},?_⟩
  decide +kernel

#print axioms ev_reduce_inj
#print axioms Valid.good
#print axioms sharp_witness
end F3Book.Sharp456

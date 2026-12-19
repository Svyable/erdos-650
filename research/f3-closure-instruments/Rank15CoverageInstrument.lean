import Lean

namespace Erdos650.Rank15CoverageInstrument

structure Profile where
  left : Nat
  high : Nat
  strict : Bool
  deriving DecidableEq, Repr

def p (l h : Nat) (s : Bool) : Profile := ⟨l, h, s⟩

def profiles : List Profile :=
  (List.range 15).flatMap fun h =>
    (List.range h).drop 1 |>.flatMap fun l => [p l h false, p l h true]

def countClosed (t : Profile) : Bool :=
  let s := if t.strict then 1 else 0
  let target := if t.strict then 15 else 16
  t.left * (t.high - t.left - s) < target ||
    (t.high - t.left) * (15 - t.high) < target

def reflect (t : Profile) : Option Profile :=
  if t.strict && t.left < 2 then none else
    let s := if t.strict then 1 else 0
    some (p (15 - t.high + s) (15 - t.left + s) t.strict)

def listed (xs : List Profile) (t : Profile) : Bool :=
  xs.any fun u => decide (u = t)

def paperCovered (ds : List Profile) (t : Profile) : Bool :=
  countClosed t || listed ds t || (reflect t).any
    (fun u => (t.strict && countClosed u) || listed ds u)

def remaining (ds : List Profile) : List Profile :=
  profiles.filter fun t => !(paperCovered ds t)

/-- An admitted registry row alone is not certificate evidence. These
    arguments are exactly the proof-producing cases a downstream tool must supply. -/
theorem covered_sound (P : Profile → Prop) (ds : List Profile)
    (countSound : ∀ t, countClosed t = true → P t)
    (donorSound : ∀ t, listed ds t = true → P t)
    (mirrorSound : ∀ t u, reflect t = some u → P u → P t)
    (t : Profile) (h : paperCovered ds t = true) : P t := by
  unfold paperCovered at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact countSound t h
    · exact donorSound t h
  · cases hr : reflect t with
    | none => simp [hr, Option.any] at h
    | some u =>
      simp only [hr, Option.any] at h
      apply mirrorSound t u hr
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact countSound u (Bool.and_eq_true_iff.mp h).2
      · exact donorSound u h

theorem all_profiles_sound (P : Profile → Prop) (ds : List Profile)
    (countSound : ∀ t, countClosed t = true → P t)
    (donorSound : ∀ t, listed ds t = true → P t)
    (mirrorSound : ∀ t u, reflect t = some u → P u → P t)
    (h : remaining ds = []) :
    ∀ t, t ∈ profiles → P t := by
  intro t ht
  apply covered_sound P ds countSound donorSound mirrorSound t
  cases hc : paperCovered ds t with
  | true => rfl
  | false =>
    have hm : t ∈ remaining ds := by
      simp [remaining, ht, hc]
    simp [h] at hm

set_option maxRecDepth 4000

def matrix : List Profile :=
  [p 2 10 false, p 2 11 false, p 2 12 false, p 2 13 false,
   p 3 13 true, p 3 9 false, p 4 8 false, p 5 9 true,
   p 6 9 false, p 4 9 false, p 6 11 true, p 4 9 true,
   p 5 9 false, p 6 10 true, p 4 13 true, p 5 13 true,
   p 3 12 false, p 6 12 true, p 5 10 false]

def remainingRepresentatives : List Profile :=
  [p 3 10 false, p 3 11 false, p 4 10 false, p 4 11 true,
   p 4 11 false, p 4 12 true, p 5 11 true]

theorem matrix_size : profiles.length = 182 ∧ matrix.length = 19 := by decide
theorem matrix_gap : (remaining matrix).length = 11 := by decide
theorem missing_seam :
    remaining (matrix ++ (remainingRepresentatives.filter
      (fun t => !(decide (t = p 4 11 false))))) = [p 4 11 false] := by decide
theorem planned_complete : remaining (matrix ++ remainingRepresentatives) = [] := by decide

#print axioms covered_sound
#print axioms all_profiles_sound
#print axioms matrix_size
#print axioms matrix_gap
#print axioms missing_seam
#print axioms planned_complete
end Erdos650.Rank15CoverageInstrument

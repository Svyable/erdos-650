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


/-- Keep a donor only if removing all occurrences exposes a real profile gap. -/
def dropDonor (ds : List Profile) (t : Profile) : List Profile :=
  ds.filter fun u => !(decide (u = t))

def irredundant (ds : List Profile) : Bool :=
  ds.all fun t => !(remaining (dropDonor ds t)).isEmpty

def completeManifest : List Profile := matrix ++ remainingRepresentatives

/-- All 26 representative donors are load-bearing for this plan. This is
    arithmetic on profile registries, not replay or semantic closure. -/
theorem completeManifest_irredundant : irredundant completeManifest = true := by decide

/-- Successful donor jobs from #135 run 50473852490 at head 87245268976c,
    sampled at 12:22 UTC on 2026-12-19. Not a live status assertion. -/
def replayedAtSnapshot : List Profile :=
  matrix ++ [p 3 10 false, p 3 11 false, p 5 11 true]

theorem replayedAtSnapshot_gap :
    remaining replayedAtSnapshot =
      [p 4 10 false, p 4 11 false, p 4 11 true,
       p 5 11 false, p 4 12 true, p 5 12 true] := by decide

theorem omitted_strict_fixed_point :
    remaining (dropDonor completeManifest (p 4 12 true)) = [p 4 12 true] := by decide

#print axioms completeManifest_irredundant
#print axioms replayedAtSnapshot_gap
#print axioms omitted_strict_fixed_point
#print axioms covered_sound
#print axioms all_profiles_sound
#print axioms matrix_size
#print axioms matrix_gap
#print axioms missing_seam
#print axioms planned_complete
end Erdos650.Rank15CoverageInstrument
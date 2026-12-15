/-! Finite and linear arithmetic core of the five-off-anchor exclusion.
The actual-window counting and residue-pair transport are proved in README.md.
No coordinate magnitude cutoff is used by these declarations. -/
namespace Erdos650FiveOffAnchor
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option warningAsError true

def chooseTwo (n : Nat) : Nat := n * (n-1) / 2

def commensurateCap (M h j nu : Nat) : Nat :=
  ((List.range (j+1)).filter fun k =>
    decide (2 ≤ k) && (decide (k%2 = 0) ||
      decide (0 < h ∧ M-1 < (h+1)*k ∧ 3*j+nu ≤ 2*(h+1)*k))).length

def scaleOK (M j nu : Nat) : Bool :=
  if nu = 0 then decide (2*(M-1) < 3*j ∧ 3*j ≤ 2*(M+1))
  else decide (3*j < 2*(M+1) ∧ 2*(M-1) < 3*(j+1))

def candidates (q : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range 6).flatMap fun t =>
    (List.range (t+1)).flatMap fun h =>
      let M := q-1-t
      (List.range (2*(M+1)/3+1)).flatMap fun j =>
        (List.range 2).filterMap fun nu =>
          if 2 ≤ j ∧ scaleOK M j nu = true ∧
              q ≤ commensurateCap M h j nu + (chooseTwo t-chooseTwo h) + nu
          then some (t,h,j,nu) else none

theorem candidates14 :
    candidates 14 = [(5,1,5,1),(5,1,6,0),(5,2,5,1),(5,2,6,0)] := by decide +kernel

theorem candidates15 : candidates 15 = [(5,1,6,1)] := by decide +kernel

theorem candidates16 : candidates 16 = [] := by decide +kernel

theorem tight14 :
    commensurateCap 8 1 5 1 = 3 ∧ commensurateCap 8 1 6 0 = 4 ∧
    commensurateCap 8 2 5 1 = 4 ∧ commensurateCap 8 2 6 0 = 5 := by decide +kernel

theorem tight15 : commensurateCap 9 1 6 1 = 4 := by decide +kernel

/-- A distant extreme pair and two short three-step spans cannot coexist
when all adjacent separations are at least the minimum stride. -/
theorem distinct_five_impossible (a N x1 x2 x3 x4 x5 : Int)
    (_ha : 0 < a) (hN : N < 4*a)
    (h12 : a ≤ x2-x1) (h23 : a ≤ x3-x2)
    (h34 : a ≤ x4-x3) (h45 : a ≤ x5-x4)
    (hspan : N < x5-x1 → 3*N ≤ 2*(x5-x1))
    (hs1 : N < x5-x1 → x4-x1 ≤ N)
    (hs2 : N < x5-x1 → x5-x2 ≤ N) : False := by
  have hlong : N < x5-x1 := by omega
  have h := hspan hlong
  have h1 := hs1 hlong
  have h2 := hs2 hlong
  omega

/-- A distant mixed self/nonself pair would have to be short. -/
theorem distant_mixed_impossible (a N d : Int)
    (hN : N ≤ 3*a) (hd : 3*a ≤ d) (hne : d ≠ 3*a)
    (hs : d ≤ N) : False := by omega

/-- If three distant pairs have matching self-status, two self marks
among the five ranks are impossible. -/
theorem two_self_shape_impossible (s1 s2 s3 s4 s5 : Bool)
    (hcount : (if s1 then 1 else 0 : Nat) + (if s2 then 1 else 0) +
      (if s3 then 1 else 0) + (if s4 then 1 else 0) + (if s5 then 1 else 0) = 2)
    (h14 : s1 = s4) (h25 : s2 = s5) (h15 : s1 = s5) : False := by
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;> simp_all

#print axioms candidates14
#print axioms candidates15
#print axioms candidates16
#print axioms tight14
#print axioms tight15
#print axioms distinct_five_impossible
#print axioms distant_mixed_impossible
#print axioms two_self_shape_impossible
end Erdos650FiveOffAnchor

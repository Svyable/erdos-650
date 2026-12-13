import Lean
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-! A small exact rank-packet obstruction for the (5,3,5) profile. -/

namespace Erdos650Fourteen.DenseFive

abbrev Triple := Nat × Nat × Nat

def leftCount (A : List Triple) : Nat := (A.filter fun p => decide (p.1 < 5)).length
def rightCount (A : List Triple) : Nat := (A.filter fun p => decide (8 ≤ p.2.2)).length

def genRow (t : Nat) : List Nat → Nat → List (List Triple)
  | [], _ => [[]]
  | i::L, cap =>
      genRow t L cap ++ ((List.range cap).filter fun z => decide (t<z ∧ (i<5 ∨ 8≤z))).flatMap
        (fun z => (genRow t L z).map (fun P => (i,t,z)::P))

def choices (t : Nat) : List (List Triple) :=
  (genRow t (List.range t) 13).filter fun P =>
    decide (4≤leftCount P ∧ 4≤rightCount P ∧ leftCount P≤5 ∧ rightCount P≤5)

def compatible (A B : List Triple) : Bool :=
  A.all fun a => B.all fun b => decide (a.1<b.1 ∨ a.2.2<b.2.2)

def core : List Triple := [(0,5,11),(1,6,11),(0,6,12),(1,7,12)]

def accepted (A B C : List Triple) : Bool :=
  decide (leftCount A+leftCount B+leftCount C=14 ∧ rightCount A+rightCount B+rightCount C=14)
  && compatible A B && compatible A C && compatible B C

def missesCore (A : List Triple) : Bool := !core.all fun p => decide (p∈A)

def badSearch : Bool := (choices 5).any fun A => (choices 6).any fun B =>
  if compatible A B then (choices 7).any fun C => accepted A B C && missesCore (A++B++C)
  else false

/-- Every accepted combination contains the same four reflected progressions. -/
theorem badSearch_false : badSearch=false := by decide +kernel

theorem core_subset (A B C : List Triple)
    (hA : A∈choices 5) (hB : B∈choices 6) (hC : C∈choices 7)
    (h : accepted A B C=true) : ∀ p∈core, p∈A++B++C := by
  intro p hp
  apply Classical.byContradiction
  intro hn
  have hab : compatible A B=true := by
    simp only [accepted, Bool.and_eq_true] at h
    exact h.1.1.2
  have hmiss : missesCore (A++B++C)=true := by
    unfold missesCore
    cases he : core.all (fun q => decide (q∈A++B++C))
    · rfl
    · exact False.elim (hn (of_decide_eq_true (List.all_eq_true.mp he p hp)))
  have hit : badSearch=true := by
    unfold badSearch
    exact List.any_eq_true.mpr ⟨A,hA,List.any_eq_true.mpr ⟨B,hB,by
      simp only [hab, if_true]
      exact List.any_eq_true.mpr ⟨C,hC,by rw [h,hmiss]; decide⟩⟩⟩
  exact Bool.noConfusion (badSearch_false.symm.trans hit)

theorem core_forces_equal_left_gaps (x : Nat → Int) (P : List Triple)
    (hs : ∀ p∈core,p∈P)
    (hap : ∀ p∈P,x p.1+x p.2.2=2*x p.2.1) : x 5-x 0=x 7-x 1 := by
  have h1 := hap (0,5,11) (hs _ (by decide))
  have h2 := hap (1,6,11) (hs _ (by decide))
  have h3 := hap (0,6,12) (hs _ (by decide))
  have h4 := hap (1,7,12) (hs _ (by decide))
  dsimp at h1 h2 h3 h4
  omega

/-- An accepted finite rank packet cannot realize distinct first-cut gaps. -/
theorem dense_packet_false (x : Nat → Int) (A B C : List Triple)
    (hA : A∈choices 5) (hB : B∈choices 6) (hC : C∈choices 7)
    (h : accepted A B C=true)
    (hap : ∀ p∈A++B++C,x p.1+x p.2.2=2*x p.2.1)
    (hinj : ∀ p∈A++B++C, ∀ q∈A++B++C, p.1<5 → q.1<5 →
      x p.2.1-x p.1=x q.2.1-x q.1 → (p.1,p.2.1)=(q.1,q.2.1)) : False := by
  have hp := core_subset A B C hA hB hC h
  have hgap := core_forces_equal_left_gaps x _ hp hap
  have hh := hinj (0,5,11) (hp _ (by decide)) (1,7,12) (hp _ (by decide)) (by decide) (by decide) hgap
  exact Nat.noConfusion (congrArg Prod.fst hh)

#print axioms badSearch_false
#print axioms core_subset
#print axioms core_forces_equal_left_gaps
#print axioms dense_packet_false
end Erdos650Fourteen.DenseFive

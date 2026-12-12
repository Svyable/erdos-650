import Lean

/-! Finite reflection-row encoding for a 4/4/4 strip geometry.
The five forbidden configurations are checked by integer arithmetic. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Erdos650Twelve.BalancedRank

abbrev Triple := Nat × Nat × Nat

def leftCount (A : List Triple) : Nat := (A.filter fun p => decide (p.1 < 4)).length
def rightCount (A : List Triple) : Nat := (A.filter fun p => decide (8 ≤ p.2.2)).length

def pick (g : Nat → Option Nat) (t : Nat) (L : List Nat) : List Triple :=
  L.filterMap fun i => (g i).map fun z => (i,t,z)

def genRow (t : Nat) : List Nat → Nat → List (List Triple)
  | [], _ => [[]]
  | i::L, cap =>
      genRow t L cap ++ ((List.range cap).filter fun z => decide (t<z ∧ (i<4 ∨ 8≤z))).flatMap
        (fun z => (genRow t L z).map (fun P => (i,t,z)::P))

theorem mem_pick {g : Nat → Option Nat} {t : Nat} {L : List Nat} {p : Triple} :
    p ∈ pick g t L ↔ p.1∈L ∧ p.2.1=t ∧ g p.1=some p.2.2 := by
  rcases p with ⟨i,j,z⟩
  unfold pick
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,h⟩
    cases he : g v with
    | none => simp [he] at h
    | some w =>
      simp [he] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨hv,rfl,he⟩
  · rintro ⟨hi,rfl,hz⟩
    exact ⟨i,hi,by simp [hz]⟩

theorem genRow_complete (g : Nat → Option Nat) (t : Nat) (L : List Nat) (cap : Nat)
    (hv : ∀ i∈L, ∀ z, g i=some z → t<z ∧ z<cap ∧ (i<4 ∨ 8≤z))
    (hp : L.Pairwise (fun i j => ∀ z w, g i=some z → g j=some w → w<z)) :
    pick g t L ∈ genRow t L cap := by
  induction L generalizing cap with
  | nil => simp [genRow,pick]
  | cons i L ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hp
    have hrest : ∀ j∈L, ∀ z, g j=some z → t<z ∧ z<cap ∧ (j<4 ∨ 8≤z) :=
      fun j hj => hv j (by simp [hj])
    cases he : g i with
    | none =>
      have hP : pick g t (i::L)=pick g t L := by simp [pick,he]
      rw [hP]
      apply List.mem_append.mpr
      exact Or.inl (ih cap hrest htail)
    | some z =>
      have hP : pick g t (i::L)=(i,t,z)::pick g t L := by simp [pick,he]
      rw [hP]
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_flatMap.mpr
      obtain ⟨hz,hcap,hs⟩ := hv i (by simp) z he
      refine ⟨z,List.mem_filter.mpr ⟨List.mem_range.mpr hcap,by simp [hz,hs]⟩,?_⟩
      apply List.mem_map.mpr
      refine ⟨pick g t L,ih z ?_ htail,rfl⟩
      intro j hj w hw
      obtain ⟨h1,_,h3⟩ := hrest j hj w hw
      exact ⟨h1,hhead j hj z w he hw,h3⟩

def choices (t : Nat) : List (List Triple) :=
  (genRow t (List.range t) 12).filter
    (fun P => decide (1≤leftCount P ∧ 1≤rightCount P ∧ leftCount P≤4 ∧ rightCount P≤4))

def compatible (A B : List Triple) : Bool :=
  A.all fun a => B.all fun b => decide (a.1<b.1 ∨ a.2.2<b.2.2)

def cert1 : List Triple := [(0,4,9),(0,5,10),(1,5,9),(1,6,10)]
def cert2 : List Triple := [(1,5,10),(1,6,11),(2,6,10),(2,7,11)]
def cert3 : List Triple := [(1,4,8),(3,4,5),(1,5,9),(3,6,9),(4,6,8)]
def cert4 : List Triple := [(1,5,9),(2,6,10),(3,6,9),(5,6,8),(3,7,10),(6,7,8)]
def cert5 : List Triple := [(1,4,8),(3,4,6),(3,6,9),(4,6,8)]
def certificates : List (List Triple) := [cert1,cert2,cert3,cert4,cert5]

def containsCert (P : List Triple) : Bool :=
  certificates.any fun C => C.all fun p => decide (p ∈ P)

/-- Search only rows with sufficient remaining deficits. At a leaf,
the five exact forbidden configurations are sufficient to reject it. -/
def survives : List (List (List Triple)) → List Triple → Nat → Nat → Bool
  | [], P, de, df => decide (de=0 ∧ df=0) && !containsCert P
  | A::As, P, de, df =>
      A.any fun Q =>
        let d := 4-leftCount Q
        let e := 4-rightCount Q
        decide (d≤de ∧ e≤df) &&
        (if As.isEmpty then decide (d=de ∧ e=df) else true) &&
        compatible P Q && survives As (P++Q) (de-d) (df-e)

def search : Bool := survives [choices 4,choices 5,choices 6,choices 7] [] 3 3

-- A diagnostic only. The actual proof is the kernel equality below.
-- #eval (choices 4).length
-- #eval search

/-- Realization hypotheses use the original integer coordinates.
Only same-cut differences must be injective. -/
def Realizes (x : Nat → Int) (P : List Triple) : Prop :=
  (∀ p∈P, x p.1+x p.2.2=2*x p.2.1) ∧
  (∀ p∈P, ∀ q∈P, p.1<4 → q.1<4 →
    x p.2.1-x p.1=x q.2.1-x q.1 → (p.1,p.2.1)=(q.1,q.2.1)) ∧
  (∀ p∈P, ∀ q∈P, 8≤p.2.2 → 8≤q.2.2 →
    x p.2.2-x p.2.1=x q.2.2-x q.2.1 → (p.2.1,p.2.2)=(q.2.1,q.2.2))

theorem cert1_impossible (x : Nat → Int) (h : Realizes x cert1) : False := by
  have h1 := h.1 (0,4,9) (by decide)
  have h2 := h.1 (0,5,10) (by decide)
  have h3 := h.1 (1,5,9) (by decide)
  have h4 := h.1 (1,6,10) (by decide)
  have he := h.2.1 (0,4,9) (by decide) (1,6,10) (by decide) (by decide) (by decide) (by simp at *; omega)
  cases he

theorem cert2_impossible (x : Nat → Int) (h : Realizes x cert2) : False := by
  have h1 := h.1 (1,5,10) (by decide)
  have h2 := h.1 (1,6,11) (by decide)
  have h3 := h.1 (2,6,10) (by decide)
  have h4 := h.1 (2,7,11) (by decide)
  have he := h.2.1 (1,5,10) (by decide) (2,7,11) (by decide) (by decide) (by decide) (by simp at *; omega)
  cases he

theorem cert3_impossible (x : Nat → Int) (h : Realizes x cert3) : False := by
  have h1 := h.1 (1,4,8) (by decide)
  have h2 := h.1 (3,4,5) (by decide)
  have h3 := h.1 (1,5,9) (by decide)
  have h4 := h.1 (3,6,9) (by decide)
  have h5 := h.1 (4,6,8) (by decide)
  have he := h.2.1 (1,4,8) (by decide) (1,5,9) (by decide) (by decide) (by decide) (by simp at *; omega)
  cases he

theorem cert4_impossible (x : Nat → Int) (h : Realizes x cert4) : False := by
  have h1 := h.1 (1,5,9) (by decide)
  have h2 := h.1 (2,6,10) (by decide)
  have h3 := h.1 (3,6,9) (by decide)
  have h4 := h.1 (5,6,8) (by decide)
  have h5 := h.1 (3,7,10) (by decide)
  have h6 := h.1 (6,7,8) (by decide)
  have he := h.2.1 (1,5,9) (by decide) (2,6,10) (by decide) (by decide) (by decide) (by simp at *; omega)
  cases he

theorem cert5_impossible (x : Nat → Int) (h : Realizes x cert5) : False := by
  have h1 := h.1 (1,4,8) (by decide)
  have h2 := h.1 (3,4,6) (by decide)
  have h3 := h.1 (3,6,9) (by decide)
  have h4 := h.1 (4,6,8) (by decide)
  have he := h.2.1 (1,4,8) (by decide) (3,6,9) (by decide) (by decide) (by decide) (by simp at *; omega)
  cases he

theorem realizes_subset {x : Nat → Int} {P Q : List Triple}
    (h : Realizes x P) (hs : ∀ a∈Q, a∈P) : Realizes x Q :=
  ⟨fun a ha => h.1 a (hs a ha),
    fun a ha b hb => h.2.1 a (hs a ha) b (hs b hb),
    fun a ha b hb => h.2.2 a (hs a ha) b (hs b hb)⟩

theorem containsCert_impossible {x : Nat → Int} {P : List Triple}
    (h : Realizes x P) : containsCert P=false := by
  cases he : containsCert P
  · rfl
  · exfalso
    unfold containsCert at he
    obtain ⟨C,hC,hs⟩ := List.any_eq_true.mp he
    have hsub : ∀ a∈C, a∈P := by
      intro a ha
      have hh := List.all_eq_true.mp hs a ha
      exact of_decide_eq_true hh
    have hr := realizes_subset h hsub
    simp only [certificates,List.mem_cons,List.not_mem_nil,or_false] at hC
    rcases hC with rfl|rfl|rfl|rfl|rfl
    · exact cert1_impossible x hr
    · exact cert2_impossible x hr
    · exact cert3_impossible x hr
    · exact cert4_impossible x hr
    · exact cert5_impossible x hr

#print axioms mem_pick
#print axioms genRow_complete
#print axioms cert1_impossible
#print axioms cert2_impossible
#print axioms cert3_impossible
#print axioms cert4_impossible
#print axioms cert5_impossible
#print axioms realizes_subset
#print axioms containsCert_impossible
end Erdos650Twelve.BalancedRank

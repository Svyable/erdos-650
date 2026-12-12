import Init

namespace Erdos650.RankGrid

abbrev Row := Nat × Nat × Nat × Nat

def cell (r : Row) (j : Nat) : Nat :=
  if j=0 then r.1 else if j=1 then r.2.1 else if j=2 then r.2.2.1 else r.2.2.2

def cols := List.range 4

def degree (r : Row) : Nat := (cols.filter (fun j => decide (0<cell r j))).length

def rowOK (r : Row) : Bool :=
  cols.all fun i => cols.all fun j =>
    decide (i<j → 0<cell r i → 0<cell r j → cell r i<cell r j)

/-- Earlier row a, later row b. Sum colors grow on comparable cells;
equal colors force at least one crossed cell absent. -/
def pairOK (a b : Row) : Bool :=
  cols.all fun i => cols.all fun j =>
    decide (0<cell a i → 0<cell b j →
      ((i≤j → cell a i<cell b j) ∧
       (cell a i=cell b j → cell a j=0 ∨ cell b i=0)))

def rowSpace (C : Nat) : List Row :=
  (List.range (C+1)).flatMap fun a =>
    (List.range (C+1)).flatMap fun b =>
      (List.range (C+1)).flatMap fun c =>
        (List.range (C+1)).map fun d => (a,b,c,d)

theorem rowSpace_complete (C : Nat) (r : Row)
    (h : ∀ i, i<4 → cell r i≤C) : r∈rowSpace C := by
  rcases r with ⟨a,b,c,d⟩
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp [cell] at h0 h1 h2 h3
  unfold rowSpace
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩

def rows3x4 : List Row :=
  (rowSpace 4).filter fun r => rowOK r && decide (degree r=3)

def rows4x4 : List Row :=
  (rowSpace 3).filter fun r => rowOK r && decide (2≤degree r ∧ degree r≤3)

def extend (rs : List Row) (g : List Row) : List (List Row) :=
  (rs.filter fun r => g.all fun a => pairOK a r).map fun r => g++[r]

def grids (rs : List Row) : Nat → List (List Row)
  | 0 => [[]]
  | n+1 => (grids rs n).flatMap (extend rs)

/-- Enumeration completeness, proved rather than assumed. -/
theorem append_complete {rs : List Row} {n : Nat} {g : List Row} {r : Row}
    (hg : g∈grids rs n) (hr : r∈rs)
    (hpair : ∀ a∈g, pairOK a r=true) :
    g++[r]∈grids rs (n+1) := by
  unfold grids
  apply List.mem_flatMap.mpr
  refine ⟨g,hg,?_⟩
  unfold extend
  apply List.mem_map.mpr
  exact ⟨r,List.mem_filter.mpr ⟨hr,List.all_eq_true.mpr hpair⟩,rfl⟩

def gridDegree (g : List Row) : Nat := (g.map degree).sum

def pat1 : List Row := [(0,1,0,2),(1,0,2,3),(0,2,3,0),(2,3,0,0)]
def pat2 : List Row := [(0,0,1,2),(0,1,2,0),(1,2,0,3),(2,0,3,0)]

-- The small rank enumeration uses ordinary kernel reduction.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem three_four_no_nine : grids rows3x4 3 = [] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem four_four_nine_patterns :
    (grids rows4x4 4).filter (fun g => decide (9≤gridDegree g)) =
      [pat2,pat1] := by decide

def value (g : List Row) (i j : Nat) : Nat :=
  cell (g.getD i (0,0,0,0)) j

/-- An order-rank grid remembers only the output sum color of each
occupied cell. Realization restores exact additive equations and
injectivity of signed differences. -/
def Realized (g : List Row) (A B C : Nat → Int) : Prop :=
  (∀ i j, i<g.length → j<4 → 0<value g i j →
    A i+B j=C (value g i j-1)) ∧
  (∀ i j k l, i<g.length → k<g.length → j<4 → l<4 →
    0<value g i j → 0<value g k l →
    A i-B j=A k-B l → i=k ∧ j=l)

theorem pattern1_impossible (A B C : Nat→Int) :
    ¬Realized pat1 A B C := by
  intro h
  have h01 := h.1 0 1 (by decide) (by decide) (by decide)
  have h03 := h.1 0 3 (by decide) (by decide) (by decide)
  have h10 := h.1 1 0 (by decide) (by decide) (by decide)
  have h12 := h.1 1 2 (by decide) (by decide) (by decide)
  have h13 := h.1 1 3 (by decide) (by decide) (by decide)
  have h21 := h.1 2 1 (by decide) (by decide) (by decide)
  have h22 := h.1 2 2 (by decide) (by decide) (by decide)
  change A 0+B 1=C 0 at h01
  change A 0+B 3=C 1 at h03
  change A 1+B 0=C 0 at h10
  change A 1+B 2=C 1 at h12
  change A 1+B 3=C 2 at h13
  change A 2+B 1=C 1 at h21
  change A 2+B 2=C 2 at h22
  have he : A 0-B 1=A 1-B 2 := by omega
  have hh := h.2 0 1 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) he
  omega

theorem pattern2_impossible (A B C : Nat→Int) :
    ¬Realized pat2 A B C := by
  intro h
  have h02 := h.1 0 2 (by decide) (by decide) (by decide)
  have h03 := h.1 0 3 (by decide) (by decide) (by decide)
  have h11 := h.1 1 1 (by decide) (by decide) (by decide)
  have h12 := h.1 1 2 (by decide) (by decide) (by decide)
  have h20 := h.1 2 0 (by decide) (by decide) (by decide)
  have h21 := h.1 2 1 (by decide) (by decide) (by decide)
  have h23 := h.1 2 3 (by decide) (by decide) (by decide)
  have h30 := h.1 3 0 (by decide) (by decide) (by decide)
  have h32 := h.1 3 2 (by decide) (by decide) (by decide)
  change A 0+B 2=C 0 at h02
  change A 0+B 3=C 1 at h03
  change A 1+B 1=C 0 at h11
  change A 1+B 2=C 1 at h12
  change A 2+B 0=C 0 at h20
  change A 2+B 1=C 1 at h21
  change A 2+B 3=C 2 at h23
  change A 3+B 0=C 1 at h30
  change A 3+B 2=C 2 at h32
  have he : A 1-B 2=A 2-B 3 := by omega
  have hh := h.2 1 2 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) he
  omega

theorem realized_four_four_capacity {g : List Row} {A B C : Nat→Int}
    (hg : g∈grids rows4x4 4) (hr : Realized g A B C) : gridDegree g≤8 := by
  by_cases h : 9≤gridDegree g
  · have hm : g∈(grids rows4x4 4).filter (fun g => decide (9≤gridDegree g)) := List.mem_filter.mpr ⟨hg,decide_eq_true h⟩
    rw [four_four_nine_patterns] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact False.elim (pattern2_impossible A B C hr)
    · exact False.elim (pattern1_impossible A B C hr)
  · omega

/-- Exact rank model: zero is an absent cell; positive colors are
ordered ranks in the sum inventory. -/
structure RankModel (g : List Row) (A B C : Nat→Int) (m : Nat) : Prop where
  bounded : ∀ i j, i<g.length → j<4 → value g i j≤m
  rowOrder : ∀ i j, i<j → j<g.length → A i<A j
  colOrder : ∀ i j, i<j → j<4 → B i<B j
  sumOrder : ∀ i j, i<j → j<m → C i<C j
  realized : Realized g A B C

theorem color_lt {C : Nat→Int} {m a b : Nat}
    (hC : ∀ i j, i<j → j<m → C i<C j)
    (ha : 0<a) (hb : 0<b) (ha' : a≤m) (_hb' : b≤m)
    (h : C (a-1)<C (b-1)) : a<b := by
  by_cases he : a=b
  · simp [he] at h
  · by_cases hab : a<b
    · exact hab
    · have hc := hC (b-1) (a-1) (by omega) (by omega)
      omega

theorem row_model_ok {g : List Row} {A B C : Nat→Int} {m i : Nat}
    (h : RankModel g A B C m) (hi : i<g.length) :
    rowOK (g.getD i (0,0,0,0))=true := by
  simp only [rowOK,List.all_eq_true,cols,List.mem_range,decide_eq_true_eq]
  intro j hj k hk hjk hpos hpos'
  change 0<value g i j at hpos
  change 0<value g i k at hpos'
  change value g i j<value g i k
  have h1 := h.realized.1 i j hi hj hpos
  have h2 := h.realized.1 i k hi hk hpos'
  have ht := h.colOrder j k hjk hk
  exact color_lt h.sumOrder hpos hpos' (h.bounded i j hi hj) (h.bounded i k hi hk) (by omega)

theorem pair_model_ok {g : List Row} {A B C : Nat→Int} {m a b : Nat}
    (h : RankModel g A B C m) (hab : a<b) (hb : b<g.length) :
    pairOK (g.getD a (0,0,0,0)) (g.getD b (0,0,0,0))=true := by
  have ha : a<g.length := by omega
  simp only [pairOK,List.all_eq_true,cols,List.mem_range,decide_eq_true_eq]
  intro i hi j hj hpos hpos'
  change 0<value g a i at hpos
  change 0<value g b j at hpos'
  change (i≤j → value g a i<value g b j) ∧
    (value g a i=value g b j → value g a j=0 ∨ value g b i=0)
  have h1 := h.realized.1 a i ha hi hpos
  have h2 := h.realized.1 b j hb hj hpos'
  constructor
  · intro hij
    have hAB := h.rowOrder a b hab hb
    have hcol : B i≤B j := by
      by_cases he : i=j
      · simp [he]
      · have := h.colOrder i j (by omega) hj
        omega
    exact color_lt h.sumOrder hpos hpos' (h.bounded a i ha hi) (h.bounded b j hb hj) (by omega)
  · intro he
    by_cases hz : value g a j=0
    · exact Or.inl hz
    · by_cases hz' : value g b i=0
      · exact Or.inr hz'
      · have hdiff : A a-B j=A b-B i := by rw [he] at h1; omega
        have hh := h.realized.2 a j b i ha hb hj hi (by omega) (by omega) hdiff
        omega

def allRows (m : Nat) : List Row := (rowSpace m).filter rowOK

theorem row_model_mem {g : List Row} {A B C : Nat→Int} {m i : Nat}
    (h : RankModel g A B C m) (hi : i<g.length) :
    g.getD i (0,0,0,0)∈allRows m := by
  apply List.mem_filter.mpr
  exact ⟨rowSpace_complete m _ (fun j hj => h.bounded i j hi hj),row_model_ok h hi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_budget_four : ∀ a∈allRows 4, ∀ b∈allRows 4,
    pairOK a b=true → degree a+degree b≤6 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_budget_three : ∀ a∈allRows 3, ∀ b∈allRows 3,
    pairOK a b=true → degree a+degree b≤5 := by decide

set_option maxRecDepth 100000 in
theorem row_cap_three : ∀ a∈allRows 3, degree a≤3 := by decide

set_option maxHeartbeats 4000000 in
theorem rank_three_four_capacity (a b c : Row) (A B C : Nat→Int)
    (h : RankModel [a,b,c] A B C 4) : degree a+degree b+degree c≤8 := by
  have ha : a∈allRows 4 := row_model_mem (i:=0) h (by simp)
  have hb : b∈allRows 4 := row_model_mem (i:=1) h (by simp)
  have hc : c∈allRows 4 := row_model_mem (i:=2) h (by simp)
  have hab : pairOK a b=true := pair_model_ok (a:=0) (b:=1) h (by simp) (by simp)
  have hac : pairOK a c=true := pair_model_ok (a:=0) (b:=2) h (by simp) (by simp)
  have hbc : pairOK b c=true := pair_model_ok (a:=1) (b:=2) h (by simp) (by simp)
  have h1 := pair_budget_four a ha b hb hab
  have h2 := pair_budget_four a ha c hc hac
  have h3 := pair_budget_four b hb c hc hbc
  by_cases hn : degree a+degree b+degree c≤8
  · exact hn
  · have ha3 : degree a=3 := by omega
    have hb3 : degree b=3 := by omega
    have hc3 : degree c=3 := by omega
    have ham : a∈rows3x4 := by
      obtain ⟨hx,hy⟩ := List.mem_filter.mp ha
      exact List.mem_filter.mpr ⟨hx,by simp [hy,ha3]⟩
    have hbm : b∈rows3x4 := by
      obtain ⟨hx,hy⟩ := List.mem_filter.mp hb
      exact List.mem_filter.mpr ⟨hx,by simp [hy,hb3]⟩
    have hcm : c∈rows3x4 := by
      obtain ⟨hx,hy⟩ := List.mem_filter.mp hc
      exact List.mem_filter.mpr ⟨hx,by simp [hy,hc3]⟩
    have hA : [a]∈grids rows3x4 1 := append_complete (rs:=rows3x4) (n:=0) (g:=[]) (r:=a) (by simp [grids]) ham (by simp)
    have hAB : [a,b]∈grids rows3x4 2 := append_complete (rs:=rows3x4) (n:=1) (g:=[a]) (r:=b) hA hbm (by simp [hab])
    have hABC : [a,b,c]∈grids rows3x4 3 := append_complete (rs:=rows3x4) (n:=2) (g:=[a,b]) (r:=c) hAB hcm (by simp [hac,hbc])
    rw [three_four_no_nine] at hABC
    simp at hABC

set_option maxHeartbeats 4000000 in
theorem rank_four_four_capacity (a b c d : Row) (A B C : Nat→Int)
    (h : RankModel [a,b,c,d] A B C 3) : degree a+degree b+degree c+degree d≤8 := by
  have ha : a∈allRows 3 := row_model_mem (i:=0) h (by simp)
  have hb : b∈allRows 3 := row_model_mem (i:=1) h (by simp)
  have hc : c∈allRows 3 := row_model_mem (i:=2) h (by simp)
  have hd : d∈allRows 3 := row_model_mem (i:=3) h (by simp)
  have hab : pairOK a b=true := pair_model_ok (a:=0) (b:=1) h (by simp) (by simp)
  have hac : pairOK a c=true := pair_model_ok (a:=0) (b:=2) h (by simp) (by simp)
  have had : pairOK a d=true := pair_model_ok (a:=0) (b:=3) h (by simp) (by simp)
  have hbc : pairOK b c=true := pair_model_ok (a:=1) (b:=2) h (by simp) (by simp)
  have hbd : pairOK b d=true := pair_model_ok (a:=1) (b:=3) h (by simp) (by simp)
  have hcd : pairOK c d=true := pair_model_ok (a:=2) (b:=3) h (by simp) (by simp)
  have h1 := pair_budget_three a ha b hb hab
  have h2 := pair_budget_three a ha c hc hac
  have h3 := pair_budget_three a ha d hd had
  have h4 := pair_budget_three b hb c hc hbc
  have h5 := pair_budget_three b hb d hd hbd
  have h6 := pair_budget_three c hc d hd hcd
  have hA := row_cap_three a ha
  have hB := row_cap_three b hb
  have hC := row_cap_three c hc
  have hD := row_cap_three d hd
  by_cases hn : degree a+degree b+degree c+degree d≤8
  · exact hn
  · have hm (r : Row) (hr : r∈allRows 3) (h2 : 2≤degree r) : r∈rows4x4 := by
      obtain ⟨hx,hy⟩ := List.mem_filter.mp hr
      exact List.mem_filter.mpr ⟨hx,by simp [hy,h2,row_cap_three r hr]⟩
    have hAm := hm a ha (by omega)
    have hBm := hm b hb (by omega)
    have hCm := hm c hc (by omega)
    have hDm := hm d hd (by omega)
    have hG1 : [a]∈grids rows4x4 1 := append_complete (rs:=rows4x4) (n:=0) (g:=[]) (r:=a) (by simp [grids]) hAm (by simp)
    have hG2 : [a,b]∈grids rows4x4 2 := append_complete (rs:=rows4x4) (n:=1) (g:=[a]) (r:=b) hG1 hBm (by simp [hab])
    have hG3 : [a,b,c]∈grids rows4x4 3 := append_complete (rs:=rows4x4) (n:=2) (g:=[a,b]) (r:=c) hG2 hCm (by simp [hac,hbc])
    have hG4 : [a,b,c,d]∈grids rows4x4 4 := append_complete (rs:=rows4x4) (n:=3) (g:=[a,b,c]) (r:=d) hG3 hDm (by simp [had,hbd,hcd])
    have hh := realized_four_four_capacity hG4 h.realized
    simp only [gridDegree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hh
    omega

#print axioms rowSpace_complete
#print axioms append_complete
#print axioms three_four_no_nine
#print axioms four_four_nine_patterns
#print axioms pattern1_impossible
#print axioms pattern2_impossible
#print axioms realized_four_four_capacity
#print axioms row_model_ok
#print axioms pair_model_ok
#print axioms pair_budget_four
#print axioms pair_budget_three
#print axioms rank_three_four_capacity
#print axioms rank_four_four_capacity
end Erdos650.RankGrid

import Count

namespace Erdos650PureThree.Profile

/-- Each realized pair along difference t uses both crossed cells. -/
structure Model (w : Int → Int → Int → Nat) (S : List Int) : Prop where
  unit : ∀ t x y, w t x y ≤ 1
  middle : ∀ t x y, w t x y = 1 → x+y+t ∈ S
  distinct : ∀ t x y u v, w t x y = 1 → w t u v = 1 → y-x = v-u → x = u

/-- Derive the model from actual occupied crossings. -/
theorem of_grid (E : List Cell) (S : List Int)
    (inj : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (mid : ∀ p ∈ E, p.1+p.2 ∈ S) :
    Model (fun t x y => if (x,y+t) ∈ E ∧ (y,x+t) ∈ E then 1 else 0) S := by
  constructor
  · intro t x y; split <;> omega
  · intro t x y h
    split at h
    · rename_i e
      have m := mid (x,y+t) e.1
      change x+(y+t) ∈ S at m
      rwa [Int.add_assoc]
    · omega
  · intro t x y u v h k eq
    simp at h k
    have e := inj (x,y+t) h.1 (u,v+t) k.1 (by simp only [step]; omega)
    exact congrArg Prod.fst e

private theorem pay (L : List (Int × Nat)) (S : List Int)
    (nd : (L.map Prod.fst).Nodup)
    (ok : ∀ p ∈ L, p.2 ≤ 1 ∧ (p.2 = 1 → p.1 ∈ S)) :
    (L.map Prod.snd).sum ≤ S.length := by
  induction L generalizing S with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have a := ok p (by simp)
    have b := ih (S.erase p.1) nd.2 (by
      intro q hq
      obtain ⟨h,k⟩ := ok q (by simp [hq])
      have ne : q.1 ≠ p.1 := fun e => nd.1 (List.mem_map.mpr ⟨q,hq,e⟩)
      exact ⟨h,fun t => (List.mem_erase_of_ne ne).mpr (k t)⟩)
    rw [List.map_cons,List.sum_cons]
    by_cases h : p.1 ∈ S
    · rw [List.length_erase_of_mem h] at b
      have := List.length_pos_of_mem h
      omega
    · have ne : p.2 ≠ 1 := fun t => h (a.2 t)
      rw [List.erase_of_not_mem h] at b
      omega

variable {w : Int → Int → Int → Nat} {S : List Int}

set_option maxHeartbeats 1500000 in
/-- At least five realized edges force all six candidate sums to be distinct.
The only possible tie would make two disjoint pairs of gaps repeat. -/
theorem four (g : Model w S) (t a b c d : Int) (ab : a < b) (bc : b < c) (cd : c < d) :
    w t a b + w t a c + w t a d + w t b c + w t b d + w t c d ≤ max 4 S.length := by
  have hab := g.unit t a b
  have hac := g.unit t a c
  have had := g.unit t a d
  have hbc := g.unit t b c
  have hbd := g.unit t b d
  have hcd := g.unit t c d
  by_cases eq : a+d = b+c
  · have h : w t a b + w t c d ≤ 1 := by
      by_cases e : w t a b = 1 ∧ w t c d = 1
      · have := g.distinct t a b c d e.1 e.2 (by omega)
        omega
      · omega
    have k : w t a c + w t b d ≤ 1 := by
      by_cases e : w t a c = 1 ∧ w t b d = 1
      · have := g.distinct t a c b d e.1 e.2 (by omega)
        omega
      · omega
    omega
  · have p := pay [(a+b+t,w t a b),(a+c+t,w t a c),(a+d+t,w t a d),
        (b+c+t,w t b c),(b+d+t,w t b d),(c+d+t,w t c d)] S
        (by simp [List.nodup_cons]; omega) (by
          intro z hz
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨g.unit _ _ _,g.middle _ _ _⟩)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at p
    omega

def edges (w : Int → Int → Int → Nat) (t : Int) : List Int → Nat
  | [] => 0
  | x :: xs => (xs.map (w t x)).sum + edges w t xs

/-- Sum the five four-row inequalities. Each edge occurs three times. -/
theorem five (g : Model w S) (t a b c d e : Int)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    3 * edges w t [a,b,c,d,e] ≤ 5 * max 4 S.length := by
  have := four g t a b c d ab bc cd
  have := four g t a b c e ab bc (by omega)
  have := four g t a b d e ab (by omega) de
  have := four g t a c d e (by omega) cd de
  have := four g t b c d e bc cd de
  simp only [edges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

def charge (m h c : Nat) : Prop :=
  (m ≤ 4 → 5*c ≤ 8*h) ∧ c ≤ 2*h ∧ (c = 2*h → h%2 = 0)

theorem local_charge (g : Model w S) (m : S.length ≤ 5) (t : Int) (A : List Int)
    (inc : A.Pairwise (· < ·)) (cap : edges w t A ≤ 8) :
    charge S.length (A.length - 1) (edges w t A) := by
  unfold charge
  match A with
  | [] => simp [edges]
  | [_] => simp [edges]
  | [a,b] =>
    have := g.unit t a b
    simp only [edges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  | [a,b,c] =>
    have := g.unit t a b
    have := g.unit t b c
    have := g.unit t a c
    simp only [edges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  | [a,b,c,d] =>
    simp [List.pairwise_cons] at inc
    have := four g t a b c d (by omega) (by omega) (by omega)
    simp only [edges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  | [a,b,c,d,e] =>
    simp [List.pairwise_cons] at inc
    have bound := five g t a b c d e (by omega) (by omega) (by omega) (by omega)
    change charge S.length 4 (edges w t [a,b,c,d,e])
    refine ⟨?_,cap,fun _ => rfl⟩
    intro sm
    rw [show max 4 S.length = 4 by omega] at bound
    have h : edges w t [a,b,c,d,e] ≤ 6 := by omega
    omega
  | _::_::_::_::_::_::_ =>
    simp only [List.length_cons]
    omega


abbrev Block := Int × List Int

def cost (D : List Block) := (D.map (fun b => b.2.length - 1)).sum
def pairs (w : Int → Int → Int → Nat) (D : List Block) :=
  (D.map (fun b => edges w b.1 b.2)).sum

theorem total (g : Model w S) (m : S.length ≤ 5) (D : List Block)
    (rows : ∀ b ∈ D, b.2.Pairwise (· < ·) ∧ edges w b.1 b.2 ≤ 8) :
    charge S.length (cost D) (pairs w D) := by
  induction D with
  | nil => simp [cost,pairs,charge]
  | cons b ds ih =>
    obtain ⟨inc,cap⟩ := rows b (by simp)
    have a := local_charge g m b.1 b.2 inc cap
    have z := ih (fun x hx => rows x (by simp [hx]))
    change charge S.length (b.2.length - 1 + cost ds) (edges w b.1 b.2 + pairs w ds)
    unfold charge at a z ⊢
    omega

def twiceCollisions (B : List Nat) := (B.map (fun b => b * (b-1))).sum

private theorem tangent (B : List Nat) (t : Nat) :
    2*t*B.sum ≤ twiceCollisions B + t*(t+1)*B.length := by
  induction B with
  | nil => simp [twiceCollisions]
  | cons b bs ih =>
    have h : 2*t*b ≤ b*(b-1) + t*(t+1) := by
      have e : b*b = b*(b-1)+b := by
        cases b with
        | zero => rfl
        | succ b => rw [Nat.succ_sub_one,Nat.mul_succ]
      rw [Nat.mul_assoc,Nat.mul_add t t 1,Nat.mul_one]
      by_cases le : b ≤ t
      · have u := Nat.mul_le_mul_left b le
        have v := Nat.mul_le_mul_left t le
        rw [Nat.mul_comm b t] at u
        have k := Nat.mul_le_mul_right (t-b) le
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b t] at k
        omega
      · have lt : t+1 ≤ b := by omega
        have v := Nat.mul_le_mul_left (t+1) lt
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at v
        have u := Nat.mul_le_mul_left b lt
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm b t] at u
        have k := Nat.mul_le_mul_right (b-(t+1)) lt
        rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul,Nat.add_mul,Nat.mul_add b t 1,
          Nat.mul_comm b t,Nat.mul_add t t 1,Nat.one_mul,Nat.one_mul,Nat.mul_one,Nat.mul_one] at k
        omega
    rw [List.sum_cons,List.length_cons,Nat.mul_add (2*t),Nat.mul_succ (t*(t+1))]
    change 2*t*b + 2*t*bs.sum ≤ b*(b-1) + twiceCollisions bs + _
    omega

def residual (q l m r : Nat) : Prop :=
  (q = 14 ∧ l = 5 ∧ m = 3 ∧ r = 5) ∨
  (q = 15 ∧ l = 5 ∧ m = 3 ∧ r = 6) ∨
  (q = 15 ∧ l = 5 ∧ m = 4 ∧ r = 5) ∨
  (q = 16 ∧ l = 4 ∧ m = 4 ∧ r = 7) ∨
  (q = 16 ∧ l = 5 ∧ m = 4 ∧ r = 6) ∨
  (q = 16 ∧ l = 5 ∧ m = 5 ∧ r = 5) ∨
  (q = 16 ∧ l = 6 ∧ m = 3 ∧ r = 6)

/-- The seven residual profiles are impossible given the difference-block
and sum-fiber accounting identities. B includes empty sum fibers. -/
theorem seven (g : Model w S) (D : List Block) (B : List Nat)
    (l r : Nat) (profile : residual B.sum l S.length r)
    (rows : ∀ b ∈ D, b.2.Pairwise (· < ·) ∧ edges w b.1 b.2 ≤ 8)
    (budget : cost D + B.sum ≤ l*r) (size : B.length = S.length)
    (crossing : twiceCollisions B ≤ 2 * pairs w D) : False := by
  unfold residual at profile
  have ch := total g (by omega) D rows
  unfold charge at ch
  have h3 := tangent B 3
  have h4 := tangent B 4
  have h5 := tangent B 5
  rcases profile with p|p|p|p|p|p|p <;>
    obtain ⟨_,rfl,_,rfl⟩ := p <;> omega


private theorem coarse (g : Model w S) (D : List Block)
    (rows : ∀ b ∈ D, b.2.Pairwise (· < ·) ∧ edges w b.1 b.2 ≤ 8) :
    pairs w D ≤ 2 * cost D := by
  induction D with
  | nil => simp [cost,pairs]
  | cons b ds ih =>
    have rest := ih (fun x hx => rows x (by simp [hx]))
    have cap := (rows b (by simp)).2
    change edges w b.1 b.2 + pairs w ds ≤ 2 * (b.2.length - 1 + cost ds)
    rw [Nat.mul_add]
    refine Nat.add_le_add ?_ rest
    generalize b.2 = A at cap ⊢
    match A with
    | [] => simp [edges]
    | [_] => simp [edges]
    | [x,y] =>
      have := g.unit b.1 x y
      simp [edges]; omega
    | [x,y,z] =>
      have := g.unit b.1 x y
      have := g.unit b.1 x z
      have := g.unit b.1 y z
      simp [edges]; omega
    | [x,y,z,u] =>
      have := g.unit b.1 x y
      have := g.unit b.1 x z
      have := g.unit b.1 x u
      have := g.unit b.1 y z
      have := g.unit b.1 y u
      have := g.unit b.1 z u
      simp [edges]; omega
    | _::_::_::_::_::_ => simp only [List.length_cons]; omega

private theorem area (l r : Nat) : 4*(l*r) ≤ (l+r)*(l+r) := by
  have a (x y : Nat) (le : x ≤ y) : 4*(x*y) ≤ (x+y)*(x+y) := by
    have u := Nat.mul_le_mul_left x le
    have v := Nat.mul_le_mul_left y le
    have k := Nat.mul_le_mul_right (y-x) le
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at k
    rw [Nat.mul_comm y x] at v
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm y x]
    omega
  by_cases h : l ≤ r
  · exact a l r h
  · rw [Nat.mul_comm l r,Nat.add_comm l r]
    exact a r l (by omega)

set_option maxHeartbeats 3000000 in
private theorem arithmetic (q m h c k : Nat)
    (size : q ≤ 16) (loss : k + m = q) (pos : 1 ≤ k)
    (box : 4*(h+q) ≤ (k-1)*(k-1))
    (a : c ≤ 2*h) (b : m ≤ 5 → charge m h c)
    (t1 : 2*q ≤ 2*c + 2*m)
    (t2 : 4*q ≤ 2*c + 6*m)
    (t3 : 6*q ≤ 2*c + 12*m)
    (t4 : 8*q ≤ 2*c + 20*m)
    (t5 : 10*q ≤ 2*c + 30*m) : False := by
  have bounds : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  by_cases small : m ≤ 5
  · have ch := b small
    unfold charge at ch
    rcases bounds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases bounds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem all_counts (g : Model w S) (D : List Block) (B : List Nat)
    (l r : Nat) (size : B.sum ≤ 16)
    (rows : ∀ b ∈ D, b.2.Pairwise (· < ·) ∧ edges w b.1 b.2 ≤ 8)
    (budget : cost D + B.sum ≤ l*r) (length : B.length = S.length)
    (crossing : twiceCollisions B ≤ 2 * pairs w D) :
    B.sum ≤ l + S.length + r := by
  by_cases h : B.sum ≤ l + S.length + r
  · exact h
  have z : l+r ≤ B.sum-S.length-1 := by omega
  have box := Nat.le_trans (Nat.mul_le_mul_left 4 budget)
    (Nat.le_trans (area l r) (Nat.mul_le_mul z z))
  have := tangent B 1
  have := tangent B 2
  have := tangent B 3
  have := tangent B 4
  have := tangent B 5
  exact False.elim (arithmetic B.sum S.length (cost D) (pairs w D) (B.sum-S.length)
    size (by omega) (by omega) box (coarse g D rows) (fun sm => total g sm D rows)
    (by omega) (by omega) (by omega) (by omega) (by omega))


set_option maxHeartbeats 4000000 in
private theorem tight_arith (q m h c k n : Nat)
    (size : q ≤ 15) (loss : k + m = q) (pos : 1 ≤ q)
    (box : 4*(h+q+n) ≤ k*k)
    (a : c ≤ 2*h) (b : m ≤ 5 → charge m h c)
    (t1 : 2*q ≤ 2*c + 2*m)
    (t2 : 4*q ≤ 2*c + 6*m)
    (t3 : 6*q ≤ 2*c + 12*m)
    (t4 : 8*q ≤ 2*c + 20*m)
    (t5 : 10*q ≤ 2*c + 30*m) :
    q = 15 ∧ 3 ≤ m ∧ m ≤ 5 ∧ n ≤ 2 ∧ (m = 4 → n ≤ 1) := by
  have bounds : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  by_cases small : m ≤ 5
  · have ch := b small
    unfold charge at ch
    rcases bounds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases bounds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- In a tight grid, no two listed sum fibers can both fit in the
unused difference inventory. The first two entries are arbitrary. -/
theorem tight_counts (g : Model w S) (D : List Block) (B : List Nat)
    (l r n : Nat) (size : B.sum ≤ 15) (pos : 1 ≤ B.sum)
    (rows : ∀ b ∈ D, b.2.Pairwise (· < ·) ∧ edges w b.1 b.2 ≤ 8)
    (budget : cost D + B.sum + n ≤ l*r) (length : B.length = S.length)
    (crossing : twiceCollisions B ≤ 2 * pairs w D)
    (tight : l + S.length + r ≤ B.sum) :
    B.sum = 15 ∧ n ≤ 2 ∧
    ∀ a b bs, B = a :: b :: bs → (n < a ∨ n < b) ∧
      (1 ≤ n → 2*(a+b)+2 ≤ l+r → n = 1 ∧ 2*(a+b)+2 = l+r) := by
  have z : l+r ≤ B.sum-S.length := by omega
  have box := Nat.le_trans (Nat.mul_le_mul_left 4 budget)
    (Nat.le_trans (area l r) (Nat.mul_le_mul z z))
  have h1 := tangent B 1
  have h2 := tangent B 2
  have h3 := tangent B 3
  have h4 := tangent B 4
  have h5 := tangent B 5
  have ch := fun sm => total g sm D rows
  obtain ⟨q,lo,hi,nn,mid⟩ := tight_arith B.sum S.length (cost D) (pairs w D)
    (B.sum-S.length) n size (by omega) pos box (coarse g D rows) ch
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨q,nn,?_⟩
  intro a b bs eq
  subst B
  have ha := tangent [a] 1
  have hb := tangent [b] 1
  have t3 := tangent bs 3
  have t4 := tangent bs 4
  have t5 := tangent bs 5
  have bounds := ch hi
  unfold charge at bounds
  rw [q] at box tight
  change a*(a-1) + (b*(b-1) + twiceCollisions bs) ≤ _ at crossing
  simp only [twiceCollisions,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ha hb
  simp only [List.sum_cons,List.length_cons,List.length_nil] at ha hb q length box
  have casesM : S.length = 3 ∨ S.length = 4 ∨ S.length = 5 := by omega
  rcases casesM with h|h|h <;> rw [h] at box <;> omega

#print axioms of_grid
#print axioms local_charge
#print axioms seven
end Erdos650PureThree.Profile

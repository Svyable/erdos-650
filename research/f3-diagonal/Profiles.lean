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
    · rw [List.erase_of_not_mem h] at b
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
    have := five g t a b c d e (by omega) (by omega) (by omega) (by omega)
    simp only [List.length_cons,List.length_nil]
    omega
  | _::_::_::_::_::_::_ =>
    simp only [List.length_cons]
    omega

#print axioms of_grid
#print axioms local_charge
end Erdos650PureThree.Profile

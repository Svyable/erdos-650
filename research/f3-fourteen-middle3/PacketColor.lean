import PacketClosure
set_option autoImplicit false
namespace PacketRanks
open Finset

def ends (b : Block) : List (ℕ × ℕ × ℕ) :=
  [(b.i,b.u,b.t),(b.s,b.v,b.j)]

def goodOrder (p q : ℕ × ℕ × ℕ) : Bool :=
  decide (p.1 > q.1 ∨ p.2.2 > q.2.2 ∨ p.2.1 < q.2.1 ∨
    (p.2.1 = q.2.1 ∧ p.1 = q.1 ∧ p.2.2 = q.2.2))

theorem goodOrder_of_order {p q : ℕ × ℕ × ℕ}
    (h : Ordered p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2) :
    goodOrder p q = true := by
  unfold goodOrder Ordered at *
  apply decide_eq_true
  by_cases a : p.1 ≤ q.1
  · by_cases b : p.2.2 ≤ q.2.2
    · rcases lt_or_eq_of_le (h.1 a b) with c|c
      · exact .inr (.inr (.inl c))
      · exact .inr (.inr (.inr ⟨c,h.2 a b c⟩))
    · exact .inr (.inl (by omega))
  · exact .inl (by omega)

def compatible (b d : Block) : Bool :=
  !(decide (b.i=d.i ∧ b.u=d.u)) && !(decide (b.v=d.v ∧ b.j=d.j)) &&
  (ends b).all (fun p => (ends d).all (fun q => goodOrder p q && goodOrder q p))

lemma triple_of_end {S : Family} {b : Block} (hb : b ∈ S)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ ends b) : Triple S p.1 p.2.1 p.2.2 := by
  simp [ends] at hp
  rcases hp with rfl|rfl
  · exact ⟨b,hb,.inl ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨b,hb,.inr ⟨rfl,rfl,rfl⟩⟩

theorem Search.compatible {n L H T : ℕ} {strict : Bool} {S : Family}
    (h : Search n L H strict T S) {b d : Block} (hb : b ∈ S) (hd : d ∈ S)
    (hne : b ≠ d) : compatible b d = true := by
  have hL : ¬(b.i=d.i ∧ b.u=d.u) := fun e => hne (h.uniqueL b hb d hd e.1 e.2)
  have hR : ¬(b.v=d.v ∧ b.j=d.j) := fun e => hne (h.uniqueR b hb d hd e.1 e.2)
  unfold PacketRanks.compatible
  rw [decide_eq_false hL,decide_eq_false hR]
  simp only [Bool.not_false,Bool.true_and]
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  apply Bool.and_eq_true_iff.mpr
  have tp := triple_of_end hb hp
  have tq := triple_of_end hd hq
  exact ⟨goodOrder_of_order (h.order _ _ _ _ _ _ tp tq),
    goodOrder_of_order (h.order _ _ _ _ _ _ tq tp)⟩

def enum (n L H : ℕ) (strict : Bool) : List Block :=
  (List.range L).flatMap fun i => (List.range n).flatMap fun j =>
    if H ≤ j then
      (List.range H).flatMap fun u => if L ≤ u ∧ (strict = true → u ≠ H-1) then
        ⟨i,u,j,i,u,j⟩ :: (List.range H).flatMap fun v =>
          if u < v then
            ⟨i,u,v,u,v,j⟩ :: (List.range H).filterMap (fun t =>
              if u < t ∧ t < v ∧ 0 < i ∧ j+1 < n then some ⟨i,u,t,t,v,j⟩ else none)
          else []
      else []
    else []

theorem mem_enum_of_shape {n L H : ℕ} {strict : Bool} {b : Block}
    (h : Shape n L H strict b) : b ∈ enum n L H strict := by
  rcases h with ⟨hi,hu,huv,hv,hj,hjn,ha,ht⟩
  unfold enum
  apply List.mem_flatMap.mpr
  refine ⟨b.i,List.mem_range.mpr hi,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b.j,List.mem_range.mpr hjn,?_⟩
  rw [if_pos hj]
  apply List.mem_flatMap.mpr
  refine ⟨b.u,List.mem_range.mpr (by omega),?_⟩
  rw [if_pos ⟨hu,ha⟩]
  rcases ht with ⟨e₁,e₂,e₃⟩|⟨e₁,e₂,e₃⟩|⟨e₁,e₂,e₃,e₄,e₅⟩
  · apply List.mem_cons.mpr
    left
    cases b
    simp_all
  · apply List.mem_cons.mpr
    right
    apply List.mem_flatMap.mpr
    refine ⟨b.v,List.mem_range.mpr hv,?_⟩
    rw [if_pos e₁]
    apply List.mem_cons.mpr
    left
    cases b
    simp_all
  · apply List.mem_cons.mpr
    right
    apply List.mem_flatMap.mpr
    refine ⟨b.v,List.mem_range.mpr hv,?_⟩
    rw [if_pos (show b.u < b.v by omega)]
    apply List.mem_cons.mpr
    right
    apply List.mem_filterMap.mpr
    refine ⟨b.t,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos (show b.u < b.t ∧ b.t < b.v ∧ 0 < b.i ∧ b.j+1 < n by omega)]
    congr

def checkColor (C : ℕ) (r : List (Block × ℕ)) : Bool :=
  r.all fun x => decide (x.2 < C) && r.all (fun y =>
    decide (x.2 ≠ y.2) || decide (x.1 = y.1) || !(compatible x.1 y.1))

theorem colorBound {n L H T C : ℕ} {strict : Bool} {S : Family}
    (s : Search n L H strict T S) (r : List (Block × ℕ))
    (cover : r.map Prod.fst = enum n L H strict)
    (ok : checkColor C r = true) : T ≤ C := by
  classical
  have supported (b : S) : ∃ c, (b.val,c) ∈ r := by
    have m := mem_enum_of_shape (s.shape b.val b.property)
    rw [← cover] at m
    obtain ⟨⟨x,c⟩,hm,e⟩ := List.mem_map.mp m
    cases e
    exact ⟨c,hm⟩
  choose f hf using supported
  have certificate (b : S) := List.all_eq_true.mp ok _ (hf b)
  have bound (b : S) : f b < C :=
    of_decide_eq_true ((Bool.and_eq_true_iff.mp (certificate b)).1)
  let g : S → ↥(Finset.range C) := fun b => ⟨f b,Finset.mem_range.mpr (bound b)⟩
  have inj : Function.Injective g := by
    intro b d e
    have same : f b = f d := congrArg Subtype.val e
    have q := List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (certificate b)).2) _ (hf d)
    by_cases ne : b.val = d.val
    · exact Subtype.ext ne
    · have comp := s.compatible b.property d.property ne
      simp [same,ne,comp] at q
  simpa [s.count] using (Finset.card_le_card_of_injective inj)

def fixture : List (Block × ℕ) :=
  (enum 13 5 8 true).zip [0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,2,2,2,2,3,2,2,2,2,2,3,2,2,2,2,2,3,2,2,2,2,2,3,2,0,1,2,1,2,4,4,4,4,5,4,4,4,4,4,5,4,4,4,4,4,5,4,2,3,4,4,3,4,0,1,4,1,4,6,6,6,6,7,6,6,6,6,6,7,6,4,5,6,6,5,6,2,3,6,6,3,6,0,1,6,1,6,8,8,8,8,9,8,6,7,8,8,7,8,4,5,8,8,5,8,2,3,8,8,3,8,0,1,8,1,8]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem fixture_excluded (S : Family) : ¬ Search 13 5 8 true 13 S := by
  intro s
  have cv : fixture.map Prod.fst = enum 13 5 8 true := by decide
  have chk : checkColor 10 fixture = true := by decide
  have := colorBound s fixture cv chk
  omega

def fixtureRegular9 : List (Block × ℕ) :=
  (enum 9 2 7 false).zip [0,0,0,0,0,1,0,1,1,2,0,2,3,0,0,0,0,0,0,0,1,0,1,1,2,0,2,3,0,4,5,5,5,5,5,5,5,5,5,5,5,6,5,6,6,6,6,6,7,5,7,7,8,5,5,0,1,2,3,4,1,2,3,4,2,3,4,3,4,4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem fixture_regular9_excluded (S : Family) : ¬ Search 9 2 7 false 10 S := by
  intro s
  have cv : fixtureRegular9.map Prod.fst = enum 9 2 7 false := by decide
  have chk : checkColor 9 fixtureRegular9 = true := by decide
  have := colorBound s fixtureRegular9 cv chk
  omega

#print axioms fixture_regular9_excluded

def fixtureRegular11 : List (Block × ℕ) :=
  (enum 11 4 7 false).zip [0,0,0,1,0,0,0,0,0,1,0,2,0,0,0,1,0,2,0,0,0,1,0,2,3,3,3,3,4,3,3,3,3,3,3,4,3,5,3,3,3,3,4,3,5,0,1,2,1,2,2,6,6,6,6,7,6,6,6,6,6,6,7,6,8,3,4,5,5,4,5,5,0,1,2,1,2,2,9,9,9,9,10,9,9,6,7,8,8,7,8,8,3,4,5,5,4,5,5,0,1,2,1,2,2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem fixture_regular11_excluded (S : Family) : ¬ Search 11 4 7 false 12 S := by
  intro s
  have cv : fixtureRegular11.map Prod.fst = enum 11 4 7 false := by decide
  have chk : checkColor 11 fixtureRegular11 = true := by decide
  have := colorBound s fixtureRegular11 cv chk
  omega

theorem Equal.mono {S U : Family} (h : S ⊆ U) {i j a b : ℕ}
    (e : Equal S i j a b) : Equal U i j a b := by
  induction e with
  | refl i j => exact .refl i j
  | ap t =>
    obtain ⟨p,hp,shape⟩ := t
    exact .ap ⟨p,h hp,shape⟩
  | symm _ e => exact .symm e
  | trans _ _ e f => exact .trans e f
  | swap _ e => exact .swap e
  | add _ _ e f => exact .add e f
  | cross _ _ e f => exact .cross e f
  | half _ _ _ e f g => exact .half e f g

theorem Clash.mono {n : ℕ} {S U : Family} (h : S ⊆ U)
    (c : Clash n S) : Clash n U := by
  cases c with
  | nested e a b c d f => exact .nested (e.mono h) a b c d f
  | left e f g n =>
    obtain ⟨p,hp,hpp⟩ := f
    obtain ⟨q,hq,hqq⟩ := g
    exact .left (e.mono h) ⟨p,h hp,hpp⟩ ⟨q,h hq,hqq⟩ n
  | right e f g n =>
    obtain ⟨p,hp,hpp⟩ := f
    obtain ⟨q,hq,hqq⟩ := g
    exact .right (e.mono h) ⟨p,h hp,hpp⟩ ⟨q,h hq,hqq⟩ n

#print axioms fixture_regular11_excluded
#print axioms Clash.mono

#print axioms mem_enum_of_shape
#print axioms Search.compatible
#print axioms colorBound
#print axioms fixture_excluded
end PacketRanks

import Init
namespace Erdos650.Book

abbrev Cell := Int × Int
def total (p : Cell) := p.1 + p.2
def gap (p : Cell) := p.2 - p.1
def mix (p q : Cell) : Cell := (p.1,q.2)

/-- A collision persists after deleting any three cells. -/
def Rich (P : Cell → Prop) : Prop :=
  ∀ i j k : Cell, ∃ x y, P x ∧ P y ∧ x ≠ y ∧ total x = total y ∧
    x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ y ≠ i ∧ y ≠ j ∧ y ≠ k

theorem counting {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) (ys : List β)
    (nd : xs.Nodup) (sub : ∀ x ∈ xs, f x ∈ ys)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp nd
    have h := sub a (by simp)
    have hh := ih (ys.erase (f a)) hn (by
      intro x hx
      have ne : f x ≠ f a := by
        intro he
        exact ha ((inj x (by simp [hx]) a (by simp) he) ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [hx])))
      (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))
    rw [List.length_erase_of_mem h] at hh
    have := List.length_pos_of_mem h
    simp only [List.length_cons]
    omega

theorem rich_of_packet (xs : List Cell) (ys : List Int) (nd : xs.Nodup)
    (nx : xs.length = 11) (ny : ys.length ≤ 7)
    (cov : ∀ x ∈ xs, total x ∈ ys) : Rich (· ∈ xs) := by
  intro i j k
  let f := fun x : Cell => if x = i ∨ x = j ∨ x = k then
    (Sum.inl x : Sum Cell Int) else Sum.inr (total x)
  let zs : List (Sum Cell Int) := .inl i :: .inl j :: .inl k :: ys.map Sum.inr
  apply Classical.byContradiction
  intro h
  have hsub : ∀ x ∈ xs, f x ∈ zs := by
    intro x hx
    simp only [f]
    split
    · rename_i he
      rcases he with rfl|rfl|rfl <;> simp [zs]
    · simp [zs,cov x hx]
  have hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
    intro x hx y hy he
    unfold f at he
    split at he <;> split at he <;> simp at he
    · exact he
    · rename_i h1 h2
      by_cases hh : x = y
      · exact hh
      · exact False.elim (h ⟨x,y,hx,hy,hh,he,by simp only [not_or] at h1 h2; exact ⟨h1.1,h1.2.1,h1.2.2,h2⟩⟩)
  have := counting f xs zs nd hsub hinj
  simp [zs] at this
  omega

def Edge (P : Cell → Prop) (i j k x y : Cell) : Prop :=
  P (mix x y) ∧ P (mix y x) ∧
  mix x y ≠ i ∧ mix x y ≠ j ∧ mix x y ≠ k ∧
  mix y x ≠ i ∧ mix y x ≠ j ∧ mix y x ≠ k

variable {P : Cell → Prop} {u v w : Cell}

/-- The three non-extreme holes and one possible occupied mate per gap. -/
def Supply (P : Cell → Prop) (u v w : Cell) : Prop :=
  ∀ i j k, ∃ x y, x ≠ y ∧ gap x = gap y ∧
    (x = u ∨ x = v ∨ x = w) ∧
    (y = u ∨ y = v ∨ y = w ∨ P y) ∧ Edge P i j k x y

def UniqueGap (P : Cell → Prop) :=
  ∀ x y, P x → P y → gap x = gap y → x = y

theorem mate (U : UniqueGap P) (x : Cell) :
    ∃ t, (∀ y, P y → gap x = gap y → y = t) ∧
      (t = x ∨ P t ∧ gap x = gap t) := by
  by_cases h : ∃ y, P y ∧ gap x = gap y
  · obtain ⟨t,ht,he⟩ := h
    exact ⟨t,fun y hy ey => U y t hy ht (ey.symm.trans he),Or.inr ⟨ht,he⟩⟩
  · exact ⟨x,fun y hy ey => False.elim (h ⟨y,hy,ey⟩),Or.inl rfl⟩

theorem supply_tie (U : UniqueGap P) (R : Supply P u v w) :
    gap u = gap v ∨ gap u = gap w ∨ gap v = gap w := by
  obtain ⟨a,ha,_⟩ := mate U u
  obtain ⟨b,hb,_⟩ := mate U v
  obtain ⟨c,hc,_⟩ := mate U w
  obtain ⟨x,y,hn,hg,hx,hy,h⟩ := R (mix u a) (mix v b) (mix w c)
  unfold Edge at h
  grind

theorem permute_supply (R : Supply P u v w) :
    Supply P u w v ∧ Supply P v w u := by
  constructor <;> intro i j k <;>
    obtain ⟨x,y,n,g,a,b,e⟩ := R i j k <;>
    exact ⟨x,y,n,g,by grind,by grind,e⟩

/-- Pair the two tied holes first. If the third hole belongs to
the same gap, four cells are translates. Otherwise all four
possible collisions are required and use disjoint endpoints. -/
theorem supply_edges (U : UniqueGap P) (R : Supply P u v w)
    (eq : gap u = gap v) :
    ∃ t z, (t = u ∨ P t ∧ gap u = gap t) ∧
      (z = w ∨ P z ∧ gap w = gap z) ∧
      ∀ i j k, Edge P i j k u v ∨ Edge P i j k u t ∨ Edge P i j k v t ∨
        (if gap u = gap w then
          Edge P i j k u w ∨ Edge P i j k v w ∨ Edge P i j k w t
        else Edge P i j k w z) := by
  obtain ⟨t,ht,at'⟩ := mate U u
  obtain ⟨z,hz,az⟩ := mate U w
  refine ⟨t,z,at',az,?_⟩
  intro i j k
  obtain ⟨x,y,n,g,a,b,e⟩ := R i j k
  have flip : Edge P i j k y x := by unfold Edge at *; grind
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|py <;> split <;> grind

def Four (P : Cell → Prop) (u v t w z : Cell) :=
  ∀ i j k, Edge P i j k u v ∨ Edge P i j k u t ∨ Edge P i j k v t ∨ Edge P i j k w z

def Apart (P : Cell → Prop) (w z x y : Cell) :=
  P (mix x y) ∧ P (mix y x) ∧
  mix x y ≠ mix w z ∧ mix x y ≠ mix z w ∧
  mix y x ≠ mix w z ∧ mix y x ≠ mix z w

variable {t z : Cell}

theorem edge_forced (h : Four P u v t w z) :
    P (mix w z) ∧ P (mix z w) ∧
    Apart P w z u v ∧ Apart P w z u t ∧ Apart P w z v t := by
  have a := h (mix u v) (mix u t) (mix v t)
  have b := h (mix w z) (mix u t) (mix v t)
  have c := h (mix z w) (mix u t) (mix v t)
  have d := h (mix u v) (mix w z) (mix v t)
  have e := h (mix u v) (mix z w) (mix v t)
  have f := h (mix u v) (mix u t) (mix w z)
  have g := h (mix u v) (mix u t) (mix z w)
  unfold Edge at a b c d e f g
  unfold Apart
  grind

structure Box (a b c d f e : Int) : Prop where
  left : 0 < a ∧ a < b ∧ b < c
  right : 0 < d ∧ d < f ∧ f < e

def InBox (a b c d f e : Int) (p : Cell) :=
  (p.1 = 0 ∨ p.1 = a ∨ p.1 = b ∨ p.1 = c) ∧
  (p.2 = 0 ∨ p.2 = d ∨ p.2 = f ∨ p.2 = e) ∧
  p ≠ (0,e) ∧ p ≠ (c,0)

variable {a b c d f e : Int}


#print axioms rich_of_packet
#print axioms supply_tie
#print axioms edge_forced
end Erdos650.Book

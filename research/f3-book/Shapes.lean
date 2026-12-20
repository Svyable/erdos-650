import Init
set_option maxHeartbeats 2500000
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
  have a : Edge P (mix u v) (mix u t) (mix v t) w z := by
    rcases h (mix u v) (mix u t) (mix v t) with h'|h'|h'|h'
    · exact False.elim (h'.2.2.1 rfl)
    · exact False.elim (h'.2.2.2.1 rfl)
    · exact False.elim (h'.2.2.2.2.1 rfl)
    · exact h'
  have b : Edge P (mix w z) (mix u t) (mix v t) u v := by
    rcases h (mix w z) (mix u t) (mix v t) with h'|h'|h'|h'
    · exact h'
    · exact False.elim (h'.2.2.2.1 rfl)
    · exact False.elim (h'.2.2.2.2.1 rfl)
    · exact False.elim (h'.2.2.1 rfl)
  have c : Edge P (mix z w) (mix u t) (mix v t) u v := by
    rcases h (mix z w) (mix u t) (mix v t) with h'|h'|h'|h'
    · exact h'
    · exact False.elim (h'.2.2.2.1 rfl)
    · exact False.elim (h'.2.2.2.2.1 rfl)
    · exact False.elim (h'.2.2.2.2.2.1 rfl)
  have d : Edge P (mix u v) (mix w z) (mix v t) u t := by
    rcases h (mix u v) (mix w z) (mix v t) with h'|h'|h'|h'
    · exact False.elim (h'.2.2.1 rfl)
    · exact h'
    · exact False.elim (h'.2.2.2.2.1 rfl)
    · exact False.elim (h'.2.2.2.1 rfl)
  have e : Edge P (mix u v) (mix z w) (mix v t) u t := by
    rcases h (mix u v) (mix z w) (mix v t) with h'|h'|h'|h'
    · exact False.elim (h'.2.2.1 rfl)
    · exact h'
    · exact False.elim (h'.2.2.2.2.1 rfl)
    · exact False.elim (h'.2.2.2.2.2.2.1 rfl)
  have f : Edge P (mix u v) (mix u t) (mix w z) v t := by
    rcases h (mix u v) (mix u t) (mix w z) with h'|h'|h'|h'
    · exact False.elim (h'.2.2.1 rfl)
    · exact False.elim (h'.2.2.2.1 rfl)
    · exact h'
    · exact False.elim (h'.2.2.2.2.1 rfl)
  have g : Edge P (mix u v) (mix u t) (mix z w) v t := by
    rcases h (mix u v) (mix u t) (mix z w) with h'|h'|h'|h'
    · exact False.elim (h'.2.2.1 rfl)
    · exact False.elim (h'.2.2.2.1 rfl)
    · exact h'
    · exact False.elim (h'.2.2.2.2.2.2.2 rfl)
  exact ⟨a.1,a.2.1,
    ⟨b.1,b.2.1,b.2.2.1,c.2.2.1,b.2.2.2.2.2.1,c.2.2.2.2.2.1⟩,
    ⟨d.1,d.2.1,d.2.2.2.1,e.2.2.2.1,d.2.2.2.2.2.2.1,e.2.2.2.2.2.2.1⟩,
    ⟨f.1,f.2.1,f.2.2.2.2.1,g.2.2.2.2.1,f.2.2.2.2.2.2.2,g.2.2.2.2.2.2.2⟩⟩

structure Box (a b c d f e : Int) : Prop where
  left : 0 < a ∧ a < b ∧ b < c
  right : 0 < d ∧ d < f ∧ f < e

def InBox (a b c d f e : Int) (p : Cell) :=
  (p.1 = 0 ∨ p.1 = a ∨ p.1 = b ∨ p.1 = c) ∧
  (p.2 = 0 ∨ p.2 = d ∨ p.2 = f ∨ p.2 = e) ∧
  p ≠ (0,e) ∧ p ≠ (c,0)

variable {a b c d f e : Int}

theorem four_translate_aux {r s l m i j k : Int}
    (h : (r = i ∨ r = j ∨ r = k) ∧ (s = i ∨ s = j ∨ s = k) ∧
        (l = i ∨ l = j ∨ l = k) ∧ (m = i ∨ m = j ∨ m = k))
    (hn : r ≠ s ∧ r ≠ l ∧ r ≠ m ∧ s ≠ l ∧ s ≠ m ∧ l ≠ m) : False := by
  grind (splits := 15)

theorem four_full {r s l m i j k : Int}
    (h : (r = 0 ∨ r = i ∨ r = j ∨ r = k) ∧ (s = 0 ∨ s = i ∨ s = j ∨ s = k) ∧
        (l = 0 ∨ l = i ∨ l = j ∨ l = k) ∧ (m = 0 ∨ m = i ∨ m = j ∨ m = k))
    (hn : r ≠ s ∧ r ≠ l ∧ r ≠ m ∧ s ≠ l ∧ s ≠ m ∧ l ≠ m) :
    ∀ x, x = 0 ∨ x = i ∨ x = j ∨ x = k → x = r ∨ x = s ∨ x = l ∨ x = m := by
  intro x hx
  apply Classical.byContradiction
  intro h0
  rcases hx with h0x|h0x|h0x|h0x
  · exact four_translate_aux (r:=r) (s:=s) (l:=l) (m:=m) (i:=i) (j:=j) (k:=k) (by grind (splits := 15)) hn
  · exact four_translate_aux (r:=r) (s:=s) (l:=l) (m:=m) (i:=0) (j:=j) (k:=k) (by grind (splits := 15)) hn
  · exact four_translate_aux (r:=r) (s:=s) (l:=l) (m:=m) (i:=0) (j:=i) (k:=k) (by grind (splits := 15)) hn
  · exact four_translate_aux (r:=r) (s:=s) (l:=l) (m:=m) (i:=0) (j:=i) (k:=j) (by grind (splits := 15)) hn

private theorem separate {p q : Cell} (h : p ≠ q) (g : gap p = gap q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  simp only [ne_eq,Prod.ext_iff,gap] at h g
  omega

theorem four_translate (B : Box a b c d f e)
    (h : ∀ x, x = u ∨ x = v ∨ x = w ∨ x = t → InBox a b c d f e x)
    (hn : u ≠ v ∧ u ≠ w ∧ u ≠ t ∧ v ≠ w ∧ v ≠ t ∧ w ≠ t)
    (hg : gap u = gap v ∧ gap u = gap w ∧ gap u = gap t) :
    a = d ∧ b = f ∧ c = e := by
  have hu := h u (by simp)
  have hv := h v (by simp)
  have hw := h w (by simp)
  have ht := h t (by simp)
  have hl := B.left
  have hr := B.right
  obtain ⟨i,j,k,l,m,n⟩ := hn
  obtain ⟨x,y,z⟩ := hg
  have h1 := separate i x
  have h2 := separate j y
  have h3 := separate k z
  have h4 := separate l (x.symm.trans y)
  have h5 := separate m (x.symm.trans z)
  have h6 := separate n (y.symm.trans z)
  have X := four_full (i:=a) (j:=b) (k:=c) (r:=u.1) (s:=v.1) (l:=w.1) (m:=t.1)
    ⟨hu.1,hv.1,hw.1,ht.1⟩ ⟨h1.1,h2.1,h3.1,h4.1,h5.1,h6.1⟩
  have Y := four_full (i:=d) (j:=f) (k:=e) (r:=u.2) (s:=v.2) (l:=w.2) (m:=t.2)
    ⟨hu.2.1,hv.2.1,hw.2.1,ht.2.1⟩ ⟨h1.2,h2.2,h3.2,h4.2,h5.2,h6.2⟩
  clear h1 h2 h3 h4 h5 h6 i j k l m n
  have hg := And.intro x (And.intro y z)
  unfold gap at hg
  have L (x : Int) (hx : x = 0 ∨ x = a ∨ x = b ∨ x = c) :
      let y := x+(u.2-u.1)
      y = 0 ∨ y = d ∨ y = f ∨ y = e := by
    rcases X x hx with rfl|rfl|rfl|rfl
    · have := hu.2.1; omega
    · have := hv.2.1; omega
    · have := hw.2.1; omega
    · have := ht.2.1; omega
  have lo := L 0 (by simp)
  have hi : u.2-u.1 ≤ 0 := by
    rcases Y 0 (by simp) with h'|h'|h'|h'
    · have := hu.1; omega
    · have := hv.1; omega
    · have := hw.1; omega
    · have := ht.1; omega
  have zero : u.2-u.1 = 0 := by omega
  have h1 := L a (by simp)
  have h2 := L b (by simp)
  have h3 := L c (by simp)
  clear lo hi X Y L hg hu hv hw ht x y z
  omega

def Row (a b c x : Int) := x = 0 ∨ x = a ∨ x = b ∨ x = c

theorem match3 {i j k l m n r s q g : Int}
    (L : i < j ∧ j < k) (R : l < m ∧ m < n)
    (ne : r ≠ s ∧ r ≠ q ∧ s ≠ q)
    (h : ∀ x, x = r ∨ x = s ∨ x = q →
      (x = i ∨ x = j ∨ x = k) ∧ (x+g = l ∨ x+g = m ∨ x+g = n)) :
    i+g = l ∧ j+g = m ∧ k+g = n := by
  have hr := h r (by simp)
  have hs := h s (by simp)
  have hq := h q (by simp)
  have H (x : Int) (hx : x = i ∨ x = j ∨ x = k) :
      x+g = l ∨ x+g = m ∨ x+g = n := by
    have hx' : x = r ∨ x = s ∨ x = q := by
      have a := hr.1
      have b := hs.1
      have c := hq.1
      clear hr hs hq h L R
      grind (splits := 13)
    exact (h x hx').2
  have hi := H i (by simp)
  have hj := H j (by simp)
  have hk := H k (by simp)
  clear hr hs hq
  omega

/-- Three increasing matches avoiding both extreme corners in their product
must match the first three or the last three coordinates, in order. -/
theorem orient (B : Box a b c d f e)
    (hu : InBox a b c d f e u) (hv : InBox a b c d f e v)
    (ht : InBox a b c d f e t)
    (hn : u ≠ v ∧ u ≠ t ∧ v ≠ t)
    (hg : gap u = gap v ∧ gap u = gap t)
    (avoid : ∀ x y, (x = u ∨ x = v ∨ x = t) → (y = u ∨ y = v ∨ y = t) →
      mix x y ≠ (0,e) ∧ mix x y ≠ (c,0)) :
    (a = d ∧ b = f ∧ gap u = 0 ∧ u.1 ≠ c ∧ v.1 ≠ c ∧ t.1 ≠ c) ∨
    (c-b = e-f ∧ c-a = e-d ∧ gap u = e-c ∧ u.1 ≠ 0 ∧ v.1 ≠ 0 ∧ t.1 ≠ 0) := by
  have hl := B.left
  have hr := B.right
  have corner : ((u.1 ≠ 0 ∧ v.1 ≠ 0 ∧ t.1 ≠ 0) ∨
      (u.2 ≠ e ∧ v.2 ≠ e ∧ t.2 ≠ e)) ∧
      ((u.1 ≠ c ∧ v.1 ≠ c ∧ t.1 ≠ c) ∨
      (u.2 ≠ 0 ∧ v.2 ≠ 0 ∧ t.2 ≠ 0)) := by
    have bad (x y : Cell) (x' : x = u ∨ x = v ∨ x = t) (y' : y = u ∨ y = v ∨ y = t) :
        ¬(x.1 = 0 ∧ y.2 = e) ∧ ¬(x.1 = c ∧ y.2 = 0) := by
      simpa only [mix,ne_eq,Prod.mk.injEq] using avoid x y x' y'
    have h1 := bad u u (by simp) (by simp)
    have h2 := bad u v (by simp) (by simp)
    have h3 := bad u t (by simp) (by simp)
    have h4 := bad v u (by simp) (by simp)
    have h5 := bad v v (by simp) (by simp)
    have h6 := bad v t (by simp) (by simp)
    have h7 := bad t u (by simp) (by simp)
    have h8 := bad t v (by simp) (by simp)
    have h9 := bad t t (by simp) (by simp)
    grind
  clear avoid
  have ne : u.1 ≠ v.1 ∧ u.1 ≠ t.1 ∧ v.1 ≠ t.1 := by
    simp only [ne_eq,Prod.ext_iff,gap] at hn hg
    omega
  have row (x : Int) (hx : x = u.1 ∨ x = v.1 ∨ x = t.1) :
      (x = 0 ∨ x = a ∨ x = b ∨ x = c) ∧
      (x+gap u = 0 ∨ x+gap u = d ∨ x+gap u = f ∨ x+gap u = e) ∧
      (x+gap u = u.2 ∨ x+gap u = v.2 ∨ x+gap u = t.2) := by
    unfold gap at hg ⊢
    rcases hx with rfl|rfl|rfl
    · exact ⟨hu.1,by have := hu.2.1; omega⟩
    · exact ⟨hv.1,by have := hv.2.1; omega⟩
    · exact ⟨ht.1,by have := ht.2.1; omega⟩
  rcases corner with ⟨h|h,g|g⟩
  · have h1 := hu.1
    have h2 := hv.1
    have h3 := ht.1
    grind (splits := 15)
  · have H := match3 hl.2 hr.2 ne (g:=gap u) (by
      intro x hx
      have h0 := row x hx
      grind (splits := 15))
    exact Or.inr (by omega)
  · have H := match3 (And.intro hl.1 hl.2.1) (And.intro hr.1 hr.2.1) ne (g:=gap u) (by
      intro x hx
      have h0 := row x hx
      grind (splits := 15))
    exact Or.inl (by omega)
  · have h1 := hu.2.1
    have h2 := hv.2.1
    have h3 := ht.2.1
    have ne' : u.2 ≠ v.2 ∧ u.2 ≠ t.2 ∧ v.2 ≠ t.2 := by
      unfold gap at hg
      omega
    grind (splits := 15)

def Inside (a b x : Int) := x = 0 ∨ x = a ∨ x = b

/-- The eight possibilities: three choices of the occupied diagonal in
each of the first two families, one choice in each of the last two. -/
def Eight (a b c e k : Int) (w : Cell) :=
  Inside a b k ∧
    ((w = (c,e) ∧ (e = c+b-a ∨ c = e+b-a)) ∨
     (w = (b,e) ∧ e = 2*b-a ∧ k = b) ∨
     (w = (c,b) ∧ c = 2*b-a ∧ k = b))

theorem corner_equations {k : Int} (B : Box a b c a b e)
    (hk : Inside a b k) (hw : InBox a b c a b e w) (hz : InBox a b c a b e z)
    (hn : w ≠ z) (g : gap w = gap z) (ng : gap w ≠ 0)
    (bd : w.1 = c ∨ w.2 = e)
    (p : w.1 = c ∨ z.2 = e ∨ (w.1 = k ∧ z.2 = k))
    (q : z.1 = c ∨ w.2 = e ∨ (z.1 = k ∧ w.2 = k))
    (h1 : mix w z ≠ (0,e) ∧ mix w z ≠ (c,0))
    (h2 : mix z w ≠ (0,e) ∧ mix z w ≠ (c,0)) :
    Eight a b c e k w := by
  have hl := B.left
  have hr := B.right
  refine ⟨hk,?_⟩
  simp only [InBox,Inside,ne_eq,Prod.ext_iff,mix,gap] at hw hz hk hn g ng h1 h2 ⊢
  rcases hw with ⟨wx,wy,h3,h4⟩
  rcases hz with ⟨zx,zy,h5,h6⟩
  rcases bd with hw|hw
  · clear wx
    rcases wy with h|h|h|h <;> grind (splits := 13)
  · clear wy
    rcases wx with h|h|h|h <;> grind (splits := 13)

private theorem subset_bound {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (nd : l₁.Nodup) (h : l₁ ⊆ l₂) : l₁.length ≤ l₂.length :=
  counting id l₁ l₂ nd (fun _ hx => h hx) (fun _ _ _ _ eq => eq)

/-- Extract the three effective holes by complement in the rectangle. -/
theorem holes (B : Box a b c d f e) (xs : List Cell) (nh : xs.Nodup)
    (len : xs.length = 11) (inside : ∀ x ∈ xs, InBox a b c d f e x) :
    ∃ u v w : Cell, InBox a b c d f e u ∧ InBox a b c d f e v ∧ InBox a b c d f e w ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u ∉ xs ∧ v ∉ xs ∧ w ∉ xs ∧
      ∀ x, InBox a b c d f e x → x ∈ xs ∨ x = u ∨ x = v ∨ x = w := by
  let grid : List Cell := [(0,0),(0,d),(0,f),(a,0),(a,d),(a,f),(a,e),
    (b,0),(b,d),(b,f),(b,e),(c,d),(c,f),(c,e)]
  have hl := B.left
  have hr := B.right
  have eq (p : Cell) : p ∈ grid ↔ InBox a b c d f e p := by
    obtain ⟨x,y⟩ := p
    simp only [grid,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,InBox,ne_eq]
    constructor
    · intro h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> grind
    · rintro ⟨hx,hy,h1,h2⟩
      rcases hx with h|h|h|h <;> rcases hy with h'|h'|h'|h' <;> grind
  have ng : grid.Nodup := by
    have ha : a ≠ 0 := by omega
    have hb : b ≠ 0 := by omega
    have hc : c ≠ 0 := by omega
    have hd : d ≠ 0 := by omega
    have hf : f ≠ 0 := by omega
    have he : e ≠ 0 := by omega
    have hab : a ≠ b := by omega
    have hac : a ≠ c := by omega
    have hbc : b ≠ c := by omega
    have hdf : d ≠ f := by omega
    have hde : d ≠ e := by omega
    have hfe : f ≠ e := by omega
    simp [grid,ha.symm,hb.symm,hc.symm,hd.symm,hf.symm,he.symm,hab,hac,hbc,hdf,hde,hfe]
  have size : grid.length = 14 := rfl
  have add (l : List Cell) (h : l.length < 14) :
      ∃ x, InBox a b c d f e x ∧ x ∉ l := by
    apply Classical.byContradiction
    intro h0
    have h1 := subset_bound ng (l₂ := l) (by
      intro x hx
      exact Classical.byContradiction (fun hn => h0 ⟨x,(eq x).mp hx,hn⟩))
    omega
  obtain ⟨u,hu,nu⟩ := add xs (by omega)
  obtain ⟨v,hv,nv⟩ := add (u::xs) (by simp [len])
  obtain ⟨w,hw,nw⟩ := add (v::u::xs) (by simp [len])
  have n3 : (w::v::u::xs).Nodup :=
    List.nodup_cons.mpr ⟨nw,List.nodup_cons.mpr ⟨nv,List.nodup_cons.mpr ⟨nu,nh⟩⟩⟩
  simp only [List.mem_cons,not_or] at nv nw
  refine ⟨u,v,w,hu,hv,hw,Ne.symm nv.1,Ne.symm nw.2.1,Ne.symm nw.1,nu,nv.2,nw.2.2,?_⟩
  intro x hx
  by_cases h : x ∈ w::v::u::xs
  · simp only [List.mem_cons] at h
    grind
  · have n4 := List.nodup_cons.mpr (And.intro h n3)
    have bad := subset_bound n4 (l₂ := grid) (by
      intro p hp
      apply (eq p).mpr
      simp only [List.mem_cons] at hp
      rcases hp with rfl|rfl|rfl|rfl|h' <;> first | assumption | exact inside _ h')
    simp [size,len] at bad

theorem cross_box (B : Box a b c d f e) {x y : Cell}
    (hx : InBox a b c d f e x) (hy : InBox a b c d f e y)
    (n : x ≠ y) (h : total x = total y) :
    InBox a b c d f e (mix x y) := by
  refine ⟨hx.1,hy.2.1,?_⟩
  have hl := B.left
  have hr := B.right
  simp only [InBox,total,mix,ne_eq,Prod.ext_iff] at hx hy n h ⊢
  grind (splits := 15)

theorem get_supply (B : Box a b c d f e) (U : UniqueGap P)
    (inside : ∀ x, P x → InBox a b c d f e x)
    (cov : ∀ x, InBox a b c d f e x → P x ∨ x = u ∨ x = v ∨ x = w)
    (R : Rich P) : Supply P u v w := by
  intro i j k
  obtain ⟨x,y,hx,hy,n,h,xi,xj,xk,yi,yj,yk⟩ := R i j k
  have ca := cov _ (cross_box B (inside x hx) (inside y hy) n h)
  have cb := cov _ (cross_box B (inside y hy) (inside x hx) (Ne.symm n) h.symm)
  have ne : mix x y ≠ mix y x := by
    simp only [mix,ne_eq,Prod.ext_iff] at n ⊢
    grind
  have ge : gap (mix x y) = gap (mix y x) := by
    simp only [gap,mix,total] at h ⊢
    omega
  by_cases ha : P (mix x y)
  · have hb : ¬P (mix y x) := fun hb => ne (U _ _ ha hb ge)
    exact ⟨_,_,Ne.symm ne,ge.symm,cb.resolve_left hb,by grind,hy,hx,yi,yj,yk,xi,xj,xk⟩
  · exact ⟨_,_,ne,ge,ca.resolve_left ha,by grind,hx,hy,xi,xj,xk,yi,yj,yk⟩

/-- When the maximum-difference corner is occupied, even one repeat
between extracted centers is impossible, regardless of the other holes. -/
theorem maximum_corner {N T D : Int} (B : Box a b c d f e)
    (inner : N < T-c) (outer : T+e ≤ 2*N) (ends : 3*N-T-e ≤ D)
    {p q : Cell} (hp : Row a b c p.1 ∧ Row d f e p.2)
    (hq : Row a b c q.1 ∧ Row d f e q.2) :
    total q - total p < D := by
  have hl := B.left
  have hr := B.right
  unfold Row at hp hq
  have l : 0 ≤ p.1 := by omega
  have r : 0 ≤ p.2 := by omega
  have s : q.1 ≤ c := by omega
  have t' : q.2 ≤ e := by omega
  unfold total
  omega

def Free (u v t x : Cell) :=
  x ≠ mix u v ∧ x ≠ mix v u ∧ x ≠ mix u t ∧ x ≠ mix t u ∧
  x ≠ mix v t ∧ x ≠ mix t v ∧ x ≠ u ∧ x ≠ v

theorem free_cell {x : Cell}
    (hu : Inside a b u.1) (hv : Inside a b v.1) (ht : Inside a b t.1)
    (hn : u ≠ v ∧ u ≠ t ∧ v ≠ t)
    (hg : gap u = 0 ∧ gap v = 0 ∧ gap t = 0)
    (hx : InBox a b c a b e x) (h : Free u v t x) :
    x.1 = c ∨ x.2 = e ∨ (x.1 = t.1 ∧ x.2 = t.1) := by
  have h1 : u.2 = u.1 := by have h0 := hg.1; unfold gap at h0; omega
  have h2 : v.2 = v.1 := by have h0 := hg.2.1; unfold gap at h0; omega
  have h3 : t.2 = t.1 := by have h0 := hg.2.2; unfold gap at h0; omega
  have fill (s : Int) (hs : Inside a b s) : s = u.1 ∨ s = v.1 ∨ s = t.1 := by
    simp only [Inside,ne_eq,Prod.ext_iff] at hu hv ht hs hn
    grind (splits := 14)
  have h4 : x.1 = c ∨ x.1 = u.1 ∨ x.1 = v.1 ∨ x.1 = t.1 := by
    rcases hx.1 with h'|h'|h'|h'
    · exact Or.inr (fill _ (Or.inl h'))
    · exact Or.inr (fill _ (Or.inr (Or.inl h')))
    · exact Or.inr (fill _ (Or.inr (Or.inr h')))
    · exact Or.inl h'
  have h5 : x.2 = e ∨ x.2 = u.1 ∨ x.2 = v.1 ∨ x.2 = t.1 := by
    rcases hx.2.1 with h'|h'|h'|h'
    · exact Or.inr (fill _ (Or.inl h'))
    · exact Or.inr (fill _ (Or.inr (Or.inl h')))
    · exact Or.inr (fill _ (Or.inr (Or.inr h')))
    · exact Or.inl h'
  simp only [Free, mix, ne_eq, Prod.ext_iff] at h
  grind

theorem lead (B : Box a b c a b e)
    (hu : Inside a b u.1) (hv : Inside a b v.1) (ht : Inside a b t.1)
    (hn : u ≠ v ∧ u ≠ t ∧ v ≠ t)
    (hg : gap u = 0 ∧ gap v = 0 ∧ gap t = 0)
    (hw : InBox a b c a b e w) (hz : InBox a b c a b e z)
    (h1 : InBox a b c a b e (mix w z)) (h2 : InBox a b c a b e (mix z w))
    (n : w ≠ z) (g : gap w = gap z) (ng : gap w ≠ 0)
    (fw : Free u v t w) (fp : Free u v t (mix w z)) (fq : Free u v t (mix z w)) :
    Eight a b c e t.1 w := by
  have m := free_cell hu hv ht hn hg hw fw
  have bd : w.1 = c ∨ w.2 = e := by unfold gap at ng; grind
  exact corner_equations B ht hw hz n g ng bd (free_cell hu hv ht hn hg h1 fp)
    (free_cell hu hv ht hn hg h2 fq) h1.2.2 h2.2.2

/-- Seven realized sums exclude a completely translated square, since
the two missing corners remove one unordered off-diagonal sum. -/
def Seven (P : Cell → Prop) :=
  ∃ ys : List Int, ys.Nodup ∧ ys.length = 7 ∧ ∀ s ∈ ys, ∃ x, P x ∧ total x = s

theorem not_translated (U : UniqueGap P) (S : Seven P)
    (inside : ∀ x, P x → InBox a b c a b c x) : False := by
  obtain ⟨ys,nd,ny,sur⟩ := S
  obtain ⟨p,hp,_⟩ := mate U (0,0)
  let small := [a,b,a+b,a+c,b+c,total p]
  have sub : ys ⊆ small := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := sur s hs
    by_cases hg : gap (0,0) = gap x
    · rw [hp x hx hg]
      simp [small]
    · have hb := inside x hx
      simp only [InBox,ne_eq,Prod.ext_iff] at hb
      simp only [gap] at hg
      simp only [small,List.mem_cons,List.not_mem_nil,total]
      rcases hb with ⟨h1,h2,h3,h4⟩
      rcases h1 with h|h|h|h <;> rcases h2 with h'|h'|h'|h' <;> omega
  have h := subset_bound nd sub
  simp [ny,small] at h

def turn (c e : Int) (x : Cell) : Cell := (c-x.1,e-x.2)

theorem turn_in (B : Box a b c d f e) {x : Cell} (h : InBox a b c d f e x) :
    InBox (c-b) (c-a) c (e-f) (e-d) e (turn c e x) := by
  have hl := B.left
  have hr := B.right
  simp only [InBox,turn,ne_eq,Prod.ext_iff] at h ⊢
  omega

theorem turn_ne {x y : Cell} (h : x ≠ y) : turn c e x ≠ turn c e y := by
  simp only [turn,ne_eq,Prod.ext_iff] at h ⊢
  omega

theorem turn_free {x : Cell} (h : Free u v t x) :
    Free (turn c e u) (turn c e v) (turn c e t) (turn c e x) :=
  ⟨turn_ne h.1,turn_ne h.2.1,turn_ne h.2.2.1,turn_ne h.2.2.2.1,
    turn_ne h.2.2.2.2.1,turn_ne h.2.2.2.2.2.1,turn_ne h.2.2.2.2.2.2.1,
    turn_ne h.2.2.2.2.2.2.2⟩

/-- The witness records the two empty shared diagonals u,v, the occupied
diagonal t, and the last hole w. The second orientation reverses both axes. -/
def Normal (P : Cell → Prop) (a b c d f e : Int) :=
  ∃ u v t w : Cell, ¬P u ∧ ¬P v ∧ P t ∧ ¬P w ∧
  (∀ x, InBox a b c d f e x → P x ∨ x = u ∨ x = v ∨ x = w) ∧
  ((a = d ∧ b = f ∧ gap u = 0 ∧ gap v = 0 ∧ gap t = 0 ∧
    u.1 ≠ c ∧ v.1 ≠ c ∧ Eight a b c e t.1 w) ∨
   (c-b = e-f ∧ c-a = e-d ∧ gap u = e-c ∧ gap v = e-c ∧ gap t = e-c ∧
    u.1 ≠ 0 ∧ v.1 ≠ 0 ∧ Eight (c-b) (c-a) c e (c-t.1) (turn c e w)))

theorem classify_four (B : Box a b c d f e)
    (inside : ∀ x, P x → InBox a b c d f e x)
    (hu : InBox a b c d f e u) (hv : InBox a b c d f e v)
    (hw : InBox a b c d f e w)
    (cov : ∀ x, InBox a b c d f e x → P x ∨ x = u ∨ x = v ∨ x = w)
    (nu : ¬P u) (nv : ¬P v) (nw : ¬P w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (eq : gap u = gap v) (ng : gap u ≠ gap w)
    (mt : t = u ∨ P t ∧ gap u = gap t) (mz : z = w ∨ P z ∧ gap w = gap z)
    (H : Four P u v t w z) : Normal P a b c d f e := by
  obtain ⟨p,q,uv',ut',vt'⟩ := edge_forced H
  have pt : P t ∧ gap u = gap t := mt.resolve_left (by
    intro h
    subst t
    exact nu ut'.1)
  have pz : P z ∧ gap w = gap z := mz.resolve_left (by
    intro h
    subst z
    exact nw p)
  have hn : u ≠ v ∧ u ≠ t ∧ v ≠ t := ⟨uv,by grind,by grind⟩
  have avoid : ∀ x y, (x = u ∨ x = v ∨ x = t) → (y = u ∨ y = v ∨ y = t) →
      mix x y ≠ (0,e) ∧ mix x y ≠ (c,0) := by
    intro x y hx hy
    have hh : InBox a b c d f e (mix x y) := by
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
      · exact hu
      · exact inside _ uv'.1
      · exact inside _ ut'.1
      · exact inside _ uv'.2.1
      · exact hv
      · exact inside _ vt'.1
      · exact inside _ ut'.2.1
      · exact inside _ vt'.2.1
      · exact inside _ pt.1
    exact hh.2.2
  have free : Free u v t w ∧ Free u v t (mix w z) ∧ Free u v t (mix z w) := by
    unfold Free
    unfold Apart at uv' ut' vt'
    grind
  have nz : w ≠ z := by grind
  have ht := inside _ pt.1
  have hz := inside _ pz.1
  have hp := inside _ p
  have hq := inside _ q
  refine ⟨u,v,t,w,nu,nv,pt.1,nw,cov,?_⟩
  rcases orient B hu hv ht hn ⟨eq,pt.2⟩ avoid with
    ⟨ad,bf,gu,x,y,s⟩ | ⟨h1,h2,gu,x,y,s⟩
  · subst d f
    have gv := eq.symm.trans gu
    have gt := pt.2.symm.trans gu
    refine Or.inl ⟨rfl,rfl,gu,gv,gt,x,y,?_⟩
    have fst (m : Cell) (hm : InBox a b c a b e m) (h : m.1 ≠ c) : Inside a b m.1 := by
      have := hm.1
      unfold Inside
      grind
    exact lead B (fst _ hu x) (fst _ hv y) (fst _ ht s) hn ⟨gu,gv,gt⟩ hw hz hp hq
      nz pz.2 (by grind) free.1 free.2.1 free.2.2
  · have gv := eq.symm.trans gu
    have gt := pt.2.symm.trans gu
    refine Or.inr ⟨h1,h2,gu,gv,gt,x,y,?_⟩
    have l := B.left
    have r := B.right
    have bb : Box (c-b) (c-a) c (c-b) (c-a) e := by constructor <;> omega
    have fst (m : Cell) (hm : InBox a b c d f e m) (h : m.1 ≠ 0) :
        Inside (c-b) (c-a) (turn c e m).1 := by
      have := hm.1
      unfold Inside turn
      omega
    have loc (m : Cell) (hm : InBox a b c d f e m) :
        InBox (c-b) (c-a) c (c-b) (c-a) e (turn c e m) := by
      have h := turn_in B hm
      rwa [← h1,← h2] at h
    refine lead (u:=turn c e u) (v:=turn c e v) (t:=turn c e t)
      (w:=turn c e w) (z:=turn c e z) bb (fst _ hu x) (fst _ hv y) (fst _ ht s)
      ⟨turn_ne uv,turn_ne hn.2.1,turn_ne hn.2.2⟩ ?_ (loc _ hw) (loc _ hz)
      (loc _ hp) (loc _ hq) (turn_ne nz) ?_ ?_ (turn_free free.1)
      (turn_free free.2.1) (turn_free free.2.2)
    · simp only [gap,turn] at gu gv gt ⊢
      omega
    · have := pz.2
      simp only [gap,turn] at this ⊢
      omega
    · simp only [gap,turn] at gu ng ⊢
      omega

theorem tied (B : Box a b c d f e) (U : UniqueGap P) (S : Seven P)
    (inside : ∀ x, P x → InBox a b c d f e x)
    (hu : InBox a b c d f e u) (hv : InBox a b c d f e v)
    (hw : InBox a b c d f e w)
    (cov : ∀ x, InBox a b c d f e x → P x ∨ x = u ∨ x = v ∨ x = w)
    (nu : ¬P u) (nv : ¬P v) (nw : ¬P w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (eq : gap u = gap v) (R : Supply P u v w) : Normal P a b c d f e := by
  obtain ⟨t,z,mt,mz,H⟩ := supply_edges U R eq
  by_cases ng : gap u = gap w
  · have pt : P t ∧ gap u = gap t := mt.resolve_left (by
      intro he
      subst t
      have r := H (mix u v) (mix u w) (mix v w)
      simp only [ng, ↓reduceIte] at r
      unfold Edge at r
      have h0 : ¬ P (mix u u) := nu
      grind)
    have ht := inside _ pt.1
    obtain ⟨h1,h2,h3⟩ := four_translate (u:=u) (v:=v) (w:=w) (t:=t) B
      (by intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
      ⟨uv,uw,by grind,vw,by grind,by grind⟩ ⟨eq,ng,pt.2⟩
    subst d f e
    exact False.elim (not_translated U S inside)
  · exact classify_four B inside hu hv hw cov nu nv nw uv uw vw eq ng mt mz
      (by intro i j k; simpa only [ng, ↓reduceIte] using H i j k)

/-- The extracted eleven-cell packet. No hypothesis about equal-gap
fibers, multiplicities, the positions of its three interior holes,
or the choice of orientation is needed. -/
theorem eight_shapes (B : Box a b c d f e) (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11)
    (ns : ys.Nodup) (ny : ys.length = 7)
    (inside : ∀ x ∈ xs, InBox a b c d f e x)
    (U : UniqueGap (· ∈ xs))
    (cover : ∀ x ∈ xs, total x ∈ ys)
    (onto : ∀ s ∈ ys, ∃ x ∈ xs, total x = s) :
    Normal (· ∈ xs) a b c d f e := by
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw,nu,nv,nw,cov⟩ := holes B xs nd nx inside
  have S : Seven (· ∈ xs) := ⟨ys,ns,ny,onto⟩
  have R := get_supply B U inside cov (rich_of_packet xs ys nd nx (by omega) cover)
  rcases supply_tie U R with h|h|h
  · exact tied B U S inside hu hv hw cov nu nv nw uv uw vw h R
  · exact tied B U S inside hu hw hv (by intro x hx; have := cov x hx; grind)
      nu nw nv uw uv (Ne.symm vw) h (permute_supply R).1
  · exact tied B U S inside hv hw hu (by intro x hx; have := cov x hx; grind)
      nv nw nu vw (Ne.symm uv) (Ne.symm uw) h (permute_supply R).2
#print axioms eight_shapes
#print axioms maximum_corner

/-- A counterexample to inferring a shared three-by-three translate
from counts and distinct gaps when only the maximum corner is missing. -/
theorem single_hole_control :
    ∃ xs : List Cell, xs.length = 11 ∧ (xs.map gap).Nodup ∧
      (xs.map total).eraseDups.length = 7 ∧ (3,0) ∈ xs ∧ (0,8) ∉ xs ∧
      (∀ p ∈ xs, Row 1 2 3 p.1 ∧ Row 2 4 8 p.2) ∧
      ¬ ((1:Int) = 2 ∧ (2:Int) = 4) ∧
      ¬ ((3:Int)-2 = 8-4 ∧ (3:Int)-1 = 8-2) := by
  refine ⟨[(0,2),(0,4),(1,2),(1,4),(1,8),(2,0),(2,2),(2,8),(3,0),(3,2),(3,8)],?_⟩
  unfold Row
  decide
#print axioms single_hole_control

/-- The loss h from the maximum occupied difference confines every
repeat between extracted centers to a strict combined margin 2h.
In particular the maximum corner itself (h = 0) forbids all repeats. -/
theorem margin {N T D h s r : Int}
    (inner : N < T-c) (outer : T+e-h ≤ 2*N) (ends : 3*N-T-e ≤ D)
    (step : r-s = D) :
    s+(c+e-r) < 2*h ∧ (s < h ∨ c+e-r < h) ∧
    (2*h ≤ D → c+e < 2*D) := by omega

/-- If one of the two neighbors of the missing maximum is occupied,
its loss is a consecutive outer gap. Hence a third extracted hit
cannot follow, and a repeat must start on the first row or end on
the last column when both neighbors are occupied. -/
theorem neighboring_corners {N T D : Int}
    (B : Box a b c d f e) (inner : N < T-c)
    (top : T+f ≤ 2*N) (side : T+e-a ≤ 2*N)
    (ends : 3*N-T-e ≤ D) (first : 2*a ≤ D)
    {p q : Cell} (hp : Row a b c p.1 ∧ Row d f e p.2)
    (hq : Row a b c q.1 ∧ Row d f e q.2)
    (step : total q - total p = D) :
    c+e < 2*D ∧ (p.1 = 0 ∨ q.2 = e) := by
  have hl := B.left
  have hr := B.right
  have diff : T+e-a ≤ 2*N := side
  have diff' : T+e-(e-f) ≤ 2*N := by clear hp hq; omega
  have h1 := margin (h:=a) inner diff ends step
  have h2 := margin (h:=e-f) inner diff' ends step
  refine ⟨h1.2.2 first,?_⟩
  unfold Row at hp hq
  have hp1 := hp.1
  have hp2 := hp.2
  have hq1 := hq.1
  have hq2 := hq.2
  clear hp hq
  have px : p.1 = 0 ∨ a ≤ p.1 := by clear hp2 hq1 hq2 h1 h2; omega
  have py : 0 ≤ p.2 := by clear hp1 hq1 hq2 h1 h2; omega
  have qx : q.1 ≤ c := by clear hp1 hp2 hq2 h1 h2; omega
  have qy : q.2 = e ∨ q.2 ≤ f := by clear hp1 hp2 hq1 h1 h2; omega
  clear hp1 hp2 hq1 hq2
  unfold total at h1 h2
  omega
#print axioms neighboring_corners

#print axioms rich_of_packet
#print axioms supply_tie
#print axioms edge_forced
end Erdos650.Book

import Init

namespace Erdos650PureThree.Diagonal

variable {L R : Int → Prop} {E : Int → Int → Prop} {d : Int}

/-- The full rectangle is occupied away from a single difference d.
No assumption is made on which cells of that diagonal survive. -/
structure Grid (L R : Int → Prop) (E : Int → Int → Prop) (d : Int) : Prop where
  inside : ∀ {x y}, E x y → L x ∧ R y
  full : ∀ {x y}, L x → R y → y - x ≠ d → E x y
  unique : ∀ {x y u v}, E x y → E u v → y - x = v - u → x = u

def aligned (L R : Int → Prop) (d x : Int) := L x ∧ R (x+d)

/-- Each equal-sum pair is precisely a transposition of aligned rows. -/
theorem swap_iff (g : Grid L R E d) {x u y v : Int} (ne : x ≠ u) :
    E x y ∧ E u v ∧ x+y = u+v ↔
    aligned L R d x ∧ aligned L R d u ∧ y = u+d ∧ v = x+d := by
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨lx,ry⟩ := g.inside a
    obtain ⟨lu,rv⟩ := g.inside b
    have eq : v - x = d := by
      apply Classical.byContradiction
      intro away
      exact ne (g.unique (g.full lx rv away) (g.full lu ry (by omega)) (by omega))
    exact ⟨⟨lx,by rwa [show x+d = v by omega]⟩,
      ⟨lu,by rwa [show u+d = y by omega]⟩,by omega,by omega⟩
  · rintro ⟨⟨lx,rx⟩,⟨lu,ru⟩,rfl,rfl⟩
    exact ⟨g.full lx ru (by omega),g.full lu rx (by omega),by omega⟩

/-- The aligned rows form a Sidon set, including sums of doubles. -/
theorem sidon (g : Grid L R E d) {x y u v : Int}
    (a : aligned L R d x) (b : aligned L R d y)
    (c : aligned L R d u) (e : aligned L R d v) (h : x+y = u+v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases eq : x = u
  · exact .inl ⟨eq,by omega⟩
  have t := g.unique (g.full a.1 c.2 (by omega)) (g.full e.1 b.2 (by omega)) (by omega)
  exact .inr ⟨t,by omega⟩

/-- Thus every repeated sum has exactly one ordered x < u representation
by two aligned rows, even if neither diagonal cell is occupied. -/
theorem repeated_iff (g : Grid L R E d) (s : Int) :
    (∃ x u y v, x < u ∧ E x y ∧ E u v ∧ x+y = s ∧ u+v = s) ↔
    ∃ x u, x < u ∧ aligned L R d x ∧ aligned L R d u ∧ x+u+d = s := by
  constructor
  · rintro ⟨x,u,y,v,h,a,b,r,t⟩
    obtain ⟨l,m,i,_⟩ := (swap_iff g (show x ≠ u by omega)).mp ⟨a,b,by omega⟩
    exact ⟨x,u,h,l,m,by omega⟩
  · rintro ⟨x,u,h,l,m,r⟩
    obtain ⟨a,b,_⟩ := (swap_iff g (y := u+d) (v := x+d) (show x ≠ u by omega)).mpr ⟨l,m,rfl,rfl⟩
    exact ⟨x,u,u+d,x+d,h,a,b,by omega,by omega⟩

theorem unique_pair (g : Grid L R E d) {x y u v : Int}
    (a : aligned L R d x) (b : aligned L R d y)
    (c : aligned L R d u) (e : aligned L R d v)
    (xy : x < y) (uv : u < v) (h : x+y+d = u+v+d) : x = u ∧ y = v := by
  have := sidon g a b c e (by omega)
  omega

#print axioms unique_pair
#print axioms swap_iff
#print axioms sidon
#print axioms repeated_iff
end Erdos650PureThree.Diagonal

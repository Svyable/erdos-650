import Shapes
import Repeat

namespace Erdos650.Book

variable {a b c d f e : Int} {P : Cell → Prop}

/-- Realized sums after translation. -/
def Centers (P : Cell → Prop) (s : Int) := ∃ x, P x ∧ total x = s

theorem into_grid {t w : Cell}
    (inside : ∀ x, P x → InBox a b c a b e x)
    (U : UniqueGap P) (pt : P t) (gt : gap t = 0)
    (nw : ¬P w) (H : Eight a b c e t.1 w) (ha : 0 < a) (hb : a < b) :
    Grid a b c e (Centers P) := by
  refine ⟨fun x y => P (x,y),?_,?_,?_⟩
  · rintro s ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨x,y,h,rfl⟩
  · intro x y h
    simpa only [InBox,ne_eq,Prod.mk.injEq] using inside (x,y) h
  · have diag (k : t.1 = b) : ¬P (0,0) ∧ ¬P (a,a) := by
      constructor
      · intro h
        have ht := U (0,0) t h pt (by rw [gt]; rfl)
        have := congrArg Prod.fst ht
        change (0:Int) = t.1 at this
        omega
      · intro h
        have ht := U (a,a) t h pt (by rw [gt]; simp [gap])
        have := congrArg Prod.fst ht
        change a = t.1 at this
        omega
    rcases H with ⟨_,⟨rfl,r⟩|⟨rfl,r,k⟩|⟨rfl,r,k⟩⟩
    · exact Or.inl ⟨r,nw⟩
    · exact Or.inr ⟨(diag k).1,(diag k).2,Or.inl ⟨r,nw⟩⟩
    · exact Or.inr ⟨(diag k).1,(diag k).2,Or.inr ⟨r,nw⟩⟩

def Reversed (P : Cell → Prop) (c e : Int) (x : Cell) := P (turn c e x)

theorem orientation_grids (B : Box a b c d f e)
    (inside : ∀ x, P x → InBox a b c d f e x)
    (U : UniqueGap P) (N : Normal P a b c d f e) :
    (a = d ∧ b = f ∧ Grid a b c e (Centers P)) ∨
    (c-b = e-f ∧ c-a = e-d ∧ Grid (c-b) (c-a) c e (Centers (Reversed P c e))) := by
  obtain ⟨u,v,t,w,_,_,pt,nw,_,h⟩ := N
  rcases h with ⟨ad,bf,_,_,gt,_,_,h⟩ | ⟨h1,h2,_,_,gt,_,_,h⟩
  · subst d f
    exact Or.inl ⟨rfl,rfl,into_grid inside U pt gt nw h B.left.1 B.left.2.1⟩
  · have inv (x : Cell) : turn c e (turn c e x) = x := by
      simp only [turn,Prod.ext_iff]
      omega
    have ins (x : Cell) (hx : Reversed P c e x) : InBox (c-b) (c-a) c (c-b) (c-a) e x := by
      have := turn_in B (inside _ hx)
      rwa [inv,← h1,← h2] at this
    have uniq : UniqueGap (Reversed P c e) := by
      intro x y hx hy eq
      have he : gap (turn c e x) = gap (turn c e y) := by
        simp only [gap,turn] at eq ⊢
        omega
      have hh := congrArg (turn c e) (U _ _ hx hy he)
      rwa [inv,inv] at hh
    have hl := B.left
    refine Or.inr ⟨h1,h2,into_grid (t:=turn c e t) (w:=turn c e w) ins uniq ?_ ?_ ?_ h
      (by omega) (by omega)⟩
    · simpa only [Reversed,inv] using pt
    · simp only [gap,turn] at gt ⊢
      omega
    · simpa only [Reversed,inv] using nw

#print axioms orientation_grids

theorem transpose_grid {S : Int → Prop} (G : Grid a b c e S) : Grid a b e c S := by
  obtain ⟨Q,cover,box,cut⟩ := G
  refine ⟨fun x y => Q y x,?_,?_,?_⟩
  · intro s hs
    obtain ⟨x,y,hxy,h⟩ := cover s hs
    exact ⟨y,x,hxy,by omega⟩
  · intro x y h
    obtain ⟨v,u,g,k⟩ := box y x h
    exact ⟨u,v,fun h' => k ⟨h'.2,h'.1⟩,fun h' => g ⟨h'.2,h'.1⟩⟩
  · rcases cut with ⟨h,n⟩ | ⟨g,k,h⟩
    · exact Or.inl ⟨Or.symm h,n⟩
    · exact Or.inr ⟨g,k,Or.symm h⟩

/-- The row alternatives before choosing which end contains the shared square.
D is twice the actual step. -/
def PacketRow (P : Cell → Prop) (a b c d f e T N D : Int) :=
  Gaps a e T N D ∧ 2*(e-f) ≤ D ∧
    ∃ p q : Cell, P p ∧ P q ∧ total q = total p+D ∧
    ∃ l, Row a b c l ∧ T+total p = 2*l+D ∧
    (Centers P (total q+D) ∨ ∃ r, Row d f e r ∧ T+total q+D = 2*(T+r))


theorem occupied_neighbors (B : Box a b c d f e)
    (H : Normal P a b c d f e) : P (0,f) ∧ P (a,e) := by
  obtain ⟨u,v,t,w,_,_,_,_,cov,h⟩ := H
  have l := B.left
  have r := B.right
  have x := cov (0,f) ⟨Or.inl rfl,Or.inr (Or.inr (Or.inl rfl)),by simp only [ne_eq,Prod.mk.injEq]; omega⟩
  have y := cov (a,e) ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr (Or.inr rfl)),by simp only [ne_eq,Prod.mk.injEq]; omega⟩
  have holes : (0,f) ≠ u ∧ (0,f) ≠ v ∧ (0,f) ≠ w ∧ (a,e) ≠ u ∧ (a,e) ≠ v ∧ (a,e) ≠ w := by
    clear x y cov
    rcases h with ⟨ad,bf,g1,g2,_,_,_,⟨_,h⟩⟩|⟨ad,bf,g1,g2,_,nu,nv,⟨_,h⟩⟩
    · simp only [ne_eq,Prod.ext_iff,gap] at g1 g2 h ⊢
      omega
    · simp only [ne_eq,Prod.ext_iff,gap,turn] at g1 g2 h ⊢
      omega
  grind

theorem packet_no_three {T N : Int} (B : Box a b c d f e)
    (band : N < T-c)
    (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11)
    (ns : ys.Nodup) (ny : ys.length = 7)
    (inside : ∀ x ∈ xs, InBox a b c d f e x)
    (U : UniqueGap (· ∈ xs))
    (cover : ∀ x ∈ xs, total x ∈ ys)
    (onto : ∀ s ∈ ys, ∃ x ∈ xs, total x = s)
    (steps : ∀ x ∈ xs, T + gap x ≤ 2*N)
    (D : Fin 3 → Int) (inj : Function.Injective D)
    (rows : ∀ i, PacketRow (· ∈ xs) a b c d f e T N (D i)) : False := by
  have H := eight_shapes B xs ys nd nx ns ny inside U cover onto
  obtain ⟨x,y⟩ := occupied_neighbors B H
  have top : T+f ≤ 2*N := by simpa [gap] using steps _ x
  have side : T+e-a ≤ 2*N := by
    have h := steps _ y
    simp only [gap] at h
    omega
  have hl := B.left
  have hr := B.right
  rcases orientation_grids B inside U H with ⟨ad,bf,G⟩ | ⟨h1,h2,G⟩
  · subst d f
    apply no_three (T:=T) (N:=N) ⟨hl.1,hl.2.1,hl.2.2,hr.2.2,band,top,side⟩ G D inj
    intro i
    obtain ⟨g,_,p,q,hp,hq,eq,l,loc,le,tail⟩ := rows i
    exact ⟨g,_,_,l,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,eq,loc,le,tail⟩
  · have F : Frame (c-b) (c-a) e c (T+e-c) N := by constructor <;> omega
    apply no_three F (transpose_grid G) D inj
    intro i
    obtain ⟨g,right,p,q,hp,hq,eq,l,loc,le,tail⟩ := rows i
    have rev (x : Cell) (hx : x ∈ xs) :
        Centers (Reversed (· ∈ xs) c e) (c+e-total x) := by
      refine ⟨turn c e x,?_,?_⟩
      · have inv : turn c e (turn c e x) = x := by simp only [turn,Prod.ext_iff]; omega
        unfold Reversed
        rwa [inv]
      · simp only [turn,total]
        omega
    have ends := g.ends
    rcases tail with ⟨z,hz,zt⟩ | ⟨r,rloc,re⟩
    · have pp := inside p hp
      have qq := inside q hq
      have zz := inside z hz
      have hd := (neighboring_corners (p:=p) (q:=q) B band top side ends g.first
        ⟨pp.1,pp.2.1⟩ ⟨qq.1,qq.2.1⟩ (by omega)).1
      have x1 := pp.1
      have y1 := pp.2.1
      have x2 := zz.1
      have y2 := zz.2.1
      unfold total at eq zt
      have lo : 0 ≤ p.1+p.2 := by clear x2 y2; omega
      have hi : z.1+z.2 ≤ c+e := by clear x1 y1; omega
      omega
    · refine ⟨⟨by omega,by rw [h1]; exact right⟩,_,_,e-r,rev q hq,rev p hp,by omega,?_,by omega,
        Or.inr ⟨c-l,?_,by omega⟩⟩
      · unfold Row at rloc
        omega
      · unfold Row at loc
        omega

#print axioms packet_no_three
end Erdos650.Book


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

/-- After subtracting the smallest left mark O, let L be the floor
of the translated window origin. The integer interval L < z < L+3N
is contained in the open window even at integral alignment. Allowing
an arbitrary common O keeps all divisibility tests on the same window. -/
structure Bands (a b c d f e L T N : Int) : Prop where
  left : L < 0
  leftEnd : c ≤ L+N
  right : L+2*N < T
  rightEnd : T+e ≤ L+3*N

def Fits (P : Cell → Prop) (a b c d f e L T N O m : Int) :=
  ∀ z : Int, m ∣ z+O → L < z → z < L+3*N →
    (z ≤ L+N → Row a b c z) ∧
    (L+N < z → z ≤ L+2*N → Centers P (2*z-T)) ∧
    (L+2*N < z → Row d f e (z-T))

def Twice (L N O m : Int) :=
  ∃ x y : Int, L+N < x ∧ x < y ∧ y ≤ L+2*N ∧ m ∣ x+O ∧ m ∣ y+O

private theorem next_multiple (u O m : Int) (hm : 0 < m) :
    ∃ z : Int, u ≤ z ∧ z < u+m ∧ m ∣ z+O := by
  let r := -(u+O)
  have h := Int.emod_add_mul_ediv r m
  have h0 := Int.emod_nonneg r (by omega : m ≠ 0)
  have h1 := Int.emod_lt_of_pos r hm
  refine ⟨u+r%m,by omega,by omega,-(r/m),?_⟩
  rw [Int.mul_neg]
  unfold r at *
  omega

theorem extract_row {L T N O m : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N)
    (hm : 0 < m) (fit : Fits P a b c d f e L T N O m)
    (twice : Twice L N O m) :
    PacketRow P a b c d f e T N (2*m) := by
  obtain ⟨x,y,hx,xy,hy,dx,dy⟩ := twice
  have hl := B.left
  have hr := B.right
  obtain ⟨hL,hc,hT,he⟩ := W
  have sep (u v : Int) (du : m ∣ u+O) (dv : m ∣ v+O) (lt : u < v) : u+m ≤ v := by
    have dd := Int.dvd_sub dv du
    have vv := Int.le_of_dvd (by omega : 0 < v+O-(u+O)) dd
    omega
  have hxy := sep x y dx dy xy
  have mn : m < N := by omega
  have leftgap : a ≤ m := by
    obtain ⟨z,l,r,dz⟩ := next_multiple 1 O m hm
    have row := (fit z dz (by omega) (by omega)).1
    by_cases zz : z ≤ L+N
    · have h := row zz
      unfold Row at h
      omega
    · omega
  have rightgap : e-f ≤ m := by
    obtain ⟨z,l,r,dz⟩ := next_multiple (T+f+1) O m hm
    by_cases zz : z < L+3*N
    · have h := (fit z dz (by omega) zz).2.2 (by omega)
      unfold Row at h
      omega
    · omega
  have lo : 0 ≤ L+m := by
    obtain ⟨z,l,r,dz⟩ := next_multiple (L+1) O m hm
    have h := (fit z dz (by omega) (by omega)).1 (by omega)
    unfold Row at h
    omega
  have hi : L+3*N-m ≤ T+e := by
    obtain ⟨z,l,r,dz⟩ := next_multiple (L+3*N-m) O m hm
    have h := (fit z dz (by omega) (by omega)).2.2 (by omega)
    unfold Row at h
    omega
  obtain ⟨s,l,r,ds⟩ := next_multiple (L+N+1) O m hm
  have sy : s+m ≤ y := by
    by_cases h : s < x
    · have := sep s x ds dx h
      omega
    · by_cases g : x < s
      · have := sep x s dx ds g
        omega
      · omega
  have add (z : Int) (dz : m ∣ z+O) : m ∣ z+m+O := by
    rw [show z+m+O = z+O+m by omega]
    exact Int.dvd_add dz (Int.dvd_refl m)
  have dp : m ∣ s-m+O := by
    rw [show s-m+O = s+O-m by omega]
    exact Int.dvd_sub ds (Int.dvd_refl m)
  have pre := (fit (s-m) dp (by omega) (by omega)).1 (by omega)
  obtain ⟨p,hp,sp⟩ := (fit s ds (by omega) (by omega)).2.1 (by omega) (by omega)
  obtain ⟨q,hq,sq⟩ := (fit (s+m) (add s ds) (by omega) (by omega)).2.1 (by omega) (by omega)
  refine ⟨⟨by omega,by omega⟩,by omega,p,q,hp,hq,by omega,s-m,pre,by omega,?_⟩
  have post := fit (s+m+m) (add _ (add s ds)) (by omega) (by omega)
  by_cases h : s+m+m ≤ L+2*N
  · rw [show total q + 2*m = 2*(s+m+m)-T by omega]
    exact Or.inl (post.2.1 (by omega) h)
  · exact Or.inr ⟨s+m+m-T,post.2.2 (by omega),by omega⟩

theorem window_no_three {L T N O : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11)
    (ns : ys.Nodup) (ny : ys.length = 7)
    (inside : ∀ x ∈ xs, InBox a b c d f e x)
    (U : UniqueGap (· ∈ xs))
    (cover : ∀ x ∈ xs, total x ∈ ys)
    (onto : ∀ s ∈ ys, ∃ x ∈ xs, total x = s)
    (steps : ∀ x ∈ xs, T + gap x ≤ 2*N)
    (m : Fin 3 → Int) (inj : Function.Injective m)
    (pos : ∀ i, 0 < m i)
    (fits : ∀ i, Fits (· ∈ xs) a b c d f e L T N O (m i))
    (twice : ∀ i, Twice L N O (m i)) : False := by
  have hc := W.leftEnd
  have ht := W.right
  apply packet_no_three B (T:=T) (N:=N) (by omega) xs ys nd nx ns ny inside U cover onto steps
    (fun i => 2*m i)
  · intro i j h
    change 2*m i = 2*m j at h
    exact inj (by omega)
  · exact fun i => extract_row B W (pos i) (fits i) (twice i)

#print axioms window_no_three

/-! A shape-free repeat bound. We only need the two upper bounds from
the cells (0,f) and (a,e). No injectivity of differences, number of
centers, occupancy of the minimum, or collision pattern is required. -/

def InPools (a b c d f e : Int) (P : Cell → Prop) :=
  ∀ p, P p → Row a b c p.1 ∧ Row d f e p.2

private theorem center_bounds {s : Int} (B : Box a b c d f e)
    (I : InPools a b c d f e P) (h : Centers P s) :
    0 ≤ s ∧ s ≤ c+e ∧ (s < a → s ≤ f ∨ e ≤ s) ∧
    (c+e-s < e-f → s ≥ a+e ∨ s ≤ e) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨px,py⟩ := I p hp
  have l := B.left
  have r := B.right
  unfold Row at px py
  unfold total
  rcases px with h|h|h|h <;> rcases py with k|k|k|k <;> omega

private theorem spacing {u v m O : Int} (du : m ∣ u+O) (dv : m ∣ v+O) (lt : u < v) :
    u+m ≤ v := by
  have dd := Int.dvd_sub dv du
  have vv := Int.le_of_dvd (by omega : 0 < v+O-(u+O)) dd
  omega

private theorem five_or_six {m t : Int} (h : m ∣ t)
    (lo : 5*m ≤ t) (hi : t < 7*m) : 5*m = t ∨ 6*m = t := by
  have d5 : m ∣ 5*m := ⟨5,Int.mul_comm _ _⟩
  have d6 : m ∣ 6*m := ⟨6,Int.mul_comm _ _⟩
  by_cases e5 : 5*m = t
  · exact Or.inl e5
  have h5 := Int.le_of_dvd (by omega : 0 < t-5*m) (Int.dvd_sub h d5)
  by_cases e6 : 6*m = t
  · exact Or.inr e6
  have h6 := Int.le_of_dvd (by omega : 0 < t-6*m) (Int.dvd_sub h d6)
  omega

/-- A half-width repeat pins an end gap. Otherwise the entire span
is exactly five or six steps. The first two bounds are shared across
all the rows, including those not attaining either endpoint. -/
def SpanLaw (L T e N m : Int) :=
  -L ≤ m ∧ L+3*N-(T+e) ≤ m ∧ 2*m ≤ N ∧
    (5*m = T+e ∨ 6*m = T+e ∨
      (2*m = N ∧ (N ≤ -2*L ∨ N ≤ 2*(L+3*N-(T+e)))))

theorem span_law {L T N O m : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (I : InPools a b c d f e P)
    (top : T+f ≤ 2*N) (side : T+e-a ≤ 2*N)
    (hm : 0 < m) (fit : Fits P a b c d f e L T N O m) (twice : Twice L N O m) :
    SpanLaw L T e N m := by
  have gaps := (extract_row B W hm fit twice).1
  have g := gaps.first
  have ends := gaps.ends
  have hl := B.left
  have hr := B.right
  obtain ⟨hL,hc,hT,he⟩ := W
  obtain ⟨x,y,hx,xy,hy,dx,dy⟩ := twice
  have sep := spacing dx dy xy
  have px := (fit x dx (by omega) (by omega)).2.1 hx (by omega)
  have py := (fit y dy (by omega) (by omega)).2.1 (by omega) hy
  obtain ⟨xl,_,xs,_⟩ := center_bounds B I px
  obtain ⟨_,yu,_,ys⟩ := center_bounds B I py
  have width : c+e < 4*m := by omega
  have small : N < 3*m := by
    apply Classical.byContradiction
    intro h
    obtain ⟨j,jl,ju,dj⟩ := next_multiple (L+N+1) O m hm
    have add (z : Int) (dz : m ∣ z+O) : m ∣ z+m+O := by
      rw [show z+m+O = z+O+m by omega]
      exact Int.dvd_add dz (dvd_refl m)
    have p := (fit j dj (by omega) (by omega)).2.1 (by omega) (by omega)
    have q := (fit (j+m+m) (add _ (add _ dj)) (by omega) (by omega)).2.1 (by omega) (by omega)
    have j1 := (center_bounds B I p).1
    have j2 := (center_bounds B I q).2.1
    omega
  obtain ⟨u,ul,uu,du⟩ := next_multiple (L+1) O m hm
  obtain ⟨v,vl,vu,dv⟩ := next_multiple (L+3*N-m) O m hm
  have left : u = 0 ∨ a ≤ u := by
    have := (fit u du (by omega) (by omega)).1 (by omega)
    unfold Row at this
    omega
  have right : v = T+e ∨ v ≤ T+f := by
    have := (fit v dv (by omega) (by omega)).2.2 (by omega)
    unfold Row at this
    omega
  have xlo (h : u = 0) : 2*m ≤ x := by
    have dp : m ∣ x-m+O := by
      rw [show x-m+O = x+O-m by omega]
      exact Int.dvd_sub dx (dvd_refl m)
    have := spacing du dp (by omega)
    omega
  have yhi (h : v = T+e) : y+2*m ≤ T+e := by
    have dq : m ∣ y+m+O := by
      rw [show y+m+O = y+O+m by omega]
      exact Int.dvd_add dy (dvd_refl m)
    have := spacing dq dv (by omega)
    omega
  refine ⟨by omega,by omega,?_⟩
  rcases left with h|h <;> rcases right with k|k
  · have x1 := xlo h
    have y1 := yhi k
    have div : m ∣ T+e := by
      rw [show T+e = (v+O)-(u+O) by omega]
      exact Int.dvd_sub dv du
    have opt := five_or_six div (by omega) (by omega)
    exact ⟨by omega,Or.imp_right Or.inl opt⟩
  · have x1 := xlo h
    have sx := xs (by omega)
    exact ⟨by omega,Or.inr (Or.inr ⟨by omega,Or.inl (by omega)⟩)⟩
  · have y1 := yhi k
    have sy := ys (by omega)
    exact ⟨by omega,Or.inr (Or.inr ⟨by omega,Or.inr (by omega)⟩)⟩
  · omega

theorem span_no_three {L T e N : Int} (m : Fin 3 → Int) (inj : Function.Injective m)
    (h : ∀ i, SpanLaw L T e N (m i)) : False := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h01 : m 0 ≠ m 1 := fun heq => absurd (inj heq) (by decide)
  have h02 : m 0 ≠ m 2 := fun heq => absurd (inj heq) (by decide)
  have h12 : m 1 ≠ m 2 := fun heq => absurd (inj heq) (by decide)
  unfold SpanLaw at h0 h1 h2
  omega

theorem neighbors_no_three {L T N O : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (I : InPools a b c d f e P)
    (top : T+f ≤ 2*N) (side : T+e-a ≤ 2*N)
    (m : Fin 3 → Int) (inj : Function.Injective m)
    (pos : ∀ i, 0 < m i)
    (fits : ∀ i, Fits P a b c d f e L T N O (m i))
    (twice : ∀ i, Twice L N O (m i)) : False :=
  span_no_three m inj (fun i => span_law B W I top side (pos i) (fits i) (twice i))

#print axioms span_law
#print axioms neighbors_no_three
end Erdos650.Book

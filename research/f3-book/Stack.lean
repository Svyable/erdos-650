import Shapes
import Repeat

/-!
# Eleven extracted cells in four-by-four outer pools

Translate by the first left mark O. The left offsets are 0,a,b,c.
The right offsets are T plus 0,d,f,e. A cell p contributes doubled
middle coordinate T + total p and doubled step T + gap p.
L is the integer floor of the translated window origin. Fits uses only
strictly interior integer hits, so it never needs the excluded right end.

The proofs below use two complementary counts.

* eight_shapes in Shapes.lean classifies the case of
  seven realized sums with both extreme differences absent.
  window_no_three carries that classification to actual multiples.
* Without fixing the corners, deleting three cells still leaves a
  collision on seven sums. If both neighbors exceed the step cap,
  only two holes remain available to a crossed collision. Each hole
  has at most one occupied mate, so deleting one endpoint of each
  possible collision suffices. This contradiction gives force_neighbor.
  Reading the multiples from that end gives all_corners_no_five.

On six sums a fourth deletion is available. This forces both neighbor
bounds and permits a spare middle mark, including the aligned seam.
On five sums the compact-span argument instead counts singleton sums.

These are packet lemmas. The extraction from a general Hall deficit,
the coverage of the middle hits and the number of repeat labels are
separate obligations. The finite threshold certificate is independent.
-/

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

set_option maxHeartbeats 4000000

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
  have xl := (center_bounds B I px).1
  have yu := (center_bounds B I py).2.1
  have width : c+e < 4*m := by omega
  have small : N < 3*m := by
    apply Classical.byContradiction
    intro h
    obtain ⟨j,jl,ju,dj⟩ := next_multiple (L+N+1) O m hm
    have add (z : Int) (dz : m ∣ z+O) : m ∣ z+m+O := by
      rw [show z+m+O = z+O+m by omega]
      exact Int.dvd_add dz (Int.dvd_refl m)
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
      exact Int.dvd_sub dx (Int.dvd_refl m)
    have := spacing du dp (by omega)
    omega
  have yhi (h : v = T+e) : y+2*m ≤ T+e := by
    have dq : m ∣ y+m+O := by
      rw [show y+m+O = y+O+m by omega]
      exact Int.dvd_add dy (Int.dvd_refl m)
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
    have last := spacing dy dv (by omega)
    exact ⟨by omega,Or.inr (Or.inr ⟨by omega,Or.inl (by omega)⟩)⟩
  · have y1 := yhi k
    have first := spacing du dx (by omega)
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

/-- Every repeat has one of four possible lengths if either neighbor of
the maximum corner is short enough. The fourth length on the left is
the equality case at the upper seam, where reversing an open band
without changing its endpoints would lose a case. -/
theorem four_lengths {L T N O m : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (I : InPools a b c d f e P)
    (hm : 0 < m) (fit : Fits P a b c d f e L T N O m) (twice : Twice L N O m) :
    (T+f ≤ 2*N → m = e ∨ m = e-d ∨ m = e-f ∨ 2*m = N) ∧
    (T+e-a ≤ 2*N → m = a ∨ m = b ∨ m = c ∨ 4*m = L+3*N-a) := by
  have hl := B.left
  have hr := B.right
  obtain ⟨hL,hc,hT,he⟩ := W
  obtain ⟨x,y,hx,xy,hy,dx,dy⟩ := twice
  have sep := spacing dx dy xy
  have xl := (center_bounds B I ((fit x dx (by omega) (by omega)).2.1 hx (by omega))).1
  have yu := (center_bounds B I ((fit y dy (by omega) (by omega)).2.1 (by omega) hy)).2.1
  have short : 2*m < T := by omega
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
  have xm := spacing du dx (by omega)
  have ym := spacing dy dv (by omega)
  have extraX (lt : u+m < x) : u+2*m ≤ x := by
    have dp : m ∣ x-m+O := by
      rw [show x-m+O = x+O-m by omega]
      exact Int.dvd_sub dx (Int.dvd_refl m)
    have := spacing du dp (by omega)
    omega
  have extraY (lt : y+m < v) : y+2*m ≤ v := by
    have dq : m ∣ y+m+O := by
      rw [show y+m+O = y+O+m by omega]
      exact Int.dvd_add dy (Int.dvd_refl m)
    have := spacing dq dv (by omega)
    omega
  constructor
  · intro top
    rcases right with h|h
    · have dv' : m ∣ v-m+O := by
        rw [show v-m+O = v+O-m by omega]
        exact Int.dvd_sub dv (Int.dvd_refl m)
      have pp := fit (v-m) dv' (by omega) (by omega)
      have late : L+2*N < v-m := by
        apply Classical.byContradiction
        intro bad
        have hi := (center_bounds B I (pp.2.1 (by omega) (by omega))).2.1
        omega
      have loc := pp.2.2 late
      unfold Row at loc
      omega
    · have xx := extraX (by omega)
      exact Or.inr (Or.inr (Or.inr (by omega)))
  · intro side
    rcases left with h|h
    · have du' : m ∣ u+m+O := by
        rw [show u+m+O = u+O+m by omega]
        exact Int.dvd_add du (Int.dvd_refl m)
      have pp := fit (u+m) du' (by omega) (by omega)
      have early : u+m ≤ L+N := by
        apply Classical.byContradiction
        intro bad
        have lo := (center_bounds B I (pp.2.1 (by omega) (by omega))).1
        omega
      have loc := pp.1 early
      unfold Row at loc
      omega
    · have tight : v = y+m := by
        apply Classical.byContradiction
        intro bad
        have yy := extraY (by omega)
        omega
      exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem no_fifth {m : Fin 5 → Int} (inj : Function.Injective m)
    (r s t u : Int) (all : ∀ i, m i = r ∨ m i = s ∨ m i = t ∨ m i = u) : False := by
  have h := counting m [0,1,2,3,4] [r,s,t,u] (by decide)
    (by intro i _; simpa only [List.mem_cons,List.not_mem_nil,or_false] using all i)
    (fun _ _ _ _ h => inj h)
  simp at h

theorem either_neighbor_no_five {L T N O : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (I : InPools a b c d f e P)
    (near : T+f ≤ 2*N ∨ T+e-a ≤ 2*N)
    (m : Fin 5 → Int) (inj : Function.Injective m)
    (pos : ∀ i, 0 < m i)
    (fits : ∀ i, Fits P a b c d f e L T N O (m i))
    (twice : ∀ i, Twice L N O (m i)) : False := by
  have h := fun i : Fin 5 => four_lengths B W I (pos i) (fits i) (twice i)
  rcases near with h0|h0
  · apply no_fifth inj e (e-d) (e-f) (N/2)
    intro i
    have := (h i).1 h0
    omega
  · apply no_fifth inj a b c ((L+3*N-a)/4)
    intro i
    have := (h i).2 h0
    omega

/-- If neither neighbor meets the step bound, the three cells
(0,e), (0,f), (a,e) are unavailable even as crossed corners. -/
private def Allowed (a b c d f e : Int) (p : Cell) :=
  Row a b c p.1 ∧ Row d f e p.2 ∧
    (p.1 = 0 → p.2 ≤ d) ∧ (p.1 = a → p.2 ≤ f)

private theorem only_two (B : Box a b c d f e) (xs : List Cell) (nd : xs.Nodup) (nx : xs.length = 11)
    (all : ∀ x ∈ xs, Allowed a b c d f e x) :
    ∃ u v : Cell, ∀ x, Allowed a b c d f e x → x ∈ xs ∨ x = u ∨ x = v := by
  let grid : List Cell := [(0,0),(0,d),(a,0),(a,d),(a,f),
    (b,0),(b,d),(b,f),(b,e),(c,0),(c,d),(c,f),(c,e)]
  have sub (x : Cell) (h : Allowed a b c d f e x) : x ∈ grid := by
    have hr := B.right
    obtain ⟨i,j⟩ := x
    simp only [Allowed,Row] at h
    simp only [grid,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
    obtain ⟨hi,hj,h0,ha⟩ := h
    rcases hi with h|h|h|h <;> rcases hj with k|k|k|k <;> grind
  by_cases h1 : ∃ u, Allowed a b c d f e u ∧ u ∉ xs
  · obtain ⟨u,hu,nu⟩ := h1
    by_cases h2 : ∃ v, Allowed a b c d f e v ∧ v ∉ u::xs
    · obtain ⟨v,hv,nv⟩ := h2
      refine ⟨u,v,?_⟩
      intro x hx
      by_cases he : x ∈ v::u::xs
      · simp only [List.mem_cons] at he
        grind
      · have n := List.nodup_cons.mpr ⟨he,List.nodup_cons.mpr ⟨nv,List.nodup_cons.mpr ⟨nu,nd⟩⟩⟩
        have hh := counting id (x::v::u::xs) grid n (by
          intro p hp
          apply sub
          simp only [List.mem_cons] at hp
          rcases hp with rfl|rfl|rfl|hp <;> first | assumption | exact all _ hp)
          (fun _ _ _ _ eq => eq)
        simp [nx,grid] at hh
    · refine ⟨u,u,?_⟩
      intro x hx
      have h : x ∈ u::xs := Classical.byContradiction (fun n => h2 ⟨x,hx,n⟩)
      simp only [List.mem_cons] at h
      grind
  · exact ⟨(0,0),(0,0),fun x hx =>
      Or.inl (Classical.byContradiction (fun n => h1 ⟨x,hx,n⟩))⟩

private theorem cross_allowed (B : Box a b c d f e) {x y : Cell}
    (hx : Allowed a b c d f e x) (hy : Allowed a b c d f e y)
    (eq : total x = total y) : Allowed a b c d f e (mix x y) := by
  have l := B.left
  have r := B.right
  refine ⟨hx.1,hy.2.1,?_,?_⟩
  · change x.1 = 0 → y.2 ≤ d
    have := hx.2.2.1
    have h := hy.1
    unfold Row at h
    unfold total at eq
    omega
  · change x.1 = a → y.2 ≤ f
    have h1 := hx.2.2.2
    have h2 := hy.2.2.1
    have h := hy.1
    unfold Row at h
    unfold total at eq
    omega

theorem force_neighbor {T N : Int} (B : Box a b c d f e) (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11) (ny : ys.length ≤ 7)
    (I : InPools a b c d f e (· ∈ xs)) (U : UniqueGap (· ∈ xs))
    (cov : ∀ x ∈ xs, total x ∈ ys) (steps : ∀ x ∈ xs, T+gap x ≤ 2*N) :
    T+f ≤ 2*N ∨ T+e-a ≤ 2*N := by
  apply Classical.byContradiction
  intro bad
  have all (x : Cell) (hx : x ∈ xs) : Allowed a b c d f e x := by
    have r := B.right
    obtain ⟨l,h⟩ := I x hx
    refine ⟨l,h,?_⟩
    have s := steps x hx
    unfold gap at s
    unfold Row at h
    omega
  obtain ⟨u,v,rem⟩ := only_two B xs nd nx all
  obtain ⟨i,hi,_⟩ := mate U u
  obtain ⟨j,hj,_⟩ := mate U v
  obtain ⟨x,y,hx,hy,n,eq,x1,x2,x3,y1,y2,y3⟩ :=
    rich_of_packet xs ys nd nx ny cov (mix u v) (mix u i) (mix v j)
  have g : gap (mix x y) = gap (mix y x) := by
    simp only [gap,mix,total] at eq ⊢
    omega
  have ne : mix x y ≠ mix y x := by
    simp only [mix,ne_eq,Prod.ext_iff] at n ⊢
    grind
  have ab := rem _ (cross_allowed B (all x hx) (all y hy) eq)
  have ba := rem _ (cross_allowed B (all y hy) (all x hx) eq.symm)
  have fwd : mix (mix x y) (mix y x) = x := rfl
  have rev : mix (mix y x) (mix x y) = y := rfl
  have un := U (mix x y) (mix y x)
  have hi1 := hi (mix x y)
  have hi2 := hi (mix y x)
  have hj1 := hj (mix x y)
  have hj2 := hj (mix y x)
  rcases ab with h|h|h <;> rcases ba with k|k|k <;> grind

/-- Eleven extracted triples on at most seven realized sums, with every
middle hit covered, cannot coexist with five distinct repeating labels.
No hypothesis on which corners are occupied is used. -/
theorem all_corners_no_five {L T N O : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11) (ny : ys.length ≤ 7)
    (I : InPools a b c d f e (· ∈ xs)) (U : UniqueGap (· ∈ xs))
    (cov : ∀ x ∈ xs, total x ∈ ys) (steps : ∀ x ∈ xs, T+gap x ≤ 2*N)
    (m : Fin 5 → Int) (inj : Function.Injective m)
    (pos : ∀ i, 0 < m i)
    (fits : ∀ i, Fits (· ∈ xs) a b c d f e L T N O (m i))
    (twice : ∀ i, Twice L N O (m i)) : False :=
  either_neighbor_no_five B W I (force_neighbor B xs ys nd nx ny I U cov steps)
    m inj pos fits twice

#print axioms four_lengths
#print axioms force_neighbor
#print axioms all_corners_no_five

/-- The unclaimed middle mark is U. It can itself equal an extracted
center. No condition on divisibility or on which labels use U is imposed. -/
def OneFree (P : Cell → Prop) (c e T U : Int) :=
  ∀ s, Centers P s → s = 2*U-T ∨ (0 ≤ s ∧ s ≤ c+e)

private theorem free_lengths {L T N O m U : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (I : OneFree P c e T U)
    (hm : 0 < m) (fit : Fits P a b c d f e L T N O m) (twice : Twice L N O m) :
    (T+f ≤ 2*N → T ≤ 2*U →
      (m = e ∧ 4*m ≤ T ∧ -L ≤ m) ∨ m = e-d ∨ m = e-f ∨ m = T+e-U ∨
        (2*m = N ∧ 2*L = -N ∧ T+f = 2*N)) ∧
    (T+e-a ≤ 2*N → 2*U ≤ T+c+e →
      (m = a ∧ -L ≤ a) ∨ m = b ∨ (m = c ∧ 5*c ≤ 2*N+a) ∨ m = U ∨
        (4*m = L+3*N-a ∧ c = L+N)) := by
  have hl := B.left
  have hr := B.right
  obtain ⟨hL,hc,hT,he⟩ := W
  obtain ⟨x,y,hx,xy,hy,dx,dy⟩ := twice
  have sep := spacing dx dy xy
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
  have xm := spacing du dx (by omega)
  have ym := spacing dy dv (by omega)
  have dv' : m ∣ v-m+O := by
    rw [show v-m+O = v+O-m by omega]
    exact Int.dvd_sub dv (Int.dvd_refl m)
  have du' : m ∣ u+m+O := by
    rw [show u+m+O = u+O+m by omega]
    exact Int.dvd_add du (Int.dvd_refl m)
  constructor
  · intro top high
    have xl : T ≤ 2*x := by
      have := I _ ((fit x dx (by omega) (by omega)).2.1 hx (by omega))
      omega
    rcases right with h|h
    · have pp := fit (v-m) dv' (by omega) (by omega)
      by_cases late : L+2*N < v-m
      · have loc := pp.2.2 late
        have sy := spacing dy dv' (by omega)
        have mt : m = e → 4*m ≤ T := by omega
        unfold Row at loc
        omega
      · have zz := I _ (pp.2.1 (by omega) (by omega))
        have large : 2*(v-m)-T > c+e := by omega
        omega
    · have xx := spacing du' dx (by omega)
      omega
  · intro side low
    have yu : 2*y ≤ T+c+e := by
      have := I _ ((fit y dy (by omega) (by omega)).2.1 (by omega) hy)
      omega
    rcases left with h|h
    · have pp := fit (u+m) du' (by omega) (by omega)
      by_cases early : u+m ≤ L+N
      · have loc := pp.1 early
        have sx := spacing du' dx (by omega)
        have cm : m = c → 5*c ≤ 2*N+a := by omega
        unfold Row at loc
        omega
      · have zz := I _ (pp.2.1 (by omega) (by omega))
        have tiny : 2*(u+m)-T < 0 := by omega
        omega
    · have tight : v = y+m := by
        apply Classical.byContradiction
        intro bad
        have yy := spacing dy dv' (by omega)
        omega
      omega

/-- A spare below the center interval only needs the side bound;
a spare above it only needs the top bound. The exceptional equality
in each direction rules out one of the other four lengths. -/
theorem spare_no_five {L T N O U : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (I : OneFree P c e T U)
    (near : (T+f ≤ 2*N ∧ T ≤ 2*U) ∨ (T+e-a ≤ 2*N ∧ 2*U ≤ T+c+e))
    (m : Fin 5 → Int) (inj : Function.Injective m)
    (pos : ∀ i, 0 < m i)
    (fits : ∀ i, Fits P a b c d f e L T N O (m i))
    (twice : ∀ i, Twice L N O (m i)) : False := by
  have h := fun i : Fin 5 => free_lengths B W I (pos i) (fits i) (twice i)
  have l := B.left
  have r := B.right
  rcases near with ⟨top,high⟩ | ⟨side,low⟩
  · by_cases pin : 2*L = -N
    · apply no_fifth inj (N/2) (e-d) (e-f) (T+e-U)
      intro i
      have := (h i).1 top high
      omega
    · apply no_fifth inj e (e-d) (e-f) (T+e-U)
      intro i
      have := (h i).1 top high
      omega
  · by_cases pin : c = L+N
    · by_cases short : a < -L
      · apply no_fifth inj b c U ((L+3*N-a)/4)
        intro i
        have := (h i).2 side low
        omega
      · apply no_fifth inj a b U ((L+3*N-a)/4)
        intro i
        have := (h i).2 side low
        omega
    · apply no_fifth inj a b c U
      intro i
      have := (h i).2 side low
      omega

#print axioms spare_no_five

/-- Drop the largest gap and its forbidden neighbor. -/
private def Clip (k : Prop) (a b c d f e : Int) (p : Cell) :=
  Row a b c p.1 ∧ Row d f e p.2 ∧
    (p.1 = 0 → p.2 ≤ f) ∧ (k → p.1 = 0 → p.2 ≤ d) ∧ (¬k → p.1 = a → p.2 ≤ f)

private theorem card_sub {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (nd : l₁.Nodup) (h : l₁ ⊆ l₂) : l₁.length ≤ l₂.length :=
  counting id l₁ l₂ nd (fun _ hx => h hx) (fun _ _ _ _ eq => eq)

/-- Extract the three effective holes by complement in the rectangle. -/
private theorem clipped_holes (k : Prop) [Decidable k] (B : Box a b c d f e) (xs : List Cell) (nh : xs.Nodup)
    (len : xs.length = 11) (inside : ∀ x ∈ xs, Clip k a b c d f e x) :
    ∃ u v w : Cell, Clip k a b c d f e u ∧ Clip k a b c d f e v ∧ Clip k a b c d f e w ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u ∉ xs ∧ v ∉ xs ∧ w ∉ xs ∧
      ∀ x, Clip k a b c d f e x → x ∈ xs ∨ x = u ∨ x = v ∨ x = w := by
  let grid : List Cell := [(0,0),(0,d),(a,0),(a,d),(a,f),(if k then (a,e) else (0,f)),
    (b,0),(b,d),(b,f),(b,e),(c,0),(c,d),(c,f),(c,e)]
  have hl := B.left
  have hr := B.right
  have eq (p : Cell) : p ∈ grid ↔ Clip k a b c d f e p := by
    obtain ⟨x,y⟩ := p
    by_cases h : k
    all_goals
      simp only [grid,List.mem_cons,List.not_mem_nil,or_false,Clip,Row,h,↓reduceIte,Prod.mk.injEq]
      constructor
      · intro z
        rcases z with z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> grind
      · rintro ⟨hx,hy,h1⟩
        rcases hx with l|l|l|l <;> rcases hy with r|r|r|r <;> grind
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
    by_cases h : k
    · simp [grid,h,ha.symm,hb.symm,hc.symm,hd.symm,hf.symm,he.symm,hab,hac,hbc,hdf,hde,hfe]
    · simp [grid,h,ha,ha.symm,hb.symm,hc.symm,hd.symm,hf.symm,he.symm,hab,hac,hbc,hdf,hde,hfe]
  have size : grid.length = 14 := rfl
  have add (l : List Cell) (h : l.length < 14) :
      ∃ x, Clip k a b c d f e x ∧ x ∉ l := by
    apply Classical.byContradiction
    intro h0
    have h1 := card_sub ng (l₂ := l) (by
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
    have bad := card_sub n4 (l₂ := grid) (by
      intro p hp
      apply (eq p).mpr
      simp only [List.mem_cons] at hp
      rcases hp with rfl|rfl|rfl|rfl|h' <;> first | assumption | exact inside _ h')
    simp [size,len] at bad

private theorem rich_six (xs : List Cell) (ys : List Int) (nd : xs.Nodup)
    (nx : xs.length = 11) (ny : ys.length ≤ 6)
    (cov : ∀ x ∈ xs, total x ∈ ys) : ∀ i j k l : Cell, ∃ x y, x ∈ xs ∧ y ∈ xs ∧ x ≠ y ∧ total x = total y ∧
      x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ x ≠ l ∧ y ≠ i ∧ y ≠ j ∧ y ≠ k ∧ y ≠ l := by
  intro i j k l
  let f := fun x : Cell => if x = i ∨ x = j ∨ x = k ∨ x = l then
    (Sum.inl x : Sum Cell Int) else Sum.inr (total x)
  let zs : List (Sum Cell Int) := .inl i :: .inl j :: .inl k :: .inl l :: ys.map Sum.inr
  apply Classical.byContradiction
  intro h
  have hsub : ∀ x ∈ xs, f x ∈ zs := by
    intro x hx
    simp only [f]
    split
    · rename_i he
      rcases he with rfl|rfl|rfl|rfl <;> simp [zs]
    · simp [zs,cov x hx]
  have hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
    intro x hx y hy he
    unfold f at he
    split at he <;> split at he <;> simp at he
    · exact he
    · rename_i h1 h2
      by_cases hh : x = y
      · exact hh
      · exact False.elim (h ⟨x,y,hx,hy,hh,he,by simp only [not_or] at h1 h2; exact ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2,h2⟩⟩)
  have := counting f xs zs nd hsub hinj
  simp [zs] at this
  omega


private theorem cross_clip {k : Prop} (B : Box a b c d f e) {x y : Cell}
    (hx : Clip k a b c d f e x) (hy : Clip k a b c d f e y)
    (eq : total x = total y) : Clip k a b c d f e (mix x y) := by
  have l := B.left
  have h := hy.1
  unfold Row at h
  unfold total at eq
  refine ⟨hx.1,hy.2.1,?_,?_,?_⟩
  · change x.1 = 0 → y.2 ≤ f
    have := hx.2.2.1
    omega
  · intro hk
    change x.1 = 0 → y.2 ≤ d
    have := hx.2.2.2.1 hk
    omega
  · intro hk
    change x.1 = a → y.2 ≤ f
    have := hx.2.2.2.2 hk
    have h0 := hy.2.2.1
    omega

private theorem isolated {k : Prop} (B : Box a b c d f e) (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11) (ny : ys.length ≤ 6)
    (I : ∀ x ∈ xs, Clip k a b c d f e x) (U : UniqueGap (· ∈ xs))
    (cov : ∀ x ∈ xs, total x ∈ ys) (u v w : Cell)
    (rem : ∀ x, Clip k a b c d f e x → x ∈ xs ∨ x = u ∨ x = v ∨ x = w)
    (gu : gap u ≠ gap w) (gv : gap v ≠ gap w) : False := by
  obtain ⟨i,hi,_⟩ := mate U u
  obtain ⟨j,hj,_⟩ := mate U v
  obtain ⟨l,hl,_⟩ := mate U w
  obtain ⟨x,y,hx,hy,n,eq,x1,x2,x3,x4,y1,y2,y3,y4⟩ :=
    rich_six xs ys nd nx ny cov (mix u v) (mix u i) (mix v j) (mix w l)
  have g : gap (mix x y) = gap (mix y x) := by
    simp only [gap,mix,total] at eq ⊢
    omega
  have ne : mix x y ≠ mix y x := by
    simp only [mix,ne_eq,Prod.ext_iff] at n ⊢
    grind
  have ab := rem _ (cross_clip B (I x hx) (I y hy) eq)
  have ba := rem _ (cross_clip B (I y hy) (I x hx) eq.symm)
  have fwd : mix (mix x y) (mix y x) = x := rfl
  have rev : mix (mix y x) (mix x y) = y := rfl
  have un := U (mix x y) (mix y x)
  have hi1 := hi (mix x y)
  have hi2 := hi (mix y x)
  have hj1 := hj (mix x y)
  have hj2 := hj (mix y x)
  have hl1 := hl (mix x y)
  have hl2 := hl (mix y x)
  rcases ab with h|h|h|h <;> rcases ba with z|z|z|z <;> grind


private theorem tied_box {k : Prop} (B : Box a b c d f e) {x y : Cell}
    (hx : Clip k a b c d f e x) (hy : Clip k a b c d f e y)
    (ne : x ≠ y) (eq : gap x = gap y) : InBox a b c d f e x := by
  have l := B.left
  have r := B.right
  refine ⟨hx.1,hx.2.1,?_⟩
  have h := hy.1
  have j := hy.2.1
  simp only [Row,ne_eq,Prod.ext_iff,gap] at h j ne eq ⊢
  omega

private theorem lower_seven {k : Prop} (B : Box a b c a b c)
    (xs : List Cell) (ys : List Int) (ny : ys.length ≤ 6)
    (I : ∀ x ∈ xs, Clip k a b c a b c x) (U : UniqueGap (· ∈ xs))
    (cov : ∀ x ∈ xs, total x ∈ ys) (t : Cell) (pt : t ∈ xs)
    (rem : ∀ x, Clip k a b c a b c x → x ∈ xs ∨ gap x = gap t) : False := by
  have l := B.left
  have zero : gap t = 0 := by
    have h := rem (0,0) (by simp [Clip,Row] <;> omega)
    have j := rem (a,a) (by simp [Clip,Row] <;> omega)
    have n := U (0,0) (a,a)
    simp only [gap,Prod.mk.injEq] at h j n ⊢
    grind
  let low : List Cell := [(a,0),(b,0),(b,a),(c,0),(c,a),(c,b)]
  have neg (x : Cell) (hx : x ∈ low) : Clip k a b c a b c x ∧ gap x < 0 := by
    simp only [low,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Clip,Row,gap] <;> grind
  have nd : (t::low).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨fun h => ?_,?_⟩
    · have := (neg t h).2
      omega
    · simp [low] <;> omega
  have occ (x : Cell) (hx : x ∈ t::low) : x ∈ xs ∧ gap x ≤ 0 := by
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨pt,by omega⟩
    obtain ⟨hh,n⟩ := neg x h
    exact ⟨(rem _ hh).resolve_right (by omega),by omega⟩
  have cnt := counting total (t::low) ys nd (fun x hx => cov x (occ x hx).1) (by
    intro x hx y hy eq
    obtain ⟨px,gx⟩ := occ x hx
    obtain ⟨py,gy⟩ := occ y hy
    have h := rem _ (cross_clip B (I x px) (I y py) eq)
    have j := rem _ (cross_clip B (I y py) (I x px) eq.symm)
    have ge : gap (mix x y) = gap (mix y x) := by
      simp only [gap,mix,total] at eq ⊢
      omega
    by_cases z : gap (mix x y) = gap t
    · apply U _ _ px py
      simp only [gap,mix,total] at eq gx gy z zero ⊢
      omega
    · have he := U _ _ (h.resolve_right z) (j.resolve_right (by grind)) ge
      simp only [mix,Prod.ext_iff] at he ⊢
      grind)
  simp [low] at cnt
  omega


/-- With only six sums, *each* neighbor must meet the gap cap.
Otherwise three effective holes must share one gap, forcing a translated
square. Its six lower cells and its occupied diagonal give seven sums. -/
theorem six_neighbors {D : Int} (B : Box a b c d f e) (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11) (ny : ys.length ≤ 6)
    (I : InPools a b c d f e (· ∈ xs)) (U : UniqueGap (· ∈ xs))
    (cov : ∀ x ∈ xs, total x ∈ ys) (steps : ∀ x ∈ xs, gap x ≤ D) :
    f ≤ D ∧ e-a ≤ D := by
  apply Classical.byContradiction
  intro bad
  have all (x : Cell) (hx : x ∈ xs) : Clip (D < f) a b c d f e x := by
    have l := B.left
    have r := B.right
    obtain ⟨i,j⟩ := I x hx
    refine ⟨i,j,?_⟩
    have s := steps x hx
    unfold gap at s
    unfold Row at j
    omega
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw,nu,nv,nw,rem⟩ :=
    clipped_holes (D < f) B xs nd nx all
  have iso := isolated B xs ys nd nx ny all U cov
  have i := iso u v w rem
  have j := iso u w v (by intro x hx; have := rem x hx; grind)
  have l := iso v w u (by intro x hx; have := rem x hx; grind)
  have gu : gap u = gap v := by grind
  have gw : gap u = gap w := by grind
  have same (x : Cell) (hx : Clip (D < f) a b c d f e x) : x ∈ xs ∨ gap x = gap u := by
    have := rem x hx
    grind
  have fourth : ∃ t ∈ xs, gap t = gap u := by
    apply Classical.byContradiction
    intro no
    obtain ⟨x,y,hx,hy,n,eq,x1,x2,x3,y1,y2,y3⟩ :=
      rich_of_packet xs ys nd nx (by omega) cov (mix u v) (mix u w) (mix v w)
    have g : gap (mix x y) = gap (mix y x) := by
      simp only [gap,mix,total] at eq ⊢
      omega
    have ne : mix x y ≠ mix y x := by
      simp only [mix,ne_eq,Prod.ext_iff] at n ⊢
      grind
    have ab := rem _ (cross_clip B (all x hx) (all y hy) eq)
    have ba := rem _ (cross_clip B (all y hy) (all x hx) eq.symm)
    have fwd : mix (mix x y) (mix y x) = x := rfl
    have rev : mix (mix y x) (mix x y) = y := rfl
    have un := U (mix x y) (mix y x)
    have ex (p : Cell) (hp : p ∈ xs) (he : gap p = gap u) := no ⟨p,hp,he⟩
    have ex1 := ex (mix x y)
    have ex2 := ex (mix y x)
    rcases ab with h|h|h|h <;> rcases ba with z|z|z|z <;> grind
  obtain ⟨t,pt,gt⟩ := fourth
  have ut : u ≠ t := by grind
  have bu := tied_box B hu hv uv gu
  have bv := tied_box B hv hu (Ne.symm uv) gu.symm
  have bw := tied_box B hw hu (Ne.symm uw) gw.symm
  have bt := tied_box B (all t pt) hu (Ne.symm ut) gt
  obtain ⟨r,s,q⟩ := four_translate (u:=u) (v:=v) (w:=w) (t:=t) B
    (by intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
    ⟨uv,uw,ut,vw,by grind,by grind⟩ ⟨gu,gw,gt.symm⟩
  subst d f e
  exact lower_seven B xs ys ny all U cov t pt (by intro x hx; rw [gt]; exact same x hx)

theorem six_no_five {L T N O A : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11) (ny : ys.length ≤ 6)
    (I : InPools a b c d f e (· ∈ xs)) (U : UniqueGap (· ∈ xs))
    (cov : ∀ x ∈ xs, total x ∈ ys) (steps : ∀ x ∈ xs, T+gap x ≤ 2*N)
    (free : OneFree P c e T A)
    (m : Fin 5 → Int) (inj : Function.Injective m)
    (pos : ∀ i, 0 < m i)
    (fits : ∀ i, Fits P a b c d f e L T N O (m i))
    (twice : ∀ i, Twice L N O (m i)) : False := by
  have h := six_neighbors (D:=2*N-T) B xs ys nd nx ny I U cov
    (by intro x hx; have := steps x hx; omega)
  have l := B.left
  have r := B.right
  exact spare_no_five B W free (by omega) m inj pos fits twice

#print axioms six_neighbors
#print axioms six_no_five

/-- In alignment the spare is the upper seam. The strict top bound
forces the last multiple to be the last mark. -/
private theorem seam_last {L T N O m : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (I : OneFree P c e T (L+2*N))
    (top : T+f < 2*N) (hm : 0 < m)
    (fit : Fits P a b c d f e L T N O m) (twice : Twice L N O m) :
    m ∣ T+e+O ∧ -L ≤ m ∧ L+3*N-(T+e) ≤ m ∧ 2*m ≤ 2*(L+2*N)-T ∧
    (m = e ∨ m = e-d ∨ m = e-f ∨ m = T+e-(L+2*N)) := by
  have hl := B.left
  have hr := B.right
  obtain ⟨hL,hc,hT,he⟩ := W
  have menu := (free_lengths B ⟨hL,hc,hT,he⟩ I hm fit twice).1 (by omega) (by omega)
  obtain ⟨x,y,hx,xy,hy,dx,dy⟩ := twice
  have sep := spacing dx dy xy
  have xl : T ≤ 2*x := by
    have := I _ ((fit x dx (by omega) (by omega)).2.1 hx (by omega))
    omega
  obtain ⟨u,ul,uu,du⟩ := next_multiple (L+1) O m hm
  obtain ⟨v,vl,vu,dv⟩ := next_multiple (L+3*N-m) O m hm
  have left := (fit u du (by omega) (by omega)).1 (by omega)
  have right := (fit v dv (by omega) (by omega)).2.2 (by omega)
  unfold Row at left right
  have last : v = T+e := by
    apply Classical.byContradiction
    intro bad
    have du' : m ∣ u+m+O := by
      rw [show u+m+O = u+O+m by omega]
      exact Int.dvd_add du (Int.dvd_refl m)
    have yy := spacing dy dv (by omega)
    have xx := spacing du' dx (by omega)
    omega
  rw [last] at dv
  exact ⟨dv,by omega,by omega,by omega,by omega⟩

private theorem seam_marks {L T N O m : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (I : OneFree P c e T (L+2*N))
    (top : T+f < 2*N) (align : c = L+N) (short : 4*e ≤ T)
    (lo : e-f ≤ m) (hi : m ≤ e)
    (fit : Fits P a b c d f e L T N O m) (twice : Twice L N O m) :
    Row a b c (T+e-5*m) ∧ T+e-5*m < c ∧
    (T+e-4*m ≤ c → Row a b c (T+e-4*m)) ∧
    (c < T+e-4*m → T+e-(L+2*N) = 2*m) := by
  have l := B.left
  have r := B.right
  obtain ⟨dv,h0,h1,_,_⟩ := seam_last B W I top (by omega) fit twice
  obtain ⟨hL,hc,hT,he⟩ := W
  have div (k : Int) : m ∣ T+e-k*m+O := by
    rw [show T+e-k*m+O = T+e+O-k*m by omega]
    exact Int.dvd_sub dv ⟨k,Int.mul_comm _ _⟩
  have w := (fit _ (div 5) (by omega) (by omega)).1 (by omega)
  have z := fit _ (div 4) (by omega) (by omega)
  refine ⟨w,by omega,fun h => z.1 (by omega),?_⟩
  intro late
  have p := I _ (z.2.1 (by omega) (by omega))
  have q := I _ ((fit _ (div 2) (by omega) (by omega)).2.1 (by omega) (by omega))
  omega


private theorem fill_four {m : Fin 4 → Int} (inj : Function.Injective m)
    (r s t u : Int) (all : ∀ i, m i = r ∨ m i = s ∨ m i = t ∨ m i = u) :
    ∃ i, m i = r := by
  apply Classical.byContradiction
  intro h
  have bad := counting m [0,1,2,3] [s,t,u] (by decide)
    (by
      intro i _
      have hh := (all i).resolve_left (fun hi => h ⟨i,hi⟩)
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using hh)
    (fun _ _ _ _ h => inj h)
  simp at bad

private theorem four_order {p q r s : Int}
    (hp : Row a b c p) (hq : Row a b c q) (hr : Row a b c r) (hs : Row a b c s)
    (ord : 0 < a ∧ a < b ∧ b < c)
    (pq : p < q) (qr : q < r) (rs : r < s) :
    p = 0 ∧ q = a ∧ r = b ∧ s = c := by
  unfold Row at *
  omega

theorem seam_no_four {L T N O : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (I : OneFree P c e T (L+2*N))
    (top : T+f < 2*N) (align : c = L+N)
    (m : Fin 4 → Int) (inj : Function.Injective m)
    (pos : ∀ i, 0 < m i)
    (fits : ∀ i, Fits P a b c d f e L T N O (m i))
    (twice : ∀ i, Twice L N O (m i)) : False := by
  have l := B.left
  have r := B.right
  have ht := W.right
  have he := W.rightEnd
  have hl := W.left
  have h := fun i : Fin 4 => seam_last B W I top (pos i) (fits i) (twice i)
  have menu := fun i : Fin 4 => (h i).2.2.2.2
  obtain ⟨i,hi⟩ := fill_four inj e (e-d) (e-f) (T+e-(L+2*N)) menu
  obtain ⟨j,hj⟩ := fill_four inj (e-d) e (e-f) (T+e-(L+2*N))
    (by intro z; have := menu z; grind)
  obtain ⟨k,hk⟩ := fill_four inj (e-f) e (e-d) (T+e-(L+2*N))
    (by intro z; have := menu z; grind)
  obtain ⟨o,ho⟩ := fill_four inj (T+e-(L+2*N)) e (e-d) (e-f)
    (by intro z; have := menu z; grind)
  have short : 4*e ≤ T := by
    have := (free_lengths B W I (pos i) (fits i) (twice i)).1 (by omega) (by omega)
    omega
  have limit := (h o).2.2.2.1
  have left := (h k).2.1
  have right := (h k).2.2.1
  obtain ⟨w0,_,z0,_⟩ := seam_marks B W I top align short (by omega) (by omega) (fits i) (twice i)
  obtain ⟨w1,_,z1,p1⟩ := seam_marks B W I top align short (by omega) (by omega) (fits j) (twice j)
  obtain ⟨w2,lt,_,p2⟩ := seam_marks B W I top align short (by omega) (by omega) (fits k) (twice k)
  have early : T+e-4*m j ≤ c := by omega
  have zz := z0 (by omega)
  have ord := four_order w0 w1 zz (z1 early) l (by omega) (by omega) (by omega)
  unfold Row at w2
  omega

theorem six_aligned_no_four {L T N O : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11) (ny : ys.length ≤ 6)
    (I : InPools a b c d f e (· ∈ xs)) (U : UniqueGap (· ∈ xs))
    (cov : ∀ x ∈ xs, total x ∈ ys) (steps : ∀ x ∈ xs, T+gap x < 2*N)
    (free : OneFree P c e T (L+2*N)) (align : c = L+N)
    (m : Fin 4 → Int) (inj : Function.Injective m)
    (pos : ∀ i, 0 < m i)
    (fits : ∀ i, Fits P a b c d f e L T N O (m i))
    (twice : ∀ i, Twice L N O (m i)) : False := by
  have h := six_neighbors (D:=2*N-T-1) B xs ys nd nx ny I U cov
    (by intro x hx; have := steps x hx; omega)
  exact seam_no_four B W free (by omega) align m inj pos fits twice

#print axioms seam_no_four
#print axioms six_aligned_no_four

private def Rare (xs : List Cell) (s : Int) :=
  s ∈ xs.map total ∧ ∀ x ∈ xs, ∀ y ∈ xs, total x = s → total y = s → x = y

/-- Below c we can code a cell by its first coordinate, above c by
its second. Only the sum c can consume a fourth slot. -/
private theorem no_three_rare (B : Box a b c d f e)
    (xs : List Cell) (ys : List Int) (nd : xs.Nodup)
    (nx : xs.length = 11) (ny : ys.length ≤ 5)
    (I : InPools a b c d f e (· ∈ xs)) (cov : ∀ x ∈ xs, total x ∈ ys)
    (p q r : Int) (hp : Rare xs p) (hq : Rare xs q) (hr : Rare xs r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : False := by
  have sub (s : Int) (h : Rare xs s) : s ∈ ys := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h.1
    exact cov x hx
  let rest := ((ys.erase p).erase q).erase r
  have len : rest.length ≤ 2 := by
    have hq' := (List.mem_erase_of_ne (Ne.symm pq)).mpr (sub q hq)
    have hr' := (List.mem_erase_of_ne (Ne.symm qr)).mpr
      ((List.mem_erase_of_ne (Ne.symm pr)).mpr (sub r hr))
    unfold rest
    rw [List.length_erase_of_mem hr',List.length_erase_of_mem hq',List.length_erase_of_mem (sub p hp)]
    omega
  let tag (x : Cell) : Int :=
    if total x ≤ c then (if x.1 = 0 then 0 else if x.1 = a then 1 else if x.1 = b then 2 else 3)
    else (if x.2 = d then 0 else if x.2 = f then 1 else 2)
  let code (x : Cell) : Cell :=
    (total x, if total x = p ∨ total x = q ∨ total x = r then 4 else tag x)
  let slots : List Cell := [(p,4),(q,4),(r,4),(c,3)] ++
    rest.map (·,0) ++ rest.map (·,1) ++ rest.map (·,2)
  have l := B.left
  have h := B.right
  have mem (x : Cell) (hx : x ∈ xs) : code x ∈ slots := by
    simp only [code]
    split
    · rename_i eq
      rcases eq with eq|eq|eq <;> simp [slots,eq]
    · rename_i ne
      simp only [not_or] at ne
      have m : total x ∈ rest := (List.mem_erase_of_ne ne.2.2).mpr
        ((List.mem_erase_of_ne ne.2.1).mpr ((List.mem_erase_of_ne ne.1).mpr (cov x hx)))
      have loc : tag x = 0 ∨ tag x = 1 ∨ tag x = 2 ∨ (tag x = 3 ∧ total x = c) := by
        obtain ⟨i,j⟩ := I x hx
        unfold Row at i j
        unfold tag total
        repeat' first | split | omega
      rcases loc with z|z|z|⟨z,eq⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨total x,m,by simp [z]⟩)))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨total x,m,by simp [z]⟩))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨total x,m,by simp [z]⟩)
      · simp [slots,z,eq]
  have count := counting code xs slots nd mem (by
    intro x hx y hy eq
    simp only [code,Prod.mk.injEq] at eq
    obtain ⟨same,ht⟩ := eq
    rw [same] at ht
    split at ht
    · rename_i t
      rcases t with z|z|z
      · exact hp.2 x hx y hy (same.trans z) z
      · exact hq.2 x hx y hy (same.trans z) z
      · exact hr.2 x hx y hy (same.trans z) z
    · obtain ⟨i,j⟩ := I x hx
      obtain ⟨u,v⟩ := I y hy
      unfold Row at i j u v
      unfold tag at ht
      rw [same] at ht
      simp only [Prod.ext_iff]
      unfold total at same ht
      repeat' first | split at ht | omega)
  simp [slots] at count
  omega


/-- In a span of at most two widths the two middle hits are consecutive.
A row of half width is pinned to the seam. Every other repeat needs
at least three fifths of a width. -/
private theorem compact_hits {L T N O m : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (cap : T+e ≤ 2*N) (hm : 0 < m)
    (fit : Fits P a b c d f e L T N O m) (twice : Twice L N O m) :
    ∃ x, Centers P (2*x-T) ∧ Centers P (2*(x+m)-T) ∧
    Row a b c (x-m) ∧ Row d f e (x+2*m-T) ∧
    ((2*m = N ∧ x = N ∧ 2*c = N) ∨
      (5*(x-m) ≤ N ∧ 5*(x+2*m) ≥ 9*N ∧ 5*x ≤ 4*N ∧
       6*N ≤ 5*(x+m) ∧ 5*(x+m) ≤ 7*N)) := by
  have l := B.left
  have r := B.right
  obtain ⟨hL,hc,hT,he⟩ := W
  obtain ⟨x,y,hx,xy,hy,dx,dy⟩ := twice
  have sep := spacing dx dy xy
  obtain ⟨u,ul,uu,du⟩ := next_multiple (L+1) O m hm
  obtain ⟨v,vl,vu,dv⟩ := next_multiple (L+3*N-m) O m hm
  have left := (fit u du (by omega) (by omega)).1 (by omega)
  have right := (fit v dv (by omega) (by omega)).2.2 (by omega)
  unfold Row at left right
  have add (z : Int) (h : m ∣ z+O) : m ∣ z+m+O := by
    rw [show z+m+O = z+O+m by omega]
    exact Int.dvd_add h (Int.dvd_refl m)
  have sub (z : Int) (h : m ∣ z+O) : m ∣ z-m+O := by
    rw [show z-m+O = z+O-m by omega]
    exact Int.dvd_sub h (Int.dvd_refl m)
  have py := (fit (x+m) (add x dx) (by omega) (by omega)).2.1 (by omega) (by omega)
  have pl := (fit (x-m) (sub x dx) (by omega) (by omega)).1 (by omega)
  have dm : m ∣ x+2*m+O := by
    rw [show x+2*m+O = x+m+m+O by omega]
    exact add _ (add x dx)
  have pr := (fit (x+2*m) dm (by omega) (by omega)).2.2 (by omega)
  refine ⟨x,(fit x dx (by omega) (by omega)).2.1 hx (by omega),py,pl,pr,?_⟩
  unfold Row at pl pr
  have first := spacing du dx (by omega)
  have last := spacing (add x dx) dv (by omega)
  have leap (h : u+m < x) := spacing (add u du) dx h
  have jump (h : x+2*m < v) := spacing dm dv h
  by_cases half : 2*m = N
  · have q : u+m < x := by omega
    have := leap q
    omega
  · have h1 : u+m = x := by
      apply Classical.byContradiction
      intro bad
      have := leap (by omega)
      omega
    have h2 : x+2*m = v := by
      apply Classical.byContradiction
      intro bad
      have := jump (by omega)
      omega
    omega


private def readLeft (N u p : Int) := if 5*p ≤ 4*N then p-u else (p-u)/2
private def readRight (N v p : Int) := if 5*p ≤ 4*N then (v-p)/2 else v-p

private theorem read_ports {N x m p : Int} (hn : 0 < N)
    (small : 5*x ≤ 4*N) (large : 6*N ≤ 5*(x+m)) (hit : x = p ∨ x+m = p) :
    m = readLeft N (x-m) p ∧ m = readRight N (x+2*m) p := by
  unfold readLeft readRight
  split <;> omega

private theorem rare_cover (B : Box a b c d f e)
    (xs : List Cell) (ys : List Int) (nd : xs.Nodup)
    (nx : xs.length = 11) (ny : ys.length ≤ 5)
    (I : InPools a b c d f e (· ∈ xs)) (cov : ∀ x ∈ xs, total x ∈ ys) :
    ∃ p q : Int, ∀ s, Rare xs s → s = p ∨ s = q := by
  by_cases h : ∃ p, Rare xs p
  · obtain ⟨p,hp⟩ := h
    by_cases j : ∃ q, Rare xs q ∧ p ≠ q
    · obtain ⟨q,hq,n⟩ := j
      refine ⟨p,q,?_⟩
      intro s hs
      by_cases h1 : p = s
      · exact Or.inl h1.symm
      by_cases h2 : q = s
      · exact Or.inr h2.symm
      exact False.elim (no_three_rare B xs ys nd nx ny I cov p q s hp hq hs n h1 h2)
    · exact ⟨p,p,fun s hs => Or.inl (Eq.symm (Classical.byContradiction (fun n => j ⟨s,hs,n⟩)))⟩
  · exact ⟨0,0,fun s hs => False.elim (h ⟨s,hs⟩)⟩

private theorem only_four_marks {N : Int} (hn : 0 < N)
    {m : Fin 5 → Int} (inj : Function.Injective m)
    (p q r s : Int)
    (hits : ∀ i, ∃ x, 5*x ≤ 4*N ∧ 6*N ≤ 5*(x+m i) ∧
      (x = p ∨ x = q ∨ x = r ∨ x = s) ∧
      (x+m i = p ∨ x+m i = q ∨ x+m i = r ∨ x+m i = s)) : False := by
  let edges := fun a : Int => if 5*a ≤ 4*N then [a] else []
  let high := fun a : Int => if 5*a ≤ 4*N then [] else [a]
  let lo := edges p ++ edges q ++ edges r ++ edges s
  let hi := high p ++ high q ++ high r ++ high s
  have sum : lo.length + hi.length = 4 := by
    have each (a : Int) : (edges a).length + (high a).length = 1 := by
      unfold edges high
      split <;> rfl
    simp only [lo,hi,List.length_append]
    have hp := each p
    have hq := each q
    have hr := each r
    have hs := each s
    omega
  let diffs := lo.flatMap (fun x => hi.map (fun y => y-x))
  have size (l : List Int) :
      (l.flatMap (fun x => hi.map (fun y => y-x))).length = l.length * hi.length := by
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have cnt := counting m [0,1,2,3,4] diffs (by decide) (by
    intro i _
    obtain ⟨x,sm,lg,hx,hy⟩ := hits i
    have ml : x ∈ lo := by
      rcases hx with z|z|z|z <;> subst x <;> simp [lo,edges,sm]
    have mh : x+m i ∈ hi := by
      have big : ¬ 5*(x+m i) ≤ 4*N := by omega
      rcases hy with z|z|z|z <;> rw [z] at big ⊢ <;> simp [hi,high,big]
    exact List.mem_flatMap.mpr ⟨x,ml,List.mem_map.mpr ⟨x+m i,mh,by omega⟩⟩)
    (fun _ _ _ _ h => inj h)
  unfold diffs at cnt
  rw [size] at cnt
  change 5 ≤ _ at cnt
  have nums : lo.length = 0 ∨ lo.length = 1 ∨ lo.length = 2 ∨ lo.length = 3 ∨ lo.length = 4 := by omega
  rcases nums with h|h|h|h|h <;> rw [h,Nat.mul_comm] at cnt <;> omega


/-- Two spare middle marks are allowed when the maximum gap fits.
Five repeats would force three early left and three late right marks.
Every extracted partner would then have a unique cell. -/
theorem five_compact_no_five {L T N O A D : Int} (B : Box a b c d f e)
    (W : Bands a b c d f e L T N) (xs : List Cell) (ys : List Int)
    (nd : xs.Nodup) (nx : xs.length = 11) (ny : ys.length ≤ 5)
    (I : InPools a b c d f e (· ∈ xs)) (cov : ∀ x ∈ xs, total x ∈ ys)
    (cap : T+e ≤ 2*N)
    (free : ∀ x, Centers P (2*x-T) → x = A ∨ x = D ∨ Centers (· ∈ xs) (2*x-T))
    (m : Fin 5 → Int) (inj : Function.Injective m)
    (pos : ∀ i, 0 < m i)
    (fits : ∀ i, Fits P a b c d f e L T N O (m i))
    (twice : ∀ i, Twice L N O (m i)) : False := by
  have l := B.left
  have r := B.right
  have hl := W.left
  have ht := W.right
  have hc := W.leftEnd
  have hn : 0 < N := by omega
  have rows := fun i : Fin 5 => compact_hits B W cap (pos i) (fits i) (twice i)
  have hit (i : Fin 5) (x : Int) (hx : Centers P (2*x-T))
      (hy : Centers P (2*(x+m i)-T)) (big : 2*m i > N) :
      (x = A ∨ x+m i = A) ∨ (x = D ∨ x+m i = D) := by
    rcases free x hx with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    rcases free _ hy with j|j|j
    · exact Or.inl (Or.inr j)
    · exact Or.inr (Or.inr j)
    have h1 := (center_bounds B I h).1
    have h2 := (center_bounds B I j).2.1
    omega
  have full (i : Fin 5) : 2*m i ≠ N := by
    intro he
    obtain ⟨x,_,hy,_,_,z⟩ := rows i
    have eq : x = N := by omega
    have ac : 2*c = N := by omega
    have spare : ∃ p, ∀ j, 2*m j ≠ N → ∀ y,
        5*y ≤ 4*N → 5*(y+m j) ≤ 7*N →
        ((y = A ∨ y+m j = A) ∨ (y = D ∨ y+m j = D)) → y = p ∨ y+m j = p := by
      rcases free _ hy with h|h|h
      · exact ⟨D,by intros; omega⟩
      · exact ⟨A,by intros; omega⟩
      · have := (center_bounds B I h).2.1
        omega
    obtain ⟨p,hp⟩ := spare
    apply no_fifth inj (N/2) (readLeft N 0 p) (readLeft N a p) (readLeft N b p)
    intro j
    by_cases h : 2*m j = N
    · exact Or.inl (by omega)
    obtain ⟨y,py,qy,u,_,k⟩ := rows j
    obtain ⟨small,large,sm,lg,up⟩ := k.resolve_left (by omega)
    have used := hp j h y sm up (hit j y py qy (by omega))
    have dec := (read_ports hn sm lg used).1
    unfold Row at u
    have hu : y-m j = 0 ∨ y-m j = a ∨ y-m j = b := by omega
    rcases hu with h1|h1|h1 <;> rw [h1] at dec <;> grind
  have early : 5*b ≤ N := by
    apply Classical.byContradiction
    intro bad
    apply no_fifth inj (readLeft N 0 A) (readLeft N a A) (readLeft N 0 D) (readLeft N a D)
    intro i
    obtain ⟨x,hx,hy,u,_,k⟩ := rows i
    obtain ⟨small,large,sm,lg,_⟩ := k.resolve_left (fun h => full i h.1)
    unfold Row at u
    have hu : x-m i = 0 ∨ x-m i = a := by omega
    rcases hit i x hx hy (by omega) with hh|hh <;>
      have dec := (read_ports hn sm lg hh).1 <;>
      rcases hu with h|h <;> rw [h] at dec <;> grind
  have late : 9*N ≤ 5*(T+d) := by
    apply Classical.byContradiction
    intro bad
    apply no_fifth inj (readRight N (T+f) A) (readRight N (T+e) A)
      (readRight N (T+f) D) (readRight N (T+e) D)
    intro i
    obtain ⟨x,hx,hy,_,v,k⟩ := rows i
    obtain ⟨small,large,sm,lg,_⟩ := k.resolve_left (fun h => full i h.1)
    unfold Row at v
    have hv : x+2*m i = T+f ∨ x+2*m i = T+e := by omega
    rcases hit i x hx hy (by omega) with hh|hh <;>
      have dec := (read_ports hn sm lg hh).2 <;>
      rcases hv with h|h <;> rw [h] at dec <;> grind
  obtain ⟨p,q,hpq⟩ := rare_cover B xs ys nd nx ny I cov
  have cover (x : Int) (hx : Centers P (2*x-T)) (outside : 5*x ≤ 4*N ∨ 6*N ≤ 5*x) :
      x = A ∨ x = D ∨ x = (T+p)/2 ∨ x = (T+q)/2 := by
    rcases free x hx with h|h|⟨z,hz,eq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    have single : Rare xs (2*x-T) := by
      refine ⟨List.mem_map.mpr ⟨z,hz,eq⟩,?_⟩
      intro u hu v hv h1 h2
      obtain ⟨i,j⟩ := I u hu
      obtain ⟨k,t⟩ := I v hv
      unfold Row at i j k t
      unfold total at h1 h2
      apply Prod.ext <;> omega
    have := hpq _ single
    omega
  apply only_four_marks hn inj A D ((T+p)/2) ((T+q)/2)
  intro i
  obtain ⟨x,hx,hy,_,_,k⟩ := rows i
  obtain ⟨_,_,sm,lg,_⟩ := k.resolve_left (fun h => full i h.1)
  exact ⟨x,sm,lg,cover _ hx (Or.inl sm),cover _ hy (Or.inr lg)⟩

#print axioms five_compact_no_five
end Erdos650.Book

import Lean

/-! Doubled steps in the two-missing-corners reduction of ELEVEN-SEVEN-CENTERS.md.
All coordinates are integers after translation by the first left mark.
The window origin need not be integral. -/
namespace Erdos650.Book

structure Frame (a b c e T N : Int) : Prop where
  ha : 0 < a
  hb : a < b
  hc : b < c
  he : b < e
  band : N < T - c
  top : T + b ≤ 2*N
  side : T + e - a ≤ 2*N

/-- d is twice a step. The two end gaps together fit in d, and
the first gap between consecutive left marks fits in half of d. -/
structure Gaps (a e T N d : Int) : Prop where
  ends : 3*N - T - e ≤ d
  first : 2*a ≤ d

variable {a b c e T N d : Int}

/-- No three consecutive middle hits fit, even before splitting into shapes. -/
theorem diameter (F : Frame a b c e T N) (G : Gaps a e T N d) :
    c + e < 2*d := by
  rcases F with ⟨ha,hb,hc,he,hN,hbN,heN⟩
  rcases G with ⟨h,g⟩
  omega

/-- Either another middle hit follows or the next mark is a right port. -/
def Repeat (a b c e T N : Int) (S : Int → Prop) (d : Int) : Prop :=
  Gaps a e T N d ∧ ∃ s t l : Int, S s ∧ S t ∧ t = s+d ∧
    (l = 0 ∨ l = a ∨ l = b ∨ l = c) ∧ T+s = 2*l+d ∧
    (S (t+d) ∨ ∃ r : Int, (r = 0 ∨ r = a ∨ r = b ∨ r = e) ∧ T+t+d = 2*(T+r))

set_option maxHeartbeats 4000000

def sums0 (a b c e x : Int) : Prop :=
  x = 0 ∨ x = a ∨ x = b ∨ x = a+b ∨ x = a+e ∨ x = b+e ∨ x = a+c ∨ x = 2*a ∨ x = 2*b

theorem steps0 (F : Frame a b c e T N) (shape : e = c+b-a)
    (R : Repeat a b c e T N (sums0 a b c e) d) :
    (d = 2*b ∧ T = 4*b) ∨ (d = b+e ∧ (d = 4*a ∨ T > 4*b)) ∨ (d = b+e-a ∧ (T = 4*b-a ∨ (T = 4*c-a ∧ d = 2*c))) := by
  rcases R with ⟨G,s,t,l,hs,ht,hd,hl,hL,hnext⟩
  have hdiam := diameter F G
  rcases F with ⟨ha,hb,hc,he,hN,hbN,heN⟩
  rcases G with ⟨h,g⟩
  unfold sums0 at hnext
  rcases hnext with hmore | ⟨r,hr,hR⟩
  · clear ht hl
    unfold sums0 at hs
    have hpos : 0 ≤ s := by clear hmore; omega
    have hend : t+d ≤ c+e := by clear hs; omega
    omega
  · have h1 : c + 2*b - e < d := by omega
    have h2 : c + e - 2*a < d := by omega
    have h3 : c + b - a < d := by omega
    have h4 : 2*s + e - a < t := by
      rcases hl with h'|h'|h'|h' <;> omega
    have h5 : s < 2*a := by
      have ht' : t ≤ c+e := by
        clear hl hr
        unfold sums0 at ht
        omega
      omega
    have small : s = 0 ∨ s = a ∨ s = b := by
      clear hl hr
      unfold sums0 at hs
      omega
    clear hs
    unfold sums0 at ht
    rcases small with hs|hs|hs <;>
      rcases ht with ht|ht|ht|ht|ht|ht|ht|ht|ht <;>
      first | (clear hl hr; exfalso; omega) | (rcases hl with hL'|hL'|hL'|hL' <;> first | (clear hr; exfalso; omega) | (rcases hr with hr|hr|hr|hr <;> first | (exfalso; omega) | omega))

def sums1 (a b c e x : Int) : Prop :=
  x = 0 ∨ x = a ∨ x = b ∨ x = a+b ∨ x = a+e ∨ x = b+e ∨ x = b+c ∨ x = 2*a ∨ x = 2*b

theorem steps1 (F : Frame a b c e T N) (shape : c = e+b-a)
    (R : Repeat a b c e T N (sums1 a b c e) d) :
    d = b+c := by
  rcases R with ⟨G,s,t,l,hs,ht,hd,hl,hL,hnext⟩
  have hdiam := diameter F G
  rcases F with ⟨ha,hb,hc,he,hN,hbN,heN⟩
  rcases G with ⟨h,g⟩
  unfold sums1 at hnext
  rcases hnext with hmore | ⟨r,hr,hR⟩
  · clear ht hl
    unfold sums1 at hs
    have hpos : 0 ≤ s := by clear hmore; omega
    have hend : t+d ≤ c+e := by clear hs; omega
    omega
  · have h1 : c + 2*b - e < d := by omega
    have h2 : c + e - 2*a < d := by omega
    have h3 : c + b - a < d := by omega
    have h4 : 2*s + e - a < t := by
      rcases hl with h'|h'|h'|h' <;> omega
    have h5 : s < 2*a := by
      have ht' : t ≤ c+e := by
        clear hl hr
        unfold sums1 at ht
        omega
      omega
    have small : s = 0 ∨ s = a ∨ s = b := by
      clear hl hr
      unfold sums1 at hs
      omega
    clear hs
    unfold sums1 at ht
    rcases small with hs|hs|hs <;>
      rcases ht with ht|ht|ht|ht|ht|ht|ht|ht|ht <;>
      first | (clear hl hr; exfalso; omega) | (rcases hl with hL'|hL'|hL'|hL' <;> first | (clear hr; exfalso; omega) | (rcases hr with hr|hr|hr|hr <;> first | (exfalso; omega) | omega))

def sums2 (a b c e x : Int) : Prop :=
  x = a ∨ x = b ∨ x = a+b ∨ x = a+e ∨ x = a+c ∨ x = b+c ∨ x = c+e

theorem steps2 (F : Frame a b c e T N) (shape : e = 2*b-a)
    (R : Repeat a b c e T N (sums2 a b c e) d) :
    d = c+e-a := by
  rcases R with ⟨G,s,t,l,hs,ht,hd,hl,hL,hnext⟩
  have hdiam := diameter F G
  rcases F with ⟨ha,hb,hc,he,hN,hbN,heN⟩
  rcases G with ⟨h,g⟩
  unfold sums2 at hnext
  rcases hnext with hmore | ⟨r,hr,hR⟩
  · clear ht hl
    unfold sums2 at hs
    have hpos : 0 ≤ s := by clear hmore; omega
    have hend : t+d ≤ c+e := by clear hs; omega
    omega
  · have h1 : c + 2*b - e < d := by omega
    have h2 : c + e - 2*a < d := by omega
    have h3 : c + b - a < d := by omega
    have h4 : 2*s + e - a < t := by
      rcases hl with h'|h'|h'|h' <;> omega
    have h5 : s < 2*a := by
      have ht' : t ≤ c+e := by
        clear hl hr
        unfold sums2 at ht
        omega
      omega
    have small : s = a ∨ s = b := by
      clear hl hr
      unfold sums2 at hs
      omega
    clear hs
    unfold sums2 at ht
    rcases small with hs|hs <;>
      rcases ht with ht|ht|ht|ht|ht|ht|ht <;>
      first | (clear hl hr; exfalso; omega) | (rcases hl with hL'|hL'|hL'|hL' <;> first | (clear hr; exfalso; omega) | (rcases hr with hr|hr|hr|hr <;> first | (exfalso; omega) | omega))

def sums3 (a b c e x : Int) : Prop :=
  x = a ∨ x = b ∨ x = a+b ∨ x = a+e ∨ x = 2*b ∨ x = b+e ∨ x = c+e

theorem steps3 (F : Frame a b c e T N) (shape : c = 2*b-a)
    (R : Repeat a b c e T N (sums3 a b c e) d) :
    T = d + 2*c - a := by
  rcases R with ⟨G,s,t,l,hs,ht,hd,hl,hL,hnext⟩
  have hdiam := diameter F G
  rcases F with ⟨ha,hb,hc,he,hN,hbN,heN⟩
  rcases G with ⟨h,g⟩
  unfold sums3 at hnext
  rcases hnext with hmore | ⟨r,hr,hR⟩
  · clear ht hl
    unfold sums3 at hs
    have hpos : 0 ≤ s := by clear hmore; omega
    have hend : t+d ≤ c+e := by clear hs; omega
    omega
  · have h1 : c + 2*b - e < d := by omega
    have h2 : c + e - 2*a < d := by omega
    have h3 : c + b - a < d := by omega
    have h4 : 2*s + e - a < t := by
      rcases hl with h'|h'|h'|h' <;> omega
    have h5 : s < 2*a := by
      have ht' : t ≤ c+e := by
        clear hl hr
        unfold sums3 at ht
        omega
      omega
    have small : s = a ∨ s = b := by
      clear hl hr
      unfold sums3 at hs
      omega
    clear hs
    unfold sums3 at ht
    rcases small with hs|hs <;>
      rcases ht with ht|ht|ht|ht|ht|ht|ht <;>
      first | (clear hl hr; exfalso; omega) | (rcases hl with hL'|hL'|hL'|hL' <;> first | (clear hr; exfalso; omega) | (rcases hr with hr|hr|hr|hr <;> first | (exfalso; omega) | omega))

/-- A single window supports at most two doubled steps across any one
of the eight shapes. For types 0 and 1 the sum sets deliberately include
all three diagonal options simultaneously. -/
def Shape (a b c e : Int) (S : Int → Prop) : Prop :=
  (e = c+b-a ∧ S = sums0 a b c e) ∨
  (c = e+b-a ∧ S = sums1 a b c e) ∨
  (e = 2*b-a ∧ S = sums2 a b c e) ∨
  (c = 2*b-a ∧ S = sums3 a b c e)

variable {S : Int → Prop}

theorem two_steps (F : Frame a b c e T N) (H : Shape a b c e S) :
    ∃ x y : Int, ∀ d, Repeat a b c e T N S d → d = x ∨ d = y := by
  rcases H with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
  · have ha := F.ha
    by_cases hT : T = 4*b
    · by_cases hd : b+e = 4*a
      · refine ⟨2*b,b+e,fun d R => ?_⟩
        have := steps0 F h R
        omega
      · refine ⟨2*b,b+e-a,fun d R => ?_⟩
        have := steps0 F h R
        omega
    · refine ⟨b+e,b+e-a,fun d R => ?_⟩
      have := steps0 F h R
      omega
  · exact ⟨b+c,b+c,fun _ R => Or.inl (steps1 F h R)⟩
  · exact ⟨c+e-a,c+e-a,fun _ R => Or.inl (steps2 F h R)⟩
  · refine ⟨T-2*c+a,T-2*c+a,fun d R => ?_⟩
    have := steps3 F h R
    omega

theorem menu_no_three (F : Frame a b c e T N) (H : Shape a b c e S)
    (D : Fin 3 → Int) (inj : Function.Injective D)
    (rows : ∀ i, Repeat a b c e T N S (D i)) : False := by
  obtain ⟨x,y,h⟩ := two_steps F H
  have h01 : D 0 ≠ D 1 := fun heq => absurd (inj heq) (by decide)
  have h02 : D 0 ≠ D 2 := fun heq => absurd (inj heq) (by decide)
  have h12 : D 1 ≠ D 2 := fun heq => absurd (inj heq) (by decide)
  have h0 := h _ (rows 0)
  have h1 := h _ (rows 1)
  have h2 := h _ (rows 2)
  omega

#print axioms diameter
#print axioms two_steps

/-- S can be any subset of the sums of occupied outer cells.
The two extreme corners are absent. The last two alternatives have
only the b diagonal available in the shared three-by-three square. -/
def Grid (a b c e : Int) (S : Int → Prop) : Prop :=
  ∃ P : Int → Int → Prop,
    (∀ s, S s → ∃ x y, P x y ∧ s = x+y) ∧
    (∀ x y, P x y →
      (x = 0 ∨ x = a ∨ x = b ∨ x = c) ∧
      (y = 0 ∨ y = a ∨ y = b ∨ y = e) ∧
      ¬ (x = 0 ∧ y = e) ∧ ¬ (x = c ∧ y = 0)) ∧
    (((e = c+b-a ∨ c = e+b-a) ∧ ¬ P c e) ∨
     (¬ P 0 0 ∧ ¬ P a a ∧
       ((e = 2*b-a ∧ ¬ P b e) ∨ (c = 2*b-a ∧ ¬ P c b))))

theorem grid_cover (H : Grid a b c e S) :
    ∃ U, Shape a b c e U ∧ ∀ s, S s → U s := by
  rcases H with ⟨P,hS,cell,h⟩
  rcases h with ⟨h|h,hce⟩ | ⟨h0,ha,⟨h,hbe⟩ | ⟨h,hcb⟩⟩
  · refine ⟨_,Or.inl ⟨h,rfl⟩,?_⟩
    intro s hs
    obtain ⟨x,y,hp,rfl⟩ := hS s hs
    obtain ⟨hx,hy,h1,h2⟩ := cell x y hp
    unfold sums0
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      first | contradiction | omega
  · refine ⟨_,Or.inr (Or.inl ⟨h,rfl⟩),?_⟩
    intro s hs
    obtain ⟨x,y,hp,rfl⟩ := hS s hs
    obtain ⟨hx,hy,h1,h2⟩ := cell x y hp
    unfold sums1
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      first | contradiction | omega
  · refine ⟨_,Or.inr (Or.inr (Or.inl ⟨h,rfl⟩)),?_⟩
    intro s hs
    obtain ⟨x,y,hp,rfl⟩ := hS s hs
    obtain ⟨hx,hy,h1,h2⟩ := cell x y hp
    unfold sums2
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      first | contradiction | omega
  · refine ⟨_,Or.inr (Or.inr (Or.inr ⟨h,rfl⟩)),?_⟩
    intro s hs
    obtain ⟨x,y,hp,rfl⟩ := hS s hs
    obtain ⟨hx,hy,h1,h2⟩ := cell x y hp
    unfold sums3
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      first | contradiction | omega

theorem no_three (F : Frame a b c e T N) (H : Grid a b c e S)
    (D : Fin 3 → Int) (inj : Function.Injective D)
    (rows : ∀ i, Repeat a b c e T N S (D i)) : False := by
  obtain ⟨U,hU,inc⟩ := grid_cover H
  apply menu_no_three F hU D inj
  intro i
  rcases rows i with ⟨g,s,t,l,hs,ht,hd,hl,hL,hnext⟩
  refine ⟨g,s,t,l,inc _ hs,inc _ ht,hd,hl,hL,?_⟩
  exact Or.imp (inc _) id hnext


/-- Sharpness for the relaxed grid conditions only. These two steps
need not be simultaneous rows of multiples in an actual open window. -/
theorem two_possible :
    ∃ S, Frame 4 6 8 10 24 15 ∧ Grid 4 6 8 10 S ∧
      Repeat 4 6 8 10 24 15 S 12 ∧ Repeat 4 6 8 10 24 15 S 16 := by
  let P : Int → Int → Prop := fun x y =>
    (x = 0 ∨ x = 4 ∨ x = 6 ∨ x = 8) ∧
    (y = 0 ∨ y = 4 ∨ y = 6 ∨ y = 10) ∧
    ¬ (x = 0 ∧ y = 10) ∧ ¬ (x = 8 ∧ y = 0) ∧
    ¬ (x = 8 ∧ y = 10) ∧ ¬ (x = 4 ∧ y = 4) ∧ ¬ (x = 6 ∧ y = 6)
  let S : Int → Prop := fun s => ∃ x y, P x y ∧ s = x+y
  have zero : S 0 := ⟨0,0,by unfold P; decide, rfl⟩
  have u : S 12 := ⟨8,4,by unfold P; decide, rfl⟩
  have v : S 16 := ⟨6,10,by unfold P; decide, rfl⟩
  refine ⟨S,by constructor <;> decide,⟨P,fun _ h => h,?_,?_⟩,?_,?_⟩
  · exact fun _ _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · exact Or.inl ⟨Or.inl (by decide),by unfold P; decide⟩
  · exact ⟨by constructor <;> decide,0,12,6,zero,u,rfl,by decide,rfl,
      Or.inr ⟨0,by decide,rfl⟩⟩
  · exact ⟨by constructor <;> decide,0,16,4,zero,v,rfl,by decide,rfl,
      Or.inr ⟨4,by decide,rfl⟩⟩

#print axioms two_possible
#print axioms no_three
end Erdos650.Book

import PacketClosure

/-! An order-reversing affine map swaps the outer bands of a loose model.
The translation by one handles integer ties at both half-open cuts.
Strict anchors are excluded. -/
set_option autoImplicit false
namespace PacketSixteen
open Finset

def mirrorRank (n i : ℕ) : ℕ := n - 1 - i

def mirrorMark (x : ℕ → ℤ) (n i : ℕ) : ℤ :=
  if i = n then 2 * x n else 6 * x n + 1 - 2 * x (mirrorRank n i)

def mirrorBlock (n : ℕ) (b : Block) : Block :=
  ⟨mirrorRank n b.j, mirrorRank n b.v, mirrorRank n b.s,
    mirrorRank n b.t, mirrorRank n b.u, mirrorRank n b.i⟩

lemma mirrorMark_at {x : ℕ → ℤ} {n i : ℕ} (hi : i < n) :
    mirrorMark x n i = 6 * x n + 1 - 2 * x (mirrorRank n i) :=
  if_neg hi.ne

theorem Frame.mirrorLoose {x : ℕ → ℤ} {n L H : ℕ}
    (h : Frame x n L H false) : Frame (mirrorMark x n) n (n-H) (n-L) false := by
  obtain ⟨l, lh, hn⟩ := h.sizes
  obtain ⟨e0, en, ep⟩ := h.ends
  obtain ⟨l0, l1, h0, h1⟩ := h.cuts
  have zn : mirrorMark x n n = 2 * x n := if_pos rfl
  refine ⟨⟨by omega,by omega,by omega⟩, ?_, ?_, ?_, by simp⟩
  · intro i j ij jn
    rw [mirrorMark_at (show i<n by omega),mirrorMark_at jn]
    have a := h.increasing (mirrorRank n j) (mirrorRank n i)
      (by unfold mirrorRank; omega) (by unfold mirrorRank; omega)
    omega
  · rw [mirrorMark_at (show 0<n by omega),mirrorMark_at (show n-1<n by omega),zn]
    rw [show mirrorRank n 0 = n-1 by unfold mirrorRank; omega,
        show mirrorRank n (n-1) = 0 by unfold mirrorRank; omega]
    omega
  · rw [mirrorMark_at (show n-H-1<n by omega), mirrorMark_at (show n-H<n by omega),
        mirrorMark_at (show n-L-1<n by omega), mirrorMark_at (show n-L<n by omega), zn]
    rw [show mirrorRank n (n-H-1) = H by unfold mirrorRank; omega,
        show mirrorRank n (n-H) = H-1 by unfold mirrorRank; omega,
        show mirrorRank n (n-L-1) = L by unfold mirrorRank; omega,
        show mirrorRank n (n-L) = L-1 by unfold mirrorRank; omega]
    omega

/-- This reflection cannot satisfy strict anchors: marks are odd, the cut is even. -/
theorem mirror_rejects_strict {x : ℕ → ℤ} {n L H : ℕ} :
    ¬ Frame (mirrorMark x n) n L H true := by
  intro h
  have hb : L-1<n := by
    obtain ⟨_,_,_⟩ := h.sizes
    omega
  have hcut := (h.anchors rfl).1
  rw [mirrorMark_at hb, show mirrorMark x n n = 2*x n from if_pos rfl] at hcut
  omega

lemma Shape.allRanks {n L H : ℕ} {b : Block} (h : Shape n L H false b) :
    b.i<n ∧ b.u<n ∧ b.t<n ∧ b.s<n ∧ b.v<n ∧ b.j<n := by
  obtain ⟨i,u,uv,v,j,jr,_,ways⟩ := h
  rcases ways with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_,_⟩ <;> omega

theorem Shape.mirrorLoose {n L H : ℕ} {b : Block} (h : Shape n L H false b)
    (sizes : 0 < L ∧ L < H ∧ H < n) :
    Shape n (n-H) (n-L) false (mirrorBlock n b) := by
  obtain ⟨i,u,uv,v,j,jr,_,ways⟩ := h
  obtain ⟨l,lh,hn⟩ := sizes
  dsimp only [Shape, mirrorBlock, mirrorRank]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by simp,?_⟩
  rcases ways with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_,_⟩
  · exact Or.inl ⟨by omega,by omega,by omega⟩
  · exact Or.inr (.inl ⟨by omega,by omega,by omega⟩)
  · exact Or.inr (.inr ⟨by omega,by omega,by omega,by omega,by omega⟩)

theorem Realizes.mirrorLoose {x : ℕ → ℤ} {n L H : ℕ} {b : Block} {a : ℤ}
    (h : Realizes x n L H false a b) (sizes : 0 < L ∧ L < H ∧ H < n) :
    Realizes (mirrorMark x n) n (n-H) (n-L) false (2*a) (mirrorBlock n b) := by
  obtain ⟨hi,hu,ht,hs,hv,hj⟩ := Shape.allRanks h.shape
  have wr (i : ℕ) (inb : i<n) :
      mirrorMark x n (mirrorRank n i) = 6*x n+1-2*x i := by
    rw [mirrorMark_at (show mirrorRank n i < n by unfold mirrorRank; omega),
      show mirrorRank n (mirrorRank n i) = i by unfold mirrorRank; omega]
  have zn : mirrorMark x n n = 2*x n := if_pos rfl
  obtain ⟨a0,aN,_⟩ := h.step
  obtain ⟨p,q,r,s⟩ := h.ap
  refine ⟨Shape.mirrorLoose h.shape sizes,⟨by omega,by omega,by simp⟩,?_,?_,?_⟩
  · dsimp only [mirrorBlock]
    rw [wr b.i hi,wr b.u hu,wr b.t ht,wr b.s hs,wr b.v hv,wr b.j hj]
    omega
  · intro lt
    change mirrorRank n b.s < mirrorRank n b.t at lt
    have z := h.link (show b.t<b.s by unfold mirrorRank at lt; omega)
    dsimp only [mirrorBlock]
    rw [wr b.t ht,wr b.s hs]
    omega
  · intro ext
    have old : Long b := by
      dsimp only [Long, mirrorBlock, mirrorRank] at ext
      unfold Long
      rcases ext with ⟨f,g,l⟩
      exact ⟨by omega,by omega,by omega⟩
    obtain ⟨w,z,wi,jz,zr,wx,zx⟩ := h.extra old
    refine ⟨mirrorRank n z,mirrorRank n w,?_,?_,?_,?_,?_⟩
    · change mirrorRank n z < mirrorRank n b.j
      unfold mirrorRank
      omega
    · change mirrorRank n b.i < mirrorRank n w
      unfold mirrorRank
      omega
    · unfold mirrorRank
      omega
    · change mirrorMark x n (mirrorRank n b.j) - mirrorMark x n (mirrorRank n z) = 2*a
      rw [wr b.j hj,wr z zr]
      omega
    · change mirrorMark x n (mirrorRank n w) - mirrorMark x n (mirrorRank n b.i) = 2*a
      rw [wr w (by omega),wr b.i hi]
      omega

lemma mirrorBlock_twice {n L H : ℕ} {b : Block} (h : Shape n L H false b) :
    mirrorBlock n (mirrorBlock n b) = b := by
  obtain ⟨hi,hu,ht,hs,hv,hj⟩ := Shape.allRanks h
  cases b
  simp only [mirrorBlock, Block.mk.injEq]
  dsimp only [mirrorRank] at *
  omega

theorem mirrorLooseModel {x : ℕ → ℤ} {n L H T : ℕ} {S : Family}
    (h : Model x n L H false S) (hr : Search n L H false T S) :
    ∃ (y : ℕ → ℤ) (U : Family), Model y n (n-H) (n-L) false U ∧
      Search n (n-H) (n-L) false T U := by
  classical
  let U := S.image (mirrorBlock n)
  have hinj : (S : Set Block).InjOn (mirrorBlock n) := by
    intro b hb d hd e
    exact (mirrorBlock_twice (hr.shape b hb)).symm.trans <|
      (congrArg (mirrorBlock n) e).trans (mirrorBlock_twice (hr.shape d hd))
  have card : U.card = T := (card_image_of_injOn hinj).trans hr.count
  let y := mirrorMark x n
  have m : Model y n (n-H) (n-L) false U := by
    refine ⟨Frame.mirrorLoose h.frame,?_,?_⟩
    · intro b hb
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      obtain ⟨a,qa⟩ := h.blocks c hc
      exact ⟨2*a,Realizes.mirrorLoose qa h.frame.sizes⟩
    · intro b hb d hd eq
      obtain ⟨b,hbs,rfl⟩ := mem_image.mp hb
      obtain ⟨d,hds,rfl⟩ := mem_image.mp hd
      obtain ⟨a,qa⟩ := h.blocks b hbs
      obtain ⟨c,qc⟩ := h.blocks d hds
      have aa := (Realizes.mirrorLoose qa h.frame.sizes).ap.1
      have cc := (Realizes.mirrorLoose qc h.frame.sizes).ap.1
      have steps := h.unique b hbs d hds (by
        rw [qa.ap.1,qc.ap.1]
        change mirrorMark x n (mirrorBlock n b).u - mirrorMark x n (mirrorBlock n b).i =
          mirrorMark x n (mirrorBlock n d).u - mirrorMark x n (mirrorBlock n d).i at eq
        omega)
      exact congrArg (mirrorBlock n) steps
  have c := m.candidate
  exact ⟨y,U,m,⟨card,c.uniqueL,c.uniqueR,c.shape,fun _ _ _ _ _ _ p q =>
    (c.order _ _ _ (.inl p) _ _ _ (.inl q)).1⟩⟩

/-- One checked loose profile covers its reflected mate without a second tree. -/
theorem refuteLooseMirror {n L H T : ℕ}
    (closed : ∀ (x : ℕ → ℤ) (S : Family), Model x n (n-H) (n-L) false S →
      Search n (n-H) (n-L) false T S → False)
    (x : ℕ → ℤ) (S : Family) (hm : Model x n L H false S)
    (hs : Search n L H false T S) : False := by
  obtain ⟨y,U,my,sy⟩ := mirrorLooseModel hm hs
  exact closed y U my sy

/-- A concrete wiring control. This does not assert that the donor profile is closed. -/
theorem mirrorControl15
    (donor : ∀ (x : ℕ → ℤ) (S : Family),
      Model x 15 5 9 false S → Search 15 5 9 false 16 S → False)
    (x : ℕ → ℤ) (S : Family) (hm : Model x 15 6 10 false S)
    (hs : Search 15 6 10 false 16 S) : False :=
  refuteLooseMirror donor x S hm hs

end PacketSixteen
#print axioms PacketSixteen.refuteLooseMirror
#print axioms PacketSixteen.Frame.mirrorLoose
#print axioms PacketSixteen.Realizes.mirrorLoose
#print axioms PacketSixteen.mirrorLooseModel


#print axioms PacketSixteen.mirror_rejects_strict

#print axioms PacketSixteen.mirrorControl15

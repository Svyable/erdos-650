import PacketWindow
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PacketRanks.Sixteen
open WindowBudget Finset

variable {n L H : ℕ} {k N a : ℤ} {D A : Marks} {strict : Bool} {x : ℕ → ℤ}

/-- The joint budget now leaves a fourth possibility. -/
theorem middle_cap (h : Data k N D A) (ha : a ∈ D)
    (marks : A.card ≤ 15) (labels : A.card ≤ D.card) :
    (part a (bandM k N A)).card ≤ 4 := by
  by_contra! bad
  have z := h.budget ha 4 (by omega)
  have cap : ∀ m t : Fin 16, m.val+t.val ≤ 15 → m.val*t.val < 32+2*(m.val+t.val) := by
    decide +kernel
  have := band_count k N A
  have := cap ⟨(bandM k N A).card,by omega⟩
    ⟨(bandL k N A).card+(bandR k N A).card,by omega⟩ (by dsimp; omega)
  dsimp at this
  omega

/-- Endpoint triples are linked. A fourth middle hit forces two more
outer ranks on EACH side of the two cuts. -/
def WideShape (n L H : ℕ) (strict : Bool) (b : Block) : Prop :=
  Shape n L H strict b ∨
  (b.i < L ∧ L ≤ b.u ∧ b.u < b.t ∧ b.t < b.s ∧ b.s < b.v ∧
    b.v < H ∧ H ≤ b.j ∧ b.j+2 < n ∧ 2 ≤ b.i)

structure Fit (x : ℕ → ℤ) (n L H : ℕ) (strict : Bool) (b : Block) : Prop where
  shape : WideShape n L H strict b
  step : 0 < x b.u-x b.i ∧ x b.u-x b.i ≤ x n ∧ (strict = true → x b.u-x b.i < x n)
  linked : x b.t-x b.u = x b.u-x b.i ∧ x b.v-x b.s = x b.u-x b.i ∧
    x b.j-x b.v = x b.u-x b.i ∧ (b.t < b.s → x b.s-x b.t = x b.u-x b.i)
  translates : ∀ z : ℤ, 0 < x b.i+z*(x b.u-x b.i) → x b.i+z*(x b.u-x b.i) < 3*x n →
    ∃ r, r < n ∧ x r = x b.i+z*(x b.u-x b.i)

structure WideRanked (k : ℤ) (D A : Marks) (x : ℕ → ℤ) (n L H : ℕ) (strict : Bool) : Prop where
  frame : Frame x n L H strict
  data : Data k (x n) D A
  labels : A.card ≤ D.card
  marks : A.card ≤ 15
  rank : ∀ z ∈ A, ∃ i, i < n ∧ x i = z-k
  removed : strict = true → x n ∉ D

theorem WideRanked.block (h : WideRanked k D A x n L H strict) (ha : a ∈ D) :
    ∃ b, Fit x n L H strict b ∧ x b.u-x b.i = a := by
  have f := h.frame
  obtain ⟨lp,lh,hh⟩ := f.sizes
  obtain ⟨cl,cu,cv,cj⟩ := f.cuts
  have d := h.data
  obtain ⟨p,q⟩ := d.bounds a ha
  have lt : strict = true → a < x n := by
    intro e
    exact lt_of_le_of_ne q (fun t => h.removed e (t ▸ ha))
  let E := edge (k+x n) a
  let F := edge (k+2*x n) a
  have em := d.cuts.1.1.inside (mem_image_of_mem (edge (k+x n)) ha)
  have fm := d.cuts.2.1.inside (mem_image_of_mem (edge (k+2*x n)) ha)
  obtain ⟨ei,eu⟩ := mem_product.mp em
  obtain ⟨fv,fj⟩ := mem_product.mp fm
  obtain ⟨i,ir,ix⟩ := h.rank E.1 (mem_filter.mp ei).1
  obtain ⟨u,ur,ux⟩ := h.rank E.2 (mem_filter.mp eu).1
  obtain ⟨v,vr,vx⟩ := h.rank F.1 (mem_filter.mp fv).1
  obtain ⟨j,jr,jx⟩ := h.rank F.2 (mem_filter.mp fj).1
  have ie : E.1 ≤ k+x n := (mem_filter.mp ei).2.2
  have ue : k+x n < E.2 := (mem_filter.mp eu).2.1
  have ve : F.1 ≤ k+2*x n := (mem_filter.mp fv).2.2
  have je : k+2*x n < F.2 := (mem_filter.mp fj).2.1
  have il : i < L := f.reflect ir (by omega)
  have lu : L ≤ u := by have := f.reflect (i:=L-1) (j:=u) (by omega) (by omega); omega
  have vh : v < H := f.reflect vr (by omega)
  have hj : H ≤ j := by have := f.reflect (i:=H-1) (j:=j) (by omega) (by omega); omega
  have ell : E.2-E.1=a := gap_edge _ _
  have rr : F.2-F.1=a := gap_edge _ _
  have anchor (e : strict = true) : u ≠ H-1 := by
    intro eq
    have := (f.anchors e).2
    have := lt e
    rw [eq] at ux
    omega

  have eq1 : x u-x i=a := by omega
  have eq2 : x j-x v=a := by omega
  have euTop : E.2 ≤ k+x n+a := (across (k+x n) a p).2.2.1
  have da : a ∣ E.2 := (across (k+x n) a p).2.2.2.2
  have db : a ∣ F.1 := (across (k+2*x n) a p).2.2.2.1
  have di : a ∣ E.1 := (across (k+x n) a p).2.2.2.1
  have tr (z : ℤ) (lo : 0 < x i+z*(x u-x i)) (hi : x i+z*(x u-x i) < 3*x n) :
      ∃ r, r < n ∧ x r = x i+z*(x u-x i) := by
    rw [eq1] at lo hi ⊢
    obtain ⟨r,rn,e⟩ := h.rank _ (d.covers a ha (E.1+z*a)
      (Int.dvd_add di (Int.dvd_mul_left z a)) (by omega) (by omega))
    exact ⟨r,rn,by omega⟩
  have st : 0 < x u-x i ∧ x u-x i ≤ x n ∧ (strict = true → x u-x i < x n) := by
    rw [eq1]; exact ⟨p,q,lt⟩
  by_cases small : (part a (bandM k (x n) A)).card ≤ 3
  · have adj := d.adjacencyOfSmall ha small
    change (E.2 = F.1 ∧ _) ∨ (F.1 = E.2 + a ∧ _) ∨
      (F.1 = E.2 + 2*a ∧ _ = ({E.2,E.2+a,F.1} : Marks) ∧ _ ∧ _) at adj
    rcases adj with ⟨same,_⟩|⟨two,_⟩|⟨three,mid,_,_⟩
    · have uv : u=v := f.inject ur vr (by omega)
      refine ⟨⟨i,u,j,i,v,j⟩,⟨.inl ?_,st,?_,tr⟩,eq1⟩
      · exact ⟨il,lu,uv.le,vh,hj,jr,anchor,Or.inl ⟨uv,rfl,rfl⟩⟩
      · dsimp only; omega
    · have uv : u<v := f.reflect ur (by omega)
      refine ⟨⟨i,u,v,u,v,j⟩,⟨.inl ?_,st,?_,tr⟩,eq1⟩
      · exact ⟨il,lu,uv.le,vh,hj,jr,anchor,Or.inr (.inl ⟨uv,rfl,rfl⟩)⟩
      · dsimp only; omega
    · have inside : E.2+a ∈ part a (bandM k (x n) A) := by rw [mid]; simp
      obtain ⟨t,tn,tx⟩ := h.rank _ (mem_filter.mp (mem_filter.mp inside).1).1
      have ut : u<t := f.reflect ur (by omega)
      have tv : t<v := f.reflect tn (by omega)
      obtain ⟨w,wn,wx⟩ := tr (-1) (by omega) (by omega)
      obtain ⟨z,zn,zx⟩ := tr 5 (by omega) (by omega)
      have wi : w<i := f.reflect wn (by omega)
      have jz : j<z := f.reflect jr (by omega)
      refine ⟨⟨i,u,t,t,v,j⟩,⟨.inl ?_,st,?_,tr⟩,eq1⟩
      · exact ⟨il,lu,by dsimp; omega,vh,hj,jr,anchor,Or.inr (.inr ⟨ut,rfl,tv,by dsimp; omega,by dsimp; omega⟩)⟩
      · dsimp only; omega
  have cap := middle_cap d ha h.marks h.labels
  let Y := part a (bandM k (x n) A)
  have span : F.1 = E.2+3*a := by
    have sep : E.2+3*a ≤ F.1 := by
      by_contra! bad
      have sub : Y ⊆ {E.2,E.2+a,E.2+2*a} := by
        intro z hz
        obtain ⟨m,dz⟩ := mem_filter.mp hz
        obtain ⟨zl,zh⟩ := (mem_filter.mp m).2
        have lo : E.2 ≤ z := by
          by_contra! ne
          have := Int.le_of_dvd (by omega : 0 < E.2-z) (Int.dvd_sub da dz)
          omega
        have hi : z ≤ F.1 := by
          by_contra! ne
          have := Int.le_of_dvd (by omega : 0 < z-F.1) (Int.dvd_sub dz db)
          omega
        have div := Int.dvd_sub dz da
        obtain ⟨r,e⟩ := div
        have rg : 0 ≤ r ∧ r ≤ 2 := by
          constructor
          · by_contra! neg
            have := mul_neg_of_pos_of_neg p neg
            omega
          · by_contra! big
            have := mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ r by omega) p.le
            omega
        simp only [mem_insert,mem_singleton]
        have : r=0 ∨ r=1 ∨ r=2 := by omega
        rcases this with rfl|rfl|rfl <;> omega
      have z := card_le_card sub
      have b1 := card_insert_le E.2 ({E.2+a,E.2+2*a} : Marks)
      have b2 := card_insert_le (E.2+a) ({E.2+2*a} : Marks)
      rw [card_singleton] at b2
      unfold Y at z
      omega
    by_contra ne
    have dg := Int.dvd_add da (Int.dvd_mul_left 3 a)
    have := Int.le_of_dvd (by omega : 0 < F.1-(E.2+3*a)) (Int.dvd_sub db dg)
    have inY (z : ℤ) (dz : a ∣ z) (lo : E.2 ≤ z) (hi : z ≤ F.1) : z ∈ Y :=
      mem_filter.mpr ⟨(d.window ha).middle z dz |>.mpr ⟨by omega,by omega⟩,dz⟩
    have sub : ({E.2,E.2+a,E.2+2*a,E.2+3*a,F.1} : Marks) ⊆ Y := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl
      · exact inY _ da le_rfl (by omega)
      · exact inY _ (Int.dvd_add da (dvd_refl a)) (by omega) (by omega)
      · exact inY _ (Int.dvd_add da (Int.dvd_mul_left 2 a)) (by omega) (by omega)
      · exact inY _ dg (by omega) (by omega)
      · exact inY _ db (by omega) le_rfl
    have z := card_le_card sub
    have size : ({E.2,E.2+a,E.2+2*a,E.2+3*a,F.1} : Marks).card = 5 := by
      rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
        card_insert_of_notMem,card_singleton] <;> simp <;> omega
    unfold Y at z
    omega
  obtain ⟨t,tn,tx⟩ := tr 2 (by omega) (by omega)
  obtain ⟨s,sn,sx⟩ := tr 3 (by omega) (by omega)
  obtain ⟨w,wn,wx⟩ := tr (-1) (by omega) (by omega)
  obtain ⟨z,zn,zx⟩ := tr 6 (by omega) (by omega)
  obtain ⟨r,rn,rx⟩ := tr (-2) (by omega) (by omega)
  obtain ⟨b,bn,bx⟩ := tr 7 (by omega) (by omega)
  have ut : u<t := f.reflect ur (by omega)
  have ts : t<s := f.reflect tn (by omega)
  have sv : s<v := f.reflect sn (by omega)
  have wi : w<i := f.reflect wn (by omega)
  have rw' : r<w := f.reflect rn (by omega)
  have jz : j<z := f.reflect jr (by omega)
  have zb : z<b := f.reflect zn (by omega)
  refine ⟨⟨i,u,t,s,v,j⟩,⟨.inr ?_,st,?_,tr⟩,eq1⟩
  · exact ⟨il,lu,ut,ts,sv,vh,hj,by dsimp; omega,by dsimp; omega⟩
  · dsimp only; omega

end PacketRanks.Sixteen
#print axioms PacketRanks.Sixteen.middle_cap
#print axioms PacketRanks.Sixteen.WideRanked.block

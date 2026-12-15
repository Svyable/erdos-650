import PacketWindow
import Grid
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PacketRanks.Sixteen
open WindowBudget Finset

variable {n L H : ℕ} {k N a : ℤ} {D A : Marks} {strict : Bool} {x : ℕ → ℤ}

/-- Every translation still in the open window must land on a mark. -/
structure Fit (x : ℕ → ℤ) (n L H : ℕ) (strict : Bool) (b : Block) : Prop where
  real : Realizes x n L H strict (x b.u-x b.i) b
  floor : 3*x n ≤ 10*(x b.u-x b.i)
  translates : ∀ z : ℤ, -9 ≤ z → z ≤ 9 → 0 < x b.i+z*(x b.u-x b.i) → x b.i+z*(x b.u-x b.i) < 3*x n →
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
  have di : a ∣ E.1 := (across (k+x n) a p).2.2.2.1
  have tr (z : ℤ) (lo : 0 < x i+z*(x u-x i)) (hi : x i+z*(x u-x i) < 3*x n) :
      ∃ r, r < n ∧ x r = x i+z*(x u-x i) := by
    rw [eq1] at lo hi ⊢
    obtain ⟨r,rn,e⟩ := h.rank _ (d.covers a ha (E.1+z*a)
      (Int.dvd_add di (Int.dvd_mul_left z a)) (by omega) (by omega))
    exact ⟨r,rn,by omega⟩
  have st : 0 < x u-x i ∧ x u-x i ≤ x n ∧ (strict = true → x u-x i < x n) := by
    rw [eq1]; exact ⟨p,q,lt⟩
  have bound : 3*x n ≤ 10*(x u-x i) := by
    rw [eq1]; exact stride_floor d ha h.marks h.labels
  have small := three_middle d ha h.marks h.labels
  have adj := d.adjacencyOfSmall ha small
  change (E.2 = F.1 ∧ _) ∨ (F.1 = E.2 + a ∧ _) ∨
    (F.1 = E.2 + 2*a ∧ _ = ({E.2,E.2+a,F.1} : Marks) ∧ _ ∧ _) at adj
  rcases adj with ⟨same,_⟩|⟨two,_⟩|⟨three,mid,_,_⟩
  · have uv : u=v := f.inject ur vr (by omega)
    refine ⟨⟨i,u,j,i,v,j⟩,⟨⟨?_,st,?_,?_⟩,bound,fun z _ _ => tr z⟩,eq1⟩
    · exact ⟨il,lu,uv.le,vh,hj,jr,anchor,Or.inl ⟨uv,rfl,rfl⟩⟩
    · dsimp only; omega
    · intro t; simp [Long] at t; omega
  · have uv : u<v := f.reflect ur (by omega)
    refine ⟨⟨i,u,v,u,v,j⟩,⟨⟨?_,st,?_,?_⟩,bound,fun z _ _ => tr z⟩,eq1⟩
    · exact ⟨il,lu,uv.le,vh,hj,jr,anchor,Or.inr (.inl ⟨uv,rfl,rfl⟩)⟩
    · dsimp only; omega
    · intro t; simp [Long] at t; omega
  · have inside : E.2+a ∈ part a (bandM k (x n) A) := by rw [mid]; simp
    obtain ⟨t,tn,tx⟩ := h.rank _ (mem_filter.mp (mem_filter.mp inside).1).1
    have ut : u<t := f.reflect ur (by omega)
    have tv : t<v := f.reflect tn (by omega)
    obtain ⟨w,wn,wx⟩ := tr (-1) (by omega) (by omega)
    obtain ⟨z,zn,zx⟩ := tr 5 (by omega) (by omega)
    have wi : w < i := f.reflect wn (by omega)
    have jz : j<z := f.reflect jr (by omega)
    refine ⟨⟨i,u,t,t,v,j⟩,⟨⟨?_,st,?_,?_⟩,bound,fun z _ _ => tr z⟩,eq1⟩
    · exact ⟨il,lu,by dsimp; omega,vh,hj,jr,anchor,Or.inr (.inr ⟨ut,rfl,tv,by dsimp; omega,by dsimp; omega⟩)⟩
    · dsimp only; omega
    · exact fun _ => ⟨w,z,wi,jz,zn,by dsimp; omega,by dsimp; omega⟩

end PacketRanks.Sixteen
#print axioms PacketRanks.Sixteen.WideRanked.block

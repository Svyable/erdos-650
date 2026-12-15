import WindowBudget
import Mathlib.Tactic.IntervalCases

/-! Rank packets obtained from actual windows. All indices in a packet are
zero-based. Each label keeps both triples, so matching is part of the data. -/
set_option autoImplicit false
namespace PacketRanks
open WindowBudget Finset

/-- The triples (i,u,t) and (s,v,j) come from the first and second cut. -/
structure Block where
  i : ℕ
  u : ℕ
  t : ℕ
  s : ℕ
  v : ℕ
  j : ℕ
  deriving DecidableEq, Repr

/-- The offsets of the n marks are x 0,...,x (n-1), and x n is N.
L and H are the first middle and first right ranks. -/
structure Frame (x : ℕ → ℤ) (n L H : ℕ) (strict : Bool) : Prop where
  sizes : 0 < L ∧ L < H ∧ H < n
  increasing : ∀ i j, i < j → j < n → x i < x j
  ends : 0 < x 0 ∧ x (n-1) < 3*x n ∧ 0 < x n
  cuts : x (L-1) ≤ x n ∧ x n < x L ∧ x (H-1) ≤ 2*x n ∧ 2*x n < x H
  anchors : strict = true → x (L-1) = x n ∧ x (H-1) = 2*x n

/-- This predicate contains no coordinates. -/
def Shape (n L H : ℕ) (strict : Bool) (b : Block) : Prop :=
  b.i < L ∧ L ≤ b.u ∧ b.u ≤ b.v ∧ b.v < H ∧ H ≤ b.j ∧ b.j < n ∧
  (strict = true → b.u ≠ H-1) ∧
  ((b.u = b.v ∧ b.t = b.j ∧ b.s = b.i) ∨
   (b.u < b.v ∧ b.t = b.v ∧ b.s = b.u) ∨
   (b.u < b.t ∧ b.t ≤ b.s ∧ b.s < b.v ∧ 0 < b.i ∧ b.j+1 < n))

def Long (b : Block) := b.u < b.t ∧ b.t = b.s ∧ b.s < b.v

structure Realizes (x : ℕ → ℤ) (n L H : ℕ) (strict : Bool) (a : ℤ) (b : Block) : Prop where
  shape : Shape n L H strict b
  step : 0 < a ∧ a ≤ x n ∧ (strict = true → a < x n)
  ap : x b.u - x b.i = a ∧ x b.t - x b.u = a ∧
       x b.v - x b.s = a ∧ x b.j - x b.v = a
  extra : Long b → ∃ w z : ℕ, w < b.i ∧ b.j < z ∧ z < n ∧
      x b.i - x w = a ∧ x z - x b.j = a

variable {x : ℕ → ℤ} {n L H : ℕ} {strict : Bool} {k a : ℤ} {D A : Marks}

lemma Frame.le (h : Frame x n L H strict) {i j : ℕ} (e : i ≤ j) (r : j < n) :
    x i ≤ x j := by
  rcases Nat.eq_or_lt_of_le e with t|t
  · rw [t]
  · exact (h.increasing i j t r).le

lemma Frame.reflect (h : Frame x n L H strict) {i j : ℕ} (hi : i < n)
    (t : x i < x j) : i < j := by
  by_contra! u
  exact (h.le u hi).not_gt t

lemma Frame.inject (h : Frame x n L H strict) {i j : ℕ} (hi : i < n)
    (hj : j < n) (t : x i = x j) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · exact ((h.increasing _ _ e hj).ne t).elim
  · exact e
  · exact ((h.increasing _ _ e hi).ne t.symm).elim

/-- A ranked window assumes no facts about its triples or missing cells. -/
structure Ranked (k : ℤ) (D A : Marks) (x : ℕ → ℤ) (n L H : ℕ) (strict : Bool) : Prop where
  frame : Frame x n L H strict
  data : Data k (x n) D A
  labels : A.card ≤ D.card
  rank : ∀ z ∈ A, ∃ i, i < n ∧ x i = z-k
  removed : strict = true → x n ∉ D

theorem Ranked.block (h : Ranked k D A x n L H strict) (ha : a ∈ D) :
    ∃ b, Realizes x n L H strict a b := by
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
  by_cases small : (part a (bandM k (x n) A)).card ≤ 3
  · have adj := d.adjacencyOfSmall ha small
    change (E.2 = F.1 ∧ _) ∨ (F.1 = E.2 + a ∧ _) ∨
      (F.1 = E.2 + 2*a ∧ _ = ({E.2,E.2+a,F.1} : Marks) ∧ _ ∧ _) at adj
    rcases adj with ⟨same,_⟩|⟨two,_⟩|⟨three,mid,pre,post⟩
    · have uv : u=v := f.inject ur vr (by omega)
      refine ⟨⟨i,u,j,i,v,j⟩,⟨?_,⟨p,q,lt⟩,?_,?_⟩⟩
      · exact ⟨il,lu,uv.le,vh,hj,jr,anchor,Or.inl ⟨uv,rfl,rfl⟩⟩
      · dsimp only; omega
      · intro t; simp [Long] at t; omega
    · have uv : u<v := f.reflect ur (by omega)
      refine ⟨⟨i,u,v,u,v,j⟩,⟨?_,⟨p,q,lt⟩,?_,?_⟩⟩
      · exact ⟨il,lu,uv.le,vh,hj,jr,anchor,Or.inr (.inl ⟨uv,rfl,rfl⟩)⟩
      · dsimp only; omega
      · intro t; simp [Long] at t; omega
    · have inside : E.2+a ∈ part a (bandM k (x n) A) := by rw [mid]; simp
      obtain ⟨t,tr,tx⟩ := h.rank (E.2+a) (mem_filter.mp (mem_filter.mp inside).1).1
      obtain ⟨w,wr,wx⟩ := h.rank (E.2-2*a) (mem_filter.mp pre).1
      obtain ⟨z,zr,zx⟩ := h.rank (F.1+2*a) (mem_filter.mp post).1
      have wi : w < i := f.reflect wr (by omega)
      have jz : j < z := f.reflect jr (by omega)
      have ut : u < t := f.reflect ur (by omega)
      have tv : t < v := f.reflect tr (by omega)
      refine ⟨⟨i,u,t,t,v,j⟩,⟨?_,⟨p,q,lt⟩,?_,?_⟩⟩
      · exact ⟨il,lu,by dsimp; omega,vh,hj,jr,anchor,Or.inr (.inr ⟨ut,le_rfl,tv,by dsimp; omega,by dsimp; omega⟩)⟩
      · dsimp only; omega
      · exact fun _ => ⟨w,z,wi,jz,zr,by dsimp; omega,by dsimp; omega⟩

  · have w := d.window ha
    obtain ⟨_,_,uTop,_,du⟩ := across (k+x n) a p
    obtain ⟨_,_,_,dv,_⟩ := across (k+2*x n) a p
    have vNext : k+2*x n < F.1+a := (across (k+2*x n) a p).2.1
    change E.2 ≤ k+x n+a at uTop
    change a ∣ E.2 at du
    change a ∣ F.1 at dv
    have midbounds (z : ℤ) (hz : z ∈ part a (bandM k (x n) A)) : E.2 ≤ z ∧ z ≤ F.1 := by
      obtain ⟨member,dz⟩ := mem_filter.mp hz
      have ⟨low,high⟩ := (w.middle z dz).mp member
      constructor
      · by_contra! hc
        have := Int.le_of_dvd (by omega : 0 < E.2-z) (Int.dvd_sub du dz)
        omega
      · by_contra! hc
        have := Int.le_of_dvd (by omega : 0 < z-F.1) (Int.dvd_sub dz dv)
        omega
    have span : E.2+3*a ≤ F.1 := by
      by_contra! span
      have cap : part a (bandM k (x n) A) ⊆ ({E.2,E.2+a,E.2+2*a} : Marks) := by
        intro z hz
        have ⟨lo,hi⟩ := midbounds z hz
        have dz := (mem_filter.mp hz).2
        obtain ⟨j,hj⟩ := Int.dvd_sub dz du
        have nonneg : 0 ≤ j := by
          by_contra! bad
          have := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) p.le
          omega
        have le2 : j ≤ 2 := by
          by_contra! bad
          have := mul_le_mul_of_nonneg_left (show 3 ≤ j by omega) p.le
          omega
        interval_cases j <;> simp <;> omega
      have sz : ({E.2,E.2+a,E.2+2*a} : Marks).card ≤ 3 := by
        exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
          (by simp)))
      exact small ((card_le_card cap).trans sz)
    have d1 := Int.dvd_add du (dvd_refl a)
    have d2 := Int.dvd_sub dv (dvd_refl a)
    have m1 := (w.middle (E.2+a) d1).mpr (by omega)
    have m2 := (w.middle (F.1-a) d2).mpr (by omega)
    have pre := w.left _ (Int.dvd_sub du (Int.dvd_mul_left 2 a)) (by omega) (by omega)
    have post := w.right _ (Int.dvd_add dv (Int.dvd_mul_left 2 a)) (by omega) (by omega)
    obtain ⟨t,tr,tx⟩ := h.rank (E.2+a) (mem_filter.mp m1).1
    obtain ⟨s,sr,sx⟩ := h.rank (F.1-a) (mem_filter.mp m2).1
    obtain ⟨w,wr,wx⟩ := h.rank (E.2-2*a) (mem_filter.mp pre).1
    obtain ⟨z,zr,zx⟩ := h.rank (F.1+2*a) (mem_filter.mp post).1
    have wi : w < i := f.reflect wr (by omega)
    have jz : j < z := f.reflect jr (by omega)
    have ut : u < t := f.reflect ur (by omega)
    have ts : t < s := f.reflect tr (by omega)
    have sv : s < v := f.reflect sr (by omega)
    refine ⟨⟨i,u,t,s,v,j⟩,⟨?_,⟨p,q,lt⟩,?_,?_⟩⟩
    · have uv := (ut.trans (ts.trans sv)).le
      have ip : 0 < i := by omega
      have jn : j+1 < n := by omega
      exact ⟨il,lu,uv,vh,hj,jr,anchor,Or.inr (.inr ⟨ut,ts.le,sv,ip,jn⟩)⟩
    · dsimp only; omega
    · intro h
      unfold Long at h
      dsimp only at h
      exact ((Nat.ne_of_lt ts) h.2.1).elim

end PacketRanks
#print axioms PacketRanks.Ranked.block


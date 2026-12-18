import PacketRules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedVariables false

/-!
# The divisibility cut on the packet model

`PacketSixteen.Model` forgets which window positions a label divides. `DModel`
keeps one such fact per block: its step `a` divides `k + x b.i`, the window
position of the block's last point at or below `N`. `Ranked.dmodel` shows that
an actual ranked window gives a `DModel` with one block per label, exactly as
`Ranked.model` gives a `Model`, and `DModel.model` forgets the extra fact.

`DModel.div_cut` is the cut that the C++ tree's `--crt` prune applies. If one
block's step divides another's, every point of the larger step is a point of
the smaller one, so on ranks: the larger step's last left point is at or
before the smaller step's, its first right point is at or after, and each of
its middle ranks is a middle rank of the smaller step.
-/

set_option autoImplicit false
namespace PacketSixteen
open WindowBudget Finset

variable {x : ℕ → ℤ} {n L H : ℕ} {strict : Bool} {k a : ℤ} {D A : Marks}

theorem Ranked.dblock (h : Ranked k D A x n L H strict) (ha : a ∈ D) :
    ∃ b, Realizes x n L H strict a b ∧ a ∣ k + x b.i := by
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
  have hd : a ∣ k + x i := Dvd.intro ((k + x n) / a) (by
    rw [ix]
    show a * ((k + x n) / a) = k + (a * ((k + x n) / a) - k)
    ring)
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
  have adj := d.adjacencyOfSmall ha (d.at_most_three_of_fifteen ha h.marks h.labels)
  change (E.2 = F.1 ∧ _) ∨ (F.1 = E.2 + a ∧ _) ∨
    (F.1 = E.2 + 2*a ∧ _ = ({E.2,E.2+a,F.1} : Marks) ∧ _ ∧ _) at adj
  rcases adj with ⟨same,_⟩|⟨two,_⟩|⟨three,mid,pre,post⟩
  · have uv : u=v := f.inject ur vr (by omega)
    refine ⟨⟨i,u,j,i,v,j⟩,⟨?_,⟨p,q,lt⟩,?_,?_,?_⟩,hd⟩
    · exact ⟨il,lu,uv.le,vh,hj,jr,anchor,Or.inl ⟨uv,rfl,rfl⟩⟩
    · dsimp only; omega
    · dsimp only; omega
    · intro t; simp [Long] at t; omega
  · have uv : u<v := f.reflect ur (by omega)
    refine ⟨⟨i,u,v,u,v,j⟩,⟨?_,⟨p,q,lt⟩,?_,?_,?_⟩,hd⟩
    · exact ⟨il,lu,uv.le,vh,hj,jr,anchor,Or.inr (.inl ⟨uv,rfl,rfl⟩)⟩
    · dsimp only; omega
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
    refine ⟨⟨i,u,t,t,v,j⟩,⟨?_,⟨p,q,lt⟩,?_,?_,?_⟩,hd⟩
    · exact ⟨il,lu,by dsimp; omega,vh,hj,jr,anchor,Or.inr (.inr ⟨ut,rfl,tv,by dsimp; omega,by dsimp; omega⟩)⟩
    · dsimp only; omega
    · dsimp only; omega
    · exact fun _ => ⟨w,z,wi,jz,zr,by dsimp; omega,by dsimp; omega⟩

/-- The packet model, with each block's divisibility at its first point. -/
structure DModel (k : ℤ) (x : ℕ → ℤ) (n L H : ℕ) (strict : Bool) (S : Family) : Prop where
  frame : Frame x n L H strict
  blocks : ∀ b ∈ S, ∃ a, Realizes x n L H strict a b ∧ a ∣ k + x b.i
  unique : ∀ b ∈ S, ∀ d ∈ S, x b.u-x b.i=x d.u-x d.i → b=d

theorem DModel.model {S : Family} (h : DModel k x n L H strict S) :
    Model x n L H strict S := by
  refine ⟨h.frame, ?_, h.unique⟩
  intro b hb
  obtain ⟨a, r, _⟩ := h.blocks b hb
  exact ⟨a, r⟩

theorem Ranked.dmodel (h : Ranked k D A x n L H strict) :
    ∃ S : Family, S.card = D.card ∧ DModel k x n L H strict S := by
  classical
  choose f hf using fun a : {a // a ∈ D} => h.dblock a.property
  have inj : Function.Injective f := by
    intro a b t
    have q := (hf a).1.ap.1
    rw [t,(hf b).1.ap.1] at q
    exact Subtype.ext q.symm
  refine ⟨D.attach.image f,by rw [card_image_of_injective _ inj,card_attach],h.frame,?_,?_⟩
  · intro b hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    exact ⟨_,hf a⟩
  · intro b hb d hd t
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    obtain ⟨c,_,rfl⟩ := mem_image.mp hd
    rw [(hf a).1.ap.1,(hf c).1.ap.1] at t
    exact congrArg f (Subtype.ext t)

/-! ## Integer facts about one progression -/

namespace DivCut

theorem below_last {e y z N : ℤ} (he : 0 < e) (hd : e ∣ y - z) (hy : y ≤ N)
    (hz : N < z + e) : y ≤ z := by
  obtain ⟨m, hm⟩ := hd
  by_cases h : m ≤ 0
  · have := mul_le_mul_of_nonneg_left h he.le
    linarith
  · have h1 : (1 : ℤ) ≤ m := by omega
    have := mul_le_mul_of_nonneg_left h1 he.le
    linarith

theorem above_first {e y z M : ℤ} (he : 0 < e) (hd : e ∣ y - z) (hy : M < y)
    (hz : z - e ≤ M) : z ≤ y := by
  obtain ⟨m, hm⟩ := hd
  by_cases h : 0 ≤ m
  · have := mul_le_mul_of_nonneg_left h he.le
    linarith
  · have h1 : m ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left h1 he.le
    linarith

theorem three_values {e y z : ℤ} (he : 0 < e) (hd : e ∣ y - z) (h1 : z ≤ y)
    (h2 : y ≤ z + 2 * e) : y = z ∨ y = z + e ∨ y = z + 2 * e := by
  obtain ⟨m, hm⟩ := hd
  have m0 : 0 ≤ m := by
    by_contra hh
    have h3 : m ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left h3 he.le
    linarith
  have m2 : m ≤ 2 := by
    by_contra hh
    have h3 : 3 ≤ m := by omega
    have := mul_le_mul_of_nonneg_left h3 he.le
    linarith
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · left; linarith
  · right; left; linarith
  · right; right; linarith

theorem dsub {e y z : ℤ} (h1 : e ∣ y) (h2 : e ∣ z) : e ∣ y - z := by
  obtain ⟨c, rfl⟩ := h1
  obtain ⟨d, rfl⟩ := h2
  exact ⟨c - d, by ring⟩

theorem dadd {e y z : ℤ} (h1 : e ∣ y) (h2 : e ∣ z) : e ∣ y + z := by
  obtain ⟨c, rfl⟩ := h1
  obtain ⟨d, rfl⟩ := h2
  exact ⟨c + d, by ring⟩

theorem shift {e X Y X' Y' s t : ℤ} (h : e ∣ X - Y) (hs : e ∣ s) (ht : e ∣ t)
    (hX : X' = X + s) (hY : Y' = Y + t) : e ∣ X' - Y' := by
  have q : X' - Y' = (X - Y) + s - t := by rw [hX, hY]; ring
  rw [q]
  exact dsub (dadd h hs) ht

end DivCut

open DivCut

/-! ## Facts about one realized block -/

theorem Realizes.places (F : Frame x n L H strict) {b : Block}
    (h : Realizes x n L H strict a b) :
    x b.i ≤ x n ∧ x n < x b.u ∧ x b.v ≤ 2 * x n ∧ 2 * x n < x b.j ∧
    b.j < n ∧ b.u ≤ b.v ∧ L ≤ b.u ∧ b.v < H := by
  have sh : Shape n L H strict b := h.shape
  unfold Shape at sh
  obtain ⟨hiL, hLu, huv, hvH, hHj, hjn, -, -⟩ := sh
  obtain ⟨hL, hLH, hHn⟩ := F.sizes
  obtain ⟨c1, c2, c3, c4⟩ := F.cuts
  refine ⟨?_, ?_, ?_, ?_, hjn, huv, hLu, hvH⟩
  · have := F.le (i := b.i) (j := L-1) (by omega) (by omega); linarith
  · have := F.le (i := L) (j := b.u) hLu (by omega); linarith
  · have := F.le (i := b.v) (j := H-1) (by omega) (by omega); linarith
  · have := F.le (i := H) (j := b.j) hHj hjn; linarith

/-- The points of a block, as multiples of its step past its first point. -/
theorem Realizes.offsets {b : Block} (h : Realizes x n L H strict a b) :
    ∃ m : ℤ, 1 ≤ m ∧ m ≤ 3 ∧ x b.u = x b.i + a ∧ x b.t = x b.i + 2 * a ∧
      x b.v = x b.i + m * a ∧ x b.j = x b.i + (m + 1) * a := by
  have sh : Shape n L H strict b := h.shape
  unfold Shape at sh
  obtain ⟨-, -, -, -, -, -, -, sh⟩ := sh
  obtain ⟨h1, h2, h3, h4⟩ := h.ap
  rcases sh with ⟨_, _, si⟩ | ⟨_, _, su⟩ | ⟨_, ts, _, _, _⟩
  · rw [si] at h3
    exact ⟨1, le_refl _, by omega, by linarith, by linarith, by linarith, by linarith⟩
  · rw [su] at h3
    exact ⟨2, by omega, by omega, by linarith, by linarith, by linarith, by linarith⟩
  · rw [← ts] at h3
    exact ⟨3, by omega, le_refl _, by linarith, by linarith, by linarith, by linarith⟩

/-- The middle ranks of a block: `u`, `v`, and `t` when it lies strictly between. -/
def Mid (b : Block) (r : ℕ) : Prop :=
  r = b.u ∨ r = b.v ∨ (b.u < b.t ∧ b.t < b.v ∧ r = b.t)

/-- **The divisibility cut.** If the step `e` of block `c` divides the step `a`
of block `b`, then every point of `b` is a point of `c`. On ranks: `b.i ≤ c.i`,
`c.j ≤ b.j`, and every middle rank of `b` is a middle rank of `c`. -/
theorem div_cut (F : Frame x n L H strict) {b c : Block} {e : ℤ}
    (hb : Realizes x n L H strict a b) (hbd : a ∣ k + x b.i)
    (hc : Realizes x n L H strict e c) (hcd : e ∣ k + x c.i) (hp : e ∣ a) :
    b.i ≤ c.i ∧ c.j ≤ b.j ∧ ∀ r, Mid b r → Mid c r := by
  have he : 0 < e := hc.step.1
  obtain ⟨bi, bu, bv, bj, -, buv, -, bvH⟩ := hb.places F
  obtain ⟨ci, cu, cv, cj, cjn, cuv, -, cvH⟩ := hc.places F
  obtain ⟨m, -, -, ou, ot, ov, oj⟩ := hb.offsets
  obtain ⟨m', -, m3, pu, -, pv, pj⟩ := hc.offsets
  obtain ⟨hL, hLH, hHn⟩ := F.sizes
  have base : e ∣ x b.i - x c.i := by
    have q : x b.i - x c.i = (k + x b.i) - (k + x c.i) := by ring
    rw [q]
    exact dsub (dvd_trans hp hbd) hcd
  have bin : b.i < n := by
    have sh : Shape n L H strict b := hb.shape
    unfold Shape at sh
    have := sh.1
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hle : x b.i ≤ x c.i := below_last he base bi (by linarith)
    by_contra hh
    have hh' : c.i < b.i := by omega
    have := F.increasing _ _ hh' bin
    linarith
  · have hd : e ∣ x b.j - x c.j :=
      shift base (Dvd.dvd.mul_left hp _) (dvd_mul_left e (m' + 1)) oj pj
    have hle : x c.j ≤ x b.j := above_first he hd bj (by rw [pj]; rw [pv] at cv; linarith)
    by_contra hh
    have hh' : b.j < c.j := by omega
    have := F.increasing _ _ hh' cjn
    linarith
  · intro r hr
    -- the point of `b` at rank `r`, its divisibility and its place in `(N, 2N]`
    have key : r < n ∧ e ∣ x r - x c.i ∧ x n < x r ∧ x r ≤ 2 * x n := by
      rcases hr with rfl | rfl | ⟨ut, tv, rfl⟩
      · refine ⟨by omega, shift base hp (dvd_zero e) ou (by ring), bu, ?_⟩
        have := F.le buv (by omega); linarith
      · refine ⟨by omega, shift base (Dvd.dvd.mul_left hp _) (dvd_zero e) ov (by ring), ?_, bv⟩
        have := F.le buv (by omega); linarith
      · refine ⟨by omega, shift base (Dvd.dvd.mul_left hp _) (dvd_zero e) ot (by ring), ?_, ?_⟩
        · have := F.le ut.le (by omega); linarith
        · have := F.le tv.le (by omega); linarith
    obtain ⟨rn, rd, r1, r2⟩ := key
    have du : e ∣ x r - x c.u := shift rd (dvd_zero e) (dvd_refl e) (by ring) pu
    have dv : e ∣ x r - x c.v := shift rd (dvd_zero e) (dvd_mul_left e m') (by ring) pv
    have lo : x c.u ≤ x r := above_first he du r1 (by linarith)
    have hi : x r ≤ x c.v := below_last he dv r2 (by linarith)
    have cun : c.u < n := by omega
    have cvn : c.v < n := by omega
    have m3e := mul_le_mul_of_nonneg_right m3 he.le
    have vals := three_values he du lo (by linarith)
    have sh : Shape n L H strict c := hc.shape
    unfold Shape at sh
    obtain ⟨-, -, -, -, -, -, -, sh⟩ := sh
    obtain ⟨_, a2, a3, _⟩ := hc.ap
    show r = c.u ∨ r = c.v ∨ (c.u < c.t ∧ c.t < c.v ∧ r = c.t)
    rcases sh with ⟨uv, _, _⟩ | ⟨_, _, su⟩ | ⟨ut, ts, sv, _, _⟩
    · left
      have q : x c.v = x c.u := by rw [uv]
      exact F.inject rn cun (by linarith)
    · rw [su] at a3
      rcases vals with q | q | q
      · exact Or.inl (F.inject rn cun q)
      · exact Or.inr (Or.inl (F.inject rn cvn (by linarith)))
      · exfalso; linarith
    · rw [← ts] at a3
      have ctn : c.t < n := by omega
      rcases vals with q | q | q
      · exact Or.inl (F.inject rn cun q)
      · exact Or.inr (Or.inr ⟨ut, by omega, F.inject rn ctn (by linarith)⟩)
      · exact Or.inr (Or.inl (F.inject rn cvn (by linarith)))

/-- When the step of `c` divides the step of `b` properly and `b` has two middle
ranks, those ranks are the first and last middle ranks of `c`, and `c` is long.
With `div_cut` this is the whole index test the search uses (`crtClash`). -/
theorem div_cut_two (F : Frame x n L H strict) {b c : Block} {e : ℤ}
    (hb : Realizes x n L H strict a b) (hbd : a ∣ k + x b.i)
    (hc : Realizes x n L H strict e c) (hcd : e ∣ k + x c.i) (hp : e ∣ a) (hne : a ≠ e)
    (huv : b.u < b.v) : b.u = c.u ∧ b.v = c.v ∧ c.u < c.t ∧ c.t < c.v := by
  have he : 0 < e := hc.step.1
  have ha : 0 < a := hb.step.1
  obtain ⟨-, -, -, -, -, cuv, -, cvH⟩ := hc.places F
  obtain ⟨-, -, -, -, -, -, -, bvH⟩ := hb.places F
  obtain ⟨hL, hLH, hHn⟩ := F.sizes
  obtain ⟨-, -, mid⟩ := div_cut F hb hbd hc hcd hp
  obtain ⟨m, -, -, ou, -, ov, -⟩ := hb.offsets
  obtain ⟨m', -, m3, pu, -, pv, -⟩ := hc.offsets
  -- the two middle values of `b` are at least `2e` apart
  have bvn : b.v < n := by omega
  have inc := F.increasing _ _ huv bvn
  have hm2 : (2 : ℤ) ≤ m := by
    by_contra hh
    have h1 : m ≤ 1 := by omega
    have := mul_le_mul_of_nonneg_right h1 ha.le
    linarith
  have hma := mul_le_mul_of_nonneg_right hm2 ha.le
  obtain ⟨q, hq⟩ := hp
  have hq2 : (2 : ℤ) ≤ q := by
    by_contra hh
    have h1 : q ≤ 1 := by omega
    by_cases h0 : q ≤ 0
    · have := mul_le_mul_of_nonneg_left h0 he.le
      linarith
    · have : q = 1 := by omega
      subst this
      exact hne (by rw [hq]; ring)
  have hqe := mul_le_mul_of_nonneg_left hq2 he.le
  -- the middle values of `c` lie in `[x c.u, x c.u + 2e]`
  have m3e := mul_le_mul_of_nonneg_right m3 he.le
  have span : ∀ r, Mid c r → c.u ≤ r ∧ r ≤ c.v := by
    intro r hr
    rcases hr with rfl | rfl | ⟨ut, tv, rfl⟩
    · exact ⟨le_refl _, cuv⟩
    · exact ⟨cuv, le_refl _⟩
    · exact ⟨ut.le, tv.le⟩
  have cun : c.u < n := by omega
  have cvn : c.v < n := by omega
  obtain ⟨u1, -⟩ := span _ (mid _ (Or.inl rfl))
  obtain ⟨-, v1⟩ := span _ (mid _ (Or.inr (Or.inl rfl)))
  have xu := F.le u1 (by omega)
  have xv := F.le v1 cvn
  have eu : x b.u = x c.u := by linarith
  have ev : x b.v = x c.v := by linarith
  have wide : x c.v - x c.u = 2 * e := by linarith
  refine ⟨F.inject (by omega) cun eu, F.inject bvn cvn ev, ?_⟩
  have sh : Shape n L H strict c := hc.shape
  unfold Shape at sh
  obtain ⟨-, -, -, -, -, -, -, sh⟩ := sh
  obtain ⟨_, a2, _, _⟩ := hc.ap
  rcases sh with ⟨uv, _, _⟩ | ⟨_, tv, _⟩ | ⟨ut, ts, sv, _, _⟩
  · exfalso
    have : x c.v = x c.u := by rw [uv]
    linarith
  · exfalso
    rw [tv] at a2
    linarith
  · exact ⟨ut, by omega⟩

end PacketSixteen

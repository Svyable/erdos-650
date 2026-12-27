import F3Book.Fiber456Witness
import BoundedCRT
import Mathlib.Data.Int.ModEq

/-! Exact reverse realization of a finite signed-difference cell system in the
actual common-origin open 3N Window. The existing bounded indexed CRT supplies
translated pairwise-coprime steps. We retain exact band counts, not merely a
matching upper bound. No enumeration of the interval. -/
namespace F3Book
open Finset

/-- The arithmetic geometry of a single complete three-hit row. -/
structure RealizedRow (a n d l b r : ℕ) : Prop where
  pos : 0 < d
  step_le : d ≤ n
  two_le : 2*d ≤ b
  left_eq : b-d = l
  right_eq : b+d = r
  left_lo : a < l
  left_hi : l ≤ a+n
  center_lo : a+n < b
  center_hi : b ≤ a+2*n
  right_lo : a+2*n < r
  right_hi : r < a+3*n
  prev : b ≤ a+2*d
  next : a+3*n ≤ b+2*d

private theorem row_geometry {z u v w H P N T A : ℕ}
    (hu : u≤z) (hv : v≤z) (hw : w+u=z+v)
    (hH : 4*z<H) (hP : P=2*H+1) (hN : N=P+2*z)
    (hT : H+3*N<T) (hA : A=T-H) :
    RealizedRow A N (P+w) (T+2*u) (T+P+u+v+z) (T+2*P+2*v+2*z) := by
  constructor <;> omega

/-- The exact full interval contains only the three named multiples. -/
theorem RealizedRow.exact_hits {a n d l b r : ℕ} (g : RealizedRow a n d l b r)
    (dvd : d∣b) (m : ℕ) :
    (a<m ∧ m<a+3*n ∧ d∣m) ↔ (m=l ∨ m=b ∨ m=r) := by
  obtain ⟨q,hq⟩ := dvd
  have hq2 : 2≤q := by
    by_contra hn
    have hh : q=0 ∨ q=1 := by omega
    rcases hh with rfl|rfl
    · rw [Nat.mul_zero] at hq
      have := g.pos; have := g.two_le; omega
    · rw [Nat.mul_one] at hq
      have := g.pos; have := g.two_le; omega
  have h := Sharp456Window.row_exact g.pos hq2 hq
    (by rw [g.left_eq]; exact g.left_lo)
    (by rw [g.right_eq]; exact g.right_hi) g.prev g.next m
  rw [g.left_eq,g.right_eq] at h
  exact h

/-- The middle hit is unique and is never the exceptional aligned endpoint:
the right neighbor is still strictly inside the open window. -/
theorem RealizedRow.center_single {a n d l b r : ℕ} (g : RealizedRow a n d l b r)
    (dvd : d∣b) : CenterSingle (a : ℝ) n d b := by
  refine ⟨dvd,by exact_mod_cast g.center_lo,by exact_mod_cast g.center_hi,?_,?_⟩
  · intro m dm lo hi
    have hl : a+n<m := by exact_mod_cast lo
    have hh : m≤a+2*n := by exact_mod_cast hi
    have np : 0<n := g.pos.trans_le g.step_le
    rcases (g.exact_hits dvd m).mp ⟨by omega,by omega,dm⟩ with rfl|eq|rfl
    · have := g.left_hi; omega
    · exact eq
    · have := g.right_lo; omega
  · rintro ⟨dn,be⟩
    have e : b=a+2*n := by exact_mod_cast be
    have := g.right_eq; have := g.right_hi; omega

/-- A finite natural cell system with injective signed differences admits
an actual full common-origin Window, with all rows center-single, exact size of
each band, and exact total mark count. Negative differences and the empty family
are allowed; the affine shift of the signed differences is part of the construction. -/
theorem realize_signed_cells (E : Finset (ℕ×ℕ)) (B : ℕ)
    (bounded : ∀ p∈E, p.1≤B ∧ p.2≤B)
    (inj : ∀ p∈E, ∀ q∈E, (p.2:ℤ)-p.1 = (q.2:ℤ)-q.1 → p=q) :
    ∃ (x : ℝ) (N : ℕ) (S M : Finset ℕ),
      Window x N S M ∧ S.card=E.card ∧
      (leftBand x N M).card=(E.image Prod.fst).card ∧
      (midBand x N M).card=(E.image fun p => p.1+p.2).card ∧
      (rightBand x N M).card=(E.image Prod.snd).card ∧
      M.card=(E.image Prod.fst).card+(E.image fun p => p.1+p.2).card+(E.image Prod.snd).card ∧
      (∀ d∈S, ∃ b, CenterSingle x N d b) ∧
      Set.Pairwise (S : Set ℕ) Nat.Coprime := by
  classical
  let code (p : ℕ×ℕ) := B+p.2-p.1
  let K := (2*B).factorial
  let z := K*B
  let H := K*(10*(B+1))
  let P := K*(20*(B+1))+1
  let N := P+2*z
  let d (p : ℕ×ℕ) := P+K*code p
  have Kpos : 0<K := Nat.factorial_pos _
  have hcode (p : ℕ×ℕ) (hp : p∈E) : code p+p.1=B+p.2 := by
    dsimp [code]
    have := (bounded p hp).1; omega
  have codeBound : ∀ p∈E, code p≤2*B := by
    intro p hp
    have := hcode p hp
    have := (bounded p hp).2; omega
  have codeInj : Set.InjOn code (E : Set (ℕ×ℕ)) := by
    intro p hp q hq e
    have h1 := hcode p hp
    have h2 := hcode q hq
    exact inj p hp q hq (by omega)
  have hH : 4*z<H := by
    change 4*(K*B)<K*(10*(B+1))
    rw [show 4*(K*B)=K*(4*B) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) Kpos
  have hP : P=2*H+1 := by
    dsimp [P,H]
    ring
  have hN : N=P+2*z := rfl
  obtain ⟨X,hX,crt⟩ := Erdos650General.crt_indexed (2*B) (20*(B+1))
    (H+3*N+2*z) E code (fun p => K*(2*B-2*p.1)) codeInj codeBound
  let T := X-2*z
  let A := T-H
  let l (p : ℕ×ℕ) := T+2*(K*p.1)
  let b (p : ℕ×ℕ) := T+P+K*p.1+K*p.2+z
  let r (p : ℕ×ℕ) := T+2*P+2*(K*p.2)+2*z
  have hT : H+3*N<T := by dsimp [T]; omega
  have geom (p : ℕ×ℕ) (hp : p∈E) : RealizedRow A N (d p) (l p) (b p) (r p) := by
    have hu : K*p.1≤z := Nat.mul_le_mul_left K (bounded p hp).1
    have hv : K*p.2≤z := Nat.mul_le_mul_left K (bounded p hp).2
    have hw := congrArg (fun j : ℕ => K*j) (hcode p hp)
    rw [Nat.mul_add,Nat.mul_add] at hw
    exact row_geometry hu hv hw hH hP hN hT rfl
  have centerDvd (p : ℕ×ℕ) (hp : p∈E) : d p ∣ b p := by
    have h := (Int.natCast_modEq_iff.mpr (crt p hp).symm).dvd
    change ((d p : ℕ):ℤ) ∣ (X:ℤ)-((K*(2*B-2*p.1):ℕ):ℤ) at h
    have hp' : 2*p.1≤2*B := by have := (bounded p hp).1; omega
    rw [Nat.cast_mul,Nat.cast_sub hp'] at h
    have hl : ((l p : ℕ):ℤ) = (X:ℤ)-((K:ℤ)*(2*B-2*(p.1:ℤ))) := by
      dsimp [l,T]
      rw [Nat.cast_sub (by omega : 2*z≤X)]
      push_cast
      dsimp [z]
      push_cast
      ring
    have dl : (d p:ℤ) ∣ (l p:ℤ) := by
      rw [hl]
      push_cast at h
      exact h
    have dl' : d p ∣ l p := by exact_mod_cast dl
    have e : b p=l p+d p := by
      have gg := geom p hp
      have := gg.two_le; have := gg.left_eq; omega
    rw [e]
    exact Nat.dvd_add dl' (dvd_refl _)
  have dInj : Set.InjOn d (E : Set (ℕ×ℕ)) := by
    intro p hp q hq e
    change P+K*code p=P+K*code q at e
    exact codeInj hp hq (Nat.eq_of_mul_eq_mul_left Kpos (Nat.add_left_cancel e))
  let S := E.image d
  let L := E.image l
  let C := E.image b
  let R := E.image r
  let M := L∪C∪R
  have lband (m : ℕ) (hm : m∈L) : A<m ∧ m≤A+N := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact ⟨(geom p hp).left_lo,(geom p hp).left_hi⟩
  have cband (m : ℕ) (hm : m∈C) : A+N<m ∧ m≤A+2*N := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact ⟨(geom p hp).center_lo,(geom p hp).center_hi⟩
  have rband (m : ℕ) (hm : m∈R) : A+2*N<m ∧ m<A+3*N := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact ⟨(geom p hp).right_lo,(geom p hp).right_hi⟩
  have W : Window (A : ℝ) N S M := by
    refine ⟨by exact_mod_cast (show 1≤A by dsimp [A]; omega),?_,?_⟩
    · intro s hs
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
      exact ⟨(geom p hp).pos,(geom p hp).step_le⟩
    · intro m
      constructor
      · intro hm
        have ex : ∃ p∈E, m=l p ∨ m=b p ∨ m=r p := by
          rcases mem_union.mp hm with h|h
          · rcases mem_union.mp h with h|h
            · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
              exact ⟨p,hp,Or.inl rfl⟩
            · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
              exact ⟨p,hp,Or.inr (Or.inl rfl)⟩
          · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
            exact ⟨p,hp,Or.inr (Or.inr rfl)⟩
        obtain ⟨p,hp,h⟩ := ex
        have h' := ((geom p hp).exact_hits (centerDvd p hp) m).mpr h
        exact ⟨by exact_mod_cast h'.1,by exact_mod_cast h'.2.1,d p,mem_image.mpr ⟨p,hp,rfl⟩,h'.2.2⟩
      · rintro ⟨hl,hh,s,hs,hd⟩
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
        rcases ((geom p hp).exact_hits (centerDvd p hp) m).mp ⟨by exact_mod_cast hl,by exact_mod_cast hh,hd⟩
          with e|e|e
        · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨p,hp,e.symm⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨p,hp,e.symm⟩))
        · exact mem_union_right _ (mem_image.mpr ⟨p,hp,e.symm⟩)
  have Lreal : leftBand (A : ℝ) N M = L := by
    ext m
    rw [leftBand,mem_filter]
    constructor
    · rintro ⟨hm,h⟩
      have hh : m≤A+N := by exact_mod_cast h
      rcases mem_union.mp hm with h|h
      · rcases mem_union.mp h with h|h
        · exact h
        · have := (cband m h).1; omega
      · have := (rband m h).1; omega
    · intro hm
      exact ⟨mem_union_left _ (mem_union_left _ hm),by exact_mod_cast (lband m hm).2⟩
  have Creal : midBand (A : ℝ) N M = C := by
    ext m
    rw [midBand,mem_filter]
    constructor
    · rintro ⟨hm,h1,h2⟩
      have hl : A+N<m := by exact_mod_cast h1
      have hh : m≤A+2*N := by exact_mod_cast h2
      rcases mem_union.mp hm with h|h
      · rcases mem_union.mp h with h|h
        · have := (lband m h).2; omega
        · exact h
      · have := (rband m h).1; omega
    · intro hm
      exact ⟨mem_union_left _ (mem_union_right _ hm),by exact_mod_cast (cband m hm).1,by exact_mod_cast (cband m hm).2⟩
  have Rreal : rightBand (A : ℝ) N M = R := by
    ext m
    rw [rightBand,mem_filter]
    constructor
    · rintro ⟨hm,h⟩
      have hh : A+2*N<m := by exact_mod_cast h
      rcases mem_union.mp hm with h|h
      · rcases mem_union.mp h with h|h
        · have := (lband m h).2; omega
        · have := (cband m h).2; omega
      · exact h
    · intro hm
      exact ⟨mem_union_right _ hm,by exact_mod_cast (rband m hm).1⟩
  have Lcard : L.card=(E.image Prod.fst).card := by
    have eq : L=(E.image Prod.fst).image (fun y => T+2*(K*y)) := by
      rw [image_image]
      rfl
    rw [eq,card_image_of_injective]
    intro u v e
    change T+2*(K*u)=T+2*(K*v) at e
    exact Nat.eq_of_mul_eq_mul_left Kpos (by omega)
  have Ccard : C.card=(E.image fun p => p.1+p.2).card := by
    have eq : C=(E.image fun p => p.1+p.2).image (fun y => T+P+K*y+z) := by
      rw [image_image]
      apply image_congr
      intro p _
      change T+P+K*p.1+K*p.2+z = T+P+K*(p.1+p.2)+z
      rw [Nat.mul_add]
      omega
    rw [eq,card_image_of_injective]
    intro u v e
    change T+P+K*u+z=T+P+K*v+z at e
    exact Nat.eq_of_mul_eq_mul_left Kpos (by omega)
  have Rcard : R.card=(E.image Prod.snd).card := by
    have eq : R=(E.image Prod.snd).image (fun y => T+2*P+2*(K*y)+2*z) := by
      rw [image_image]
      rfl
    rw [eq,card_image_of_injective]
    intro u v e
    change T+2*P+2*(K*u)+2*z=T+2*P+2*(K*v)+2*z at e
    exact Nat.eq_of_mul_eq_mul_left Kpos (by omega)
  have disj1 : L∩C=∅ := by
    ext m
    simp only [mem_inter,notMem_empty,iff_false]
    rintro ⟨hl,hc⟩
    have := (lband m hl).2; have := (cband m hc).1; omega
  have disj2 : (L∪C)∩R=∅ := by
    ext m
    simp only [mem_inter,mem_union,notMem_empty,iff_false]
    rintro ⟨h,hr⟩
    rcases h with hl|hc
    · have := (lband m hl).2; have := (rband m hr).1; omega
    · have := (cband m hc).2; have := (rband m hr).1; omega
  have sum1 := card_union_add_card_inter L C
  have sum2 := card_union_add_card_inter (L∪C) R
  rw [disj1,card_empty] at sum1
  rw [disj2,card_empty] at sum2
  have Scard : S.card=E.card := card_image_of_injOn dInj
  refine ⟨(A : ℝ),N,S,M,W,Scard,by rw [Lreal,Lcard],by rw [Creal,Ccard],by rw [Rreal,Rcard],?_,?_,?_⟩
  · change (L∪C∪R).card=_
    omega
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact ⟨b p,(geom p hp).center_single (centerDvd p hp)⟩
  · intro s hs t ht hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (show s∈S from hs)
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (show t∈S from ht)
    have ne : code p≠code q := fun eq => hn (by dsimp [d]; rw [eq])
    rcases lt_or_gt_of_ne ne with h|h
    · exact Erdos650General.coprime_bounded_codes (2*B) (20*(B+1)) h (codeBound q hq)
    · exact (Erdos650General.coprime_bounded_codes (2*B) (20*(B+1)) h (codeBound p hp)).symm

#print axioms RealizedRow.exact_hits
#print axioms RealizedRow.center_single
#print axioms realize_signed_cells
end F3Book

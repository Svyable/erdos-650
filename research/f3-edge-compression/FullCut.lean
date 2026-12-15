import LocalCuts
import Mathlib.Tactic.IntervalCases

/-! A complete first rectangle forces more right marks than left marks. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThreeEdge
open Finset
variable {n : ℕ} {x : Fin n → ℤ} {N : ℤ} {E : Edges n}

private theorem two_max (S : Finset (Fin n)) (x : Fin n → ℤ)
    (inj : Function.Injective x) (h : 2 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, x j < x i ∧ (∀ k ∈ S, x k ≤ x i) ∧
      ∀ k ∈ S, x k < x i → x k ≤ x j := by
  obtain ⟨i,hi,top⟩ := exists_max_image S x (card_pos.mp (by omega))
  have pos : 0 < (S.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj,second⟩ := exists_max_image (S.erase i) x (card_pos.mp pos)
  obtain ⟨ne,m⟩ := mem_erase.mp hj
  refine ⟨i,hi,j,m,lt_of_le_of_ne (top j m) (fun eq => ne (inj eq)),top,?_⟩
  intro k hk lt
  exact second k (mem_erase.mpr ⟨fun e => lt.ne (congrArg x e),hk⟩)

theorem Local.full_left (w : Local N x E)
    (hl : 2 ≤ (band x 0 N).card) (hm : 2 ≤ (band x N (2*N)).card)
    (full : (band x 0 N).card * (band x N (2*N)).card = n+1) :
    (band x 0 N).card < (band x (2*N) (3*N)).card := by
  classical
  let L := band x 0 N
  let M := band x N (2*N)
  let R := band x (2*N) (3*N)
  change L.card < R.card
  by_contra! small
  obtain ⟨i,hi,a,ha,ai,imax,isecond⟩ := two_max L x w.injective hl
  obtain ⟨j,hj,b,hb,bj,jmax,jsecond⟩ := two_max M x w.injective hm
  have il := (mem_filter.mp hi).2
  have al := (mem_filter.mp ha).2
  have jm := (mem_filter.mp hj).2
  have bm := (mem_filter.mp hb).2
  have all : cut E x N = L ×ˢ M := by
    apply eq_of_subset_of_card_le
    · rintro ⟨p,q⟩ h
      obtain ⟨e,l,r⟩ := mem_filter.mp h
      change x p ≤ N at l
      change N < x q at r
      have := w.step p q e
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(w.inside p).1,l⟩,
        mem_filter.mpr ⟨mem_univ _,r,by change x q ≤ 2*N; omega⟩⟩
    · rw [card_product,w.first]
      exact full.le
  have edge (p : Fin n) (hp : p ∈ L) (q : Fin n) (hq : q ∈ M) : (p,q) ∈ E := by
    have m : (p,q) ∈ cut E x N := by rw [all]; exact mem_product.mpr ⟨hp,hq⟩
    exact (mem_filter.mp m).1
  have top := w.step a j (edge a ha j hj)
  have succ (p : Fin n) (hp : p ∈ L) (q : Fin n) (hq : q ∈ M) :
      ∃ k, x k = 2*x q - x p := by
    have h := w.step p q (edge p hp q hq)
    have l := jmax q hq
    rcases w.next p q (edge p hp q hq) with e|⟨k,_,t⟩
    · omega
    exact ⟨k,by omega⟩
  have right (k : Fin n) (lt : x j < x k) : k ∈ R := by
    have ub := w.inside k
    have gt : 2*N < x k := by
      by_contra! t
      have := jmax k (mem_filter.mpr ⟨mem_univ _,by omega,t⟩)
      omega
    exact mem_filter.mpr ⟨mem_univ _,gt,ub.2.le⟩
  let f (p : Fin n) := 2*x j - x p
  have sub : L.image f ⊆ R.image x := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨k,hk⟩ := succ p hp j hj
    have := imax p hp
    exact mem_image.mpr ⟨k,right k (by omega),hk⟩
  have fi : Function.Injective f := by
    intro p q h
    unfold f at h
    exact w.injective (by omega)
  have same : L.image f = R.image x := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ fi,card_image_of_injective _ w.injective]
    exact small
  have floorR (k : Fin n) (lt : x j < x k) : 2*x j - x i ≤ x k := by
    have mem : x k ∈ L.image f := by rw [same]; exact mem_image_of_mem x (right k lt)
    obtain ⟨p,hp,e⟩ := mem_image.mp mem
    have := imax p hp
    unfold f at e
    omega
  obtain ⟨k,hk⟩ := succ i hi b hb
  have eq : x k = x j := by
    rcases lt_trichotomy (x k) (x j) with l|e|g
    · have := jsecond k (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩) l
      omega
    · exact e
    · have := floorR k g
      omega
  obtain ⟨z,hz⟩ := succ a ha b hb
  have far := floorR z (by omega)
  rcases w.prev i b (edge i hi b hb) with l|⟨p,_,e⟩
  · omega
  have := isecond p (mem_filter.mpr ⟨mem_univ _,(w.inside p).1,by omega⟩) (by omega)
  omega

theorem short_ten : ShortTest 10 := by
  apply (exclude_iff 10).mp
  intro n hn lo N x E profile w
  have nine : n = 9 := by omega
  have only (l m r : ℕ) (p : Profile n l m r) : l = 2 ∧ m = 5 ∧ r = 2 := by
    obtain ⟨s,a,b⟩ := p
    have le : m ≤ 9 := by omega
    interval_cases m <;> omega
  obtain ⟨l,m,r⟩ := only _ _ _ profile
  have := w.full_left (by omega) (by omega) (by rw [l,m,nine] <;> decide)
  omega

end ThreeEdge
#print axioms ThreeEdge.Local.full_left
#print axioms ThreeEdge.short_ten

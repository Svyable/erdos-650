import FirstFailure
import ProfileKeys

/-! Removing all congruences from the residual problem.
A trajectory is a set of marked offsets with constant spacing and continuation.
No interaction is required between the phases of different labels. -/
set_option autoImplicit false
namespace FirstFailure
open Finset Erdos650Three

structure Pattern (l m r a : ℕ) (N : ℤ) (D A : Pool) (T : ℤ → Pool) : Prop where
  labels : D.card = l+m+r+1
  sizes : (left N A).card = l ∧ (mid N A).card = m ∧ (right N A).card = r
  count : A.card = l+m+r
  maximum : N ∈ D
  bounds : ∀ d ∈ D, 0 < d ∧ d ≤ N
  anchor : a = 1 ↔ N ∈ T N
  crossing : ∀ d ∈ D, ∃ z ∈ T d, z ≤ N ∧ N < z+d ∧ z+d ∈ T d
  inside : ∀ d ∈ D, ∀ z ∈ T d, z ∈ A ∧ 0 < z ∧ z < 3*N
  spacing : ∀ d ∈ D, ∀ x ∈ T d, ∀ y ∈ T d, x < y → x+d ≤ y
  continuation : ∀ d ∈ D, ∀ z ∈ T d,
    (0 < z-d → z-d ∈ T d) ∧ (z+d < 3*N → z+d ∈ T d)
  owners : ∀ z ∈ A, ∃ d ∈ D, ∃ e ∈ D, e ≠ d ∧ z ∈ T d ∧ z ∈ T e

theorem Circuit.pattern {o N : ℤ} {D : Pool} (h : Circuit o N D) :
    let A := marks o N D
    Pattern (left N A).card (mid N A).card (right N A).card (flag o N)
      N D A (hits o N) := by
  have np := (h.bounds N h.max_mem).1
  have b := bands N (marks o N D) np
  refine ⟨by rw [b,h.tight],⟨rfl,rfl,rfl⟩,b.symm,h.max_mem,h.bounds,?_,?_,?_,?_,?_,?_⟩
  · unfold flag
    rw [hit]
    split
    · rename_i a
      exact iff_of_true rfl ⟨np,by omega,Int.dvd_add a (dvd_refl N)⟩
    · rename_i a
      constructor
      · intro e
        omega
      · rintro ⟨_,_,v⟩
        have t := Int.dvd_sub v (dvd_refl N)
        rw [Int.add_sub_cancel] at t
        exact (a t).elim
  · intro d hd
    obtain ⟨p,u⟩ := h.bounds d hd
    obtain ⟨v,w,x⟩ := cut o d N p
    exact ⟨lastHit o d N,hit.mpr ⟨by omega,by omega,v⟩,w,x,
      hit.mpr ⟨by omega,by omega,(shift v).1⟩⟩
  · intro d hd z hz
    obtain ⟨p,u,_⟩ := hit.mp hz
    exact ⟨mem_biUnion.mpr ⟨d,hd,hz⟩,p,u⟩
  · intro d _ x hx y hy xy
    have t := Int.dvd_sub (hit.mp hy).2.2 (hit.mp hx).2.2
    rw [show o+y-(o+x) = y-x by omega] at t
    have := Int.le_of_dvd (show 0 < y-x by omega) t
    omega
  · intro d hd z hz
    obtain ⟨p,u,v⟩ := hit.mp hz
    have := (h.bounds d hd).1
    exact ⟨fun t => hit.mpr ⟨t,by omega,(shift v).2⟩,
           fun t => hit.mpr ⟨by omega,t,(shift v).1⟩⟩
  · intro z hz
    obtain ⟨d,hd,e,he,ne,v,w⟩ := h.owners hz
    obtain ⟨_,_,p,u,_⟩ := mark.mp hz
    exact ⟨d,hd,e,he,ne,hit.mpr ⟨p,u,v⟩,hit.mpr ⟨p,u,w⟩⟩

def Coverage : Prop :=
  ∀ l m r a : ℕ, (l,m,r,a) ∈ keys →
    ∀ N D A T, Pattern l m r a N D A T → False

theorem exclusion_of_coverage (check : Coverage) : Excluded := by
  intro o N D cap h
  obtain ⟨k,c,orient⟩ := h.orientation
  have key := membership (c.fits cap orient)
  rw [exact_keys] at key
  exact check _ _ _ _ key _ _ _ _ c.pattern

theorem threshold_of_coverage (check : Coverage) :
    (∀ m ≤ 16, f3 m = m) ∧ f3 17 = 16 ∧ IsLeast {m : ℕ | f3 m < m} 17 :=
  apex (exclusion_of_coverage check)

end FirstFailure
#print axioms FirstFailure.Circuit.pattern
#print axioms FirstFailure.exclusion_of_coverage
#print axioms FirstFailure.threshold_of_coverage

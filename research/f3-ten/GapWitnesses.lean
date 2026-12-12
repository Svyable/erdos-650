import F3Nine
import GapObstructions
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650.F3Ten

open Finset

theorem slot_potential {N x a : ℤ} {i : ℤ × ℤ}
    (ha : 0<a) (haN : a≤N) (hi : i∈slots N x a) :
    Potential N (low x a i) (high x a i) := by
  refine ⟨a,ha,haN,(slot_dvd x a i).1,?_⟩
  obtain ⟨hw,ht⟩ := slot_width hi ha haN
  rcases hw with hw | hw
  · left
    unfold high
    rw [hw]
    omega
  · right
    refine ⟨?_,ht hw⟩
    unfold high
    rw [hw]
    omega

private def indexPairs (i j r s : ℤ) : Finset (ℤ × ℤ) :=
  {(i,i+3),(j,j+3),(r,r+4),(s,s+5)}

private theorem indexPairs_card {i j r s : ℤ} (hij : i<j) :
    (indexPairs i j r s).card = 4 := by
  have h01 : (i,i+3) ≠ (j,j+3) := by
    intro h
    have h1 := congrArg Prod.fst h
    dsimp at h1
    omega
  have neq (a b d e : ℤ) (hde : d≠e) : (a,a+d) ≠ (b,b+e) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp at h1 h2
    omega
  have h02 := neq i r 3 4 (by omega)
  have h03 := neq i s 3 5 (by omega)
  have h12 := neq j r 3 4 (by omega)
  have h13 := neq j s 3 5 (by omega)
  have h23 := neq r s 4 5 (by omega)
  simp [indexPairs,h01,h02,h03,h12,h13,h23]

/-- A divisor below N/2 supplies four distinct actual pairs of neighbors
that cannot be any selected pair. The proof charges endpoint divisibility
at gaps 3a, 4a and 5a; it does not assume pairwise gap independence. -/
theorem four_missing_small (N x : ℤ) (S : Finset ℤ) (a : ℤ)
    (haS : a∈S) (ha : 0<a) (hsmall : 2*a<N) :
    ∃ W : Finset (ℤ × ℤ), W.card=4 ∧
      ∀ p∈W, p.1∈neighbors N x S ∧ p.2∈neighbors N x S ∧
        p.1<p.2 ∧ ¬Potential N p.1 p.2 := by
  let k := x/a+1
  let v (i : ℤ) := a*(k+i)
  have ha0 : a≠0 := by omega
  have hv (i : ℤ) : v i = first x a+i*a := by
    dsimp [v,k,first]
    ring
  have hbounds := first_bounds x a ha
  have hinj : Function.Injective v := by
    intro i j hij
    have hh := Int.eq_of_mul_eq_mul_left ha0 hij
    dsimp [v] at hh
    omega
  have hmem (m i : ℤ) (hi0 : 0≤i) (him : i≤m)
      (hwindow : first x a+m*a<x+3*N) : v i∈neighbors N x S := by
    have hlo : 0≤i*a := mul_nonneg hi0 (le_of_lt ha)
    have hhi : i*a≤m*a := mul_le_mul_of_nonneg_right him (le_of_lt ha)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioo.mpr ⟨?_,?_⟩,a,haS,?_⟩
    · rw [hv]
      omega
    · rw [hv]
      omega
    · exact ⟨k+i,rfl⟩
  have hlt (i j : ℤ) (hij : i<j) : v i<v j := by
    exact mul_lt_mul_of_pos_left (by omega : k+i<k+j) ha
  obtain ⟨i,j,hi0,hij,hj2,himod,hjmod⟩ := two_nonzero_mod_three k
  obtain ⟨r,hr0,hr1,hrmod⟩ := one_nonzero_mod_two k
  have hi3 : ¬Potential N (v i) (v (i+3)) := by
    simpa [v,add_assoc] using three_gap_forbidden (N:=N) (a:=a) ha0 himod
  have hj3 : ¬Potential N (v j) (v (j+3)) := by
    simpa [v,add_assoc] using three_gap_forbidden (N:=N) (a:=a) ha0 hjmod
  have hr4 : ¬Potential N (v r) (v (r+4)) := by
    simpa [v,add_assoc] using four_gap_forbidden (N:=N) (a:=a) ha0 hrmod
  have build (s m : ℤ) (hs0 : 0≤s) (hsm : s+5≤m) (hm : 5≤m)
      (hwindow : first x a+m*a<x+3*N)
      (hs5 : ¬Potential N (v s) (v (s+5))) :
      ∃ W : Finset (ℤ × ℤ), W.card=4 ∧
        ∀ p∈W, p.1∈neighbors N x S ∧ p.2∈neighbors N x S ∧
          p.1<p.2 ∧ ¬Potential N p.1 p.2 := by
    let e (p : ℤ × ℤ) := (v p.1,v p.2)
    have he : Function.Injective e := by
      intro p q hpq
      exact Prod.ext (hinj (congrArg Prod.fst hpq)) (hinj (congrArg Prod.snd hpq))
    refine ⟨(indexPairs i j r s).image e,?_,?_⟩
    · rw [Finset.card_image_of_injective _ he]
      exact indexPairs_card hij
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      simp only [indexPairs,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨hmem m i hi0 (by omega) hwindow,
          hmem m (i+3) (by omega) (by omega) hwindow,
          hlt i (i+3) (by omega),hi3⟩
      · exact ⟨hmem m j (by omega) (by omega) hwindow,
          hmem m (j+3) (by omega) (by omega) hwindow,
          hlt j (j+3) (by omega),hj3⟩
      · exact ⟨hmem m r hr0 (by omega) hwindow,
          hmem m (r+4) (by omega) (by omega) hwindow,
          hlt r (r+4) (by omega),hr4⟩
      · exact ⟨hmem m s hs0 (by omega) hwindow,
          hmem m (s+5) (by omega) hsm hwindow,
          hlt s (s+5) (by omega),hs5⟩
  by_cases hlong : 2*N<5*a
  · apply build 0 5 (by omega) (by omega) (by omega)
      (six_window ha hsmall hbounds).2
    apply beyond_twoN_forbidden
    have hd : v (0+5)-v 0=5*a := by dsimp [v]; ring
    rw [hd]
    exact hlong
  · obtain ⟨s,hs0,hs1,hsmod⟩ := one_nonzero_mod_five k
    apply build s 6 hs0 (by omega) (by omega)
      (seven_window ha (by omega) hbounds).2
    simpa [v,add_assoc] using five_gap_forbidden (N:=N) (a:=a) ha0 hsmod

/-- The half-size divisor supplies a forbidden long pair. Its length
3a=3N/2 keeps it distinct from all adjacent gaps shorter than N/2. -/
theorem missing_half (N x : ℤ) (S : Finset ℤ) (a : ℤ)
    (haS : a∈S) (ha : 0<a) (hhalf : 2*a=N) :
    ∃ u v : ℤ, u∈neighbors N x S ∧ v∈neighbors N x S ∧
      u<v ∧ N<2*(v-u) ∧ ¬Potential N u v := by
  let k := x/a+1
  let v (i : ℤ) := a*(k+i)
  have ha0 : a≠0 := by omega
  have hv (i : ℤ) : v i = first x a+i*a := by
    dsimp [v,k,first]
    ring
  have hbounds := first_bounds x a ha
  have hwindow := (half_window ha hhalf hbounds).2
  have hmem (i : ℤ) (hi0 : 0≤i) (hi4 : i≤4) : v i∈neighbors N x S := by
    have hlo : 0≤i*a := mul_nonneg hi0 (le_of_lt ha)
    have hhi : i*a≤4*a := mul_le_mul_of_nonneg_right hi4 (le_of_lt ha)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioo.mpr ⟨?_,?_⟩,a,haS,?_⟩
    · rw [hv]
      omega
    · rw [hv]
      omega
    · exact ⟨k+i,rfl⟩
  obtain ⟨i,hi0,hi1,himod⟩ := one_nonzero_mod_three k
  have hd : v (i+3)-v i=3*a := by dsimp [v]; ring
  refine ⟨v i,v (i+3),hmem i hi0 (by omega),
    hmem (i+3) (by omega) (by omega),?_,?_,?_⟩
  · omega
  · omega
  · simpa [v,add_assoc] using three_gap_forbidden (N:=N) (a:=a) ha0 himod

#print axioms slot_potential
#print axioms four_missing_small
#print axioms missing_half

end Erdos650.F3Ten

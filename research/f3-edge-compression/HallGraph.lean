import GraphDeficit
import Mathlib.Tactic.Choose

set_option autoImplicit false
namespace ThreeEdge
open Finset

def menu (k N a : ℤ) := (Ioo k (k+3*N)).filter (fun z => a ∣ z)

theorem deficit {V : Type} {U : Finset V} {k N : ℤ} {a : V → ℤ}
    (inj : Function.Injective a) (size : ∀ v ∈ U, 0 < a v ∧ a v ≤ N)
    (bad : (U.biUnion (fun v => menu k N (a v))).card < U.card) :
    ∃ n < U.card, ∃ G : Graph n, ∃ M : ℤ, 0 < M ∧ M ≤ 5 * (5 : ℤ)^n ∧
      ∃ y, Model G M y := by
  classical
  let S := U.biUnion (fun v => menu k N (a v))
  let n := S.card
  change n < U.card at bad
  let f := (Fintype.equivFinOfCardEq (show Fintype.card S = n by simp [n])).symm
  let z (i : Fin n) := (f i).val
  let x (i : Fin n) := z i - k
  have mem (v : V) (hv : v ∈ U) (w : ℤ) (d : a v ∣ w) (l : k < w) (r : w < k+3*N) :
      ∃ i, z i = w := by
    have hw : w ∈ S := mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_Ioo.mpr ⟨l,r⟩,d⟩⟩
    obtain ⟨i,e⟩ := f.surjective ⟨w,hw⟩
    exact ⟨i,congrArg Subtype.val e⟩
  have inside (i : Fin n) : k < z i ∧ z i < k+3*N := by
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp (show z i ∈ S from (f i).property)
    exact mem_Ioo.mp (mem_filter.mp hv).1
  let E (i j : Fin n) := ∃ v ∈ U, a v ∣ z i ∧ z j = z i + a v
  let g := (Fintype.equivFinOfCardEq (show Fintype.card U = U.card by simp)).symm
  let b (t : Fin (n+1)) := (g (Fin.castLE bad t)).val
  have hb (t : Fin (n+1)) : b t ∈ U := (g (Fin.castLE bad t)).property
  have get (t : Fin (n+1)) : ∃ i j, E i j ∧ z j = z i + a (b t) := by
    let d := a (b t)
    have hp : 0 < d := (size _ (hb t)).1
    have hu : d ≤ N := (size _ (hb t)).2
    let w := k - k % d + d
    have hx : k < w ∧ w ≤ k+d := by
      have l := Int.emod_nonneg k hp.ne'
      have u := Int.emod_lt_of_pos k hp
      unfold w
      omega
    have hd : d ∣ w := by
      refine ⟨k / d + 1, ?_⟩
      unfold w
      rw [Int.emod_def]
      ring
    obtain ⟨i,hi⟩ := mem _ (hb t) w hd hx.1 (by omega)
    obtain ⟨j,hj⟩ := mem _ (hb t) (w+d) (Int.dvd_add hd (dvd_refl d)) (by omega) (by omega)
    have e : z j = z i + d := by rw [hi,hj]
    exact ⟨i,j,⟨b t,hb t,by rw [hi]; exact hd,e⟩,e⟩
  choose i j he hg using get
  let G : Graph n := ⟨E,i,j,he⟩
  have model : Model G N x := by
    refine ⟨lt_of_lt_of_le (size _ (hb 0)).1 (size _ (hb 0)).2,?_,?_,?_,?_,?_,?_⟩
    · intro p
      have := inside p
      unfold x
      omega
    · intro p q eq
      apply f.injective
      apply Subtype.ext
      change z p = z q
      unfold x at eq
      omega
    · rintro p q ⟨v,hv,_,e⟩
      have := size v hv
      unfold x
      omega
    · rintro p q ⟨v,hv,d,e⟩
      unfold x
      by_cases h : z p - a v ≤ k
      · left; omega
      have hp := inside p
      have := size v hv
      have dv := Int.dvd_sub d (dvd_refl (a v))
      obtain ⟨r,er⟩ := mem v hv _ dv (by omega) (by omega)
      exact .inr ⟨r,⟨v,hv,by rw [er]; exact dv,by omega⟩,by omega⟩
    · rintro p q ⟨v,hv,d,e⟩
      unfold x
      by_cases h : k+3*N ≤ z q + a v
      · left; omega
      have hq := inside q
      have := size v hv
      have dq : a v ∣ z q := by rw [e]; exact Int.dvd_add d (dvd_refl _)
      obtain ⟨r,er⟩ := mem v hv _ (Int.dvd_add dq (dvd_refl (a v))) (by omega) (by omega)
      exact .inr ⟨r,⟨v,hv,dq,er⟩,by omega⟩
    · intro p q eq
      change x (j p) - x (i p) = x (j q) - x (i q) at eq
      unfold x at eq
      have e : a (b p) = a (b q) := by rw [hg p,hg q] at eq; omega
      have u : Fin.castLE bad p = Fin.castLE bad q := g.injective (Subtype.ext (inj e))
      have hv := congrArg Fin.val u
      exact Fin.ext hv
  obtain ⟨M,bnd,y,m⟩ := small_model model
  exact ⟨n,bad,G,M,m.pos,bnd,y,m⟩

theorem hall {V : Type} [Fintype V] {a : V → ℤ} {limit : ℕ} {N : ℤ}
    (cover : Coverage limit) (count : Fintype.card V ≤ limit)
    (inj : Function.Injective a) (size : ∀ v, 0 < a v ∧ a v ≤ N) (k : ℤ) :
    ∃ f : V → ℤ, Function.Injective f ∧ ∀ v, k < f v ∧ f v < k+3*N ∧ a v ∣ f v := by
  classical
  let t := fun v => menu k N (a v)
  have h (U : Finset V) : U.card ≤ (U.biUnion t).card := by
    by_contra! bad
    obtain ⟨n,lt,G,M,p,u,y,m⟩ := deficit (U := U) (N := N) (k := k) inj (fun v _ => size v) bad
    exact cover n (lt.trans_le ((card_le_univ U).trans count)) G M p u y m
  obtain ⟨f,hf,d⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp h
  refine ⟨f,hf,fun v => ?_⟩
  obtain ⟨hw,dv⟩ := mem_filter.mp (d v)
  exact ⟨(mem_Ioo.mp hw).1,(mem_Ioo.mp hw).2,dv⟩
end ThreeEdge
#print axioms ThreeEdge.deficit
#print axioms ThreeEdge.hall

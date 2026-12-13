import CollisionBound
import PureThreeCore

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650PureThree

theorem pair_capacities {E : Finset Cell} {L T R : Finset ℤ}
    (hE : E⊆L×ˢR) (hT : ∀ p∈E,sumKey p∈T) :
    E.card≤L.card*R.card ∧ E.card≤L.card*T.card ∧ E.card≤T.card*R.card := by
  have h₁ := Finset.card_le_card hE
  rw [Finset.card_product] at h₁
  refine ⟨h₁,?_,?_⟩
  · rw [←Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p : Cell => (p.1,sumKey p))
    · intro p hp
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hE hp)).1,hT p hp⟩
    · intro p _ q _ he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change p.1=q.1 at h₁
      change p.1+p.2=q.1+q.2 at h₂
      exact Prod.ext h₁ (by omega)
  · rw [←Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p : Cell => (sumKey p,p.2))
    · intro p hp
      exact Finset.mem_product.mpr ⟨hT p hp,(Finset.mem_product.mp (hE hp)).2⟩
    · intro p _ q _ he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change p.1+p.2=q.1+q.2 at h₁
      change p.2=q.2 at h₂
      exact Prod.ext (by omega) h₂

/-- No bound on the window origin, scale, or label count. All pure-three
collision inequalities apply to regular windows whose two cuts glue
through the unique middle multiple of each label. -/
theorem actual_middle_sieve {S G : Finset ℤ} {k N : ℤ}
    (hlabels : ∀ a∈S,0<a ∧ a≤N)
    (hG : ∀ z∈G,k<z ∧ z<k+3*N)
    (hcover : ∀ a∈S,∀ z,k<z → z<k+3*N → a∣z → z∈G)
    (hreg : ∀ a∈S,a<N ∨ ¬N∣k)
    (hunique : ∀ a∈S,∀ u v : ℤ,k+N<u → u≤k+2*N → k+N<v → v≤k+2*N →
      a∣u → a∣v → u=v) :
    let l := (leftBand G k N).card
    let m := ((middleBand G k N).image (fun t : ℤ => 2*t)).card
    let r := (rightBand G k N).card
    l+m+r≤G.card ∧ S.card≤l*r ∧ S.card≤l*m ∧ S.card≤m*r ∧
      ∀ t : ℕ,2*t*S.card≤min l r*(l*r-S.card)+m*(t*(t+1)) := by
  classical
  let L := leftBand G k N
  let T := (middleBand G k N).image (fun t : ℤ => 2*t)
  let R := rightBand G k N
  let E := S.image (endpoints k N)
  have hg := regular_middle_glue hlabels hG hcover hreg hunique
  change E.card=S.card ∧ E⊆L×ˢR ∧ Set.InjOn diffKey (↑E : Set Cell) ∧
    (∀ e∈E,sumKey e∈T) ∧ L.card+T.card+R.card≤G.card at hg
  obtain ⟨hcard,hsub,hinj,hsum,hsize⟩ := hg
  obtain ⟨h₁,h₂,h₃⟩ := pair_capacities hsub hsum
  rw [hcard] at h₁ h₂ h₃
  refine ⟨hsize,h₁,h₂,h₃,?_⟩
  intro t
  have hh := collision_sieve hsub hinj hsum t
  rwa [hcard] at hh

#print axioms pair_capacities
#print axioms actual_middle_sieve

end Erdos650PureThree

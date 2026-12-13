import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650PureThree

abbrev Cell := ℤ × ℤ

def lower (c a : ℤ) : ℤ := c-c%a
def upper (c a : ℤ) : ℤ := lower c a+a

theorem cut_spec (c a : ℤ) (ha : 0<a) :
    a∣lower c a ∧ lower c a≤c ∧ c<upper c a ∧ upper c a≤c+a := by
  have h0 := Int.emod_nonneg c (by omega : a≠0)
  have h1 := Int.emod_lt_of_pos c ha
  simp only [upper, lower]
  refine ⟨?_,by omega,by omega,by omega⟩
  exact ⟨c/a,by have h := Int.emod_add_mul_ediv c a; omega⟩

/-- For a regular label, the same middle multiple glues the two cuts
when there is only one multiple in the half-open middle strip. -/
theorem one_middle_triple {k N a : ℤ}
    (ha : 0<a ∧ a≤N) (hreg : a<N ∨ ¬N∣k)
    (hunique : ∀ u v : ℤ, k+N<u → u≤k+2*N → k+N<v → v≤k+2*N →
      a∣u → a∣v → u=v) :
    let t := upper (k+N) a
    k<t-a ∧ t-a≤k+N ∧ k+N<t ∧ t≤k+2*N ∧
      k+2*N<t+a ∧ t+a<k+3*N ∧ a∣t-a ∧ a∣t ∧ a∣t+a := by
  dsimp only
  let t := upper (k+N) a
  let s := lower (k+2*N) a
  obtain ⟨htd,_,htlo,hthi⟩ := cut_spec (k+N) a ha.1
  obtain ⟨hsd,hshi,hsnext,_⟩ := cut_spec (k+2*N) a ha.1
  change k+N<t at htlo
  change t≤k+N+a at hthi
  change s≤k+2*N at hshi
  change k+2*N<s+a at hsnext
  have ht : a∣t := Int.dvd_add htd (dvd_refl a)
  have hts : t=s := hunique t s htlo (by omega) (by omega) hshi ht hsd
  have hright : t+a<k+3*N := by
    by_contra! hbad
    have hae : a=N := by omega
    have hte : t=k+2*N := by omega
    have hd : N∣k+2*N := by simpa [hae,hte] using ht
    have hdk := Int.dvd_sub hd (show N∣2*N from dvd_mul_left _ _)
    have hdk' : N∣k := by simpa using hdk
    exact hreg.elim (fun hh => by omega) (fun h => h hdk')
  change k<t-a ∧ t-a≤k+N ∧ k+N<t ∧ t≤k+2*N ∧
      k+2*N<t+a ∧ t+a<k+3*N ∧ a∣t-a ∧ a∣t ∧ a∣t+a
  exact ⟨by omega,by omega,htlo,by omega,by omega,hright,
    Int.dvd_sub ht (dvd_refl a),ht,Int.dvd_add ht (dvd_refl a)⟩

def leftBand (G : Finset ℤ) (k N : ℤ) := G.filter (fun z => k<z ∧ z≤k+N)
def middleBand (G : Finset ℤ) (k N : ℤ) := G.filter (fun z => k+N<z ∧ z≤k+2*N)
def rightBand (G : Finset ℤ) (k N : ℤ) := G.filter (fun z => k+2*N<z ∧ z<k+3*N)

def endpoints (k N a : ℤ) : Cell :=
  (upper (k+N) a-a,upper (k+N) a+a)

theorem endpoint_gap (k N a : ℤ) :
    (endpoints k N a).2-(endpoints k N a).1=2*a := by
  unfold endpoints
  dsimp only
  omega

theorem endpoint_inj (k N : ℤ) : Function.Injective (endpoints k N) := by
  intro a b he
  have hd := congrArg (fun e : Cell => e.2-e.1) he
  change (endpoints k N a).2-(endpoints k N a).1 =
    (endpoints k N b).2-(endpoints k N b).1 at hd
  rw [endpoint_gap,endpoint_gap] at hd
  omega

theorem bands_card {G : Finset ℤ} {k N : ℤ}
    (hG : ∀ z∈G,k<z ∧ z<k+3*N) :
    (leftBand G k N).card+(middleBand G k N).card+(rightBand G k N).card=G.card := by
  classical
  have hpart : leftBand G k N ∪ middleBand G k N ∪ rightBand G k N=G := by
    ext z
    simp only [leftBand,middleBand,rightBand,Finset.mem_union,Finset.mem_filter]
    by_cases hz : z∈G
    · have hh := hG z hz
      simp [hz]
      omega
    · simp [hz]
  have hd₁ : Disjoint (leftBand G k N) (middleBand G k N) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [leftBand,middleBand,Finset.mem_filter] at hz hz'
    omega
  have hd₂ : Disjoint (leftBand G k N ∪ middleBand G k N) (rightBand G k N) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [leftBand,middleBand,rightBand,Finset.mem_union,Finset.mem_filter] at hz hz'
    rcases hz with hz|hz <;> omega
  rw [← Finset.card_union_of_disjoint hd₁,← Finset.card_union_of_disjoint hd₂,hpart]

/-- Actual regular-window to restricted sums/differences adapter.
The one-middle hypothesis is weaker than exactly three multiples:
outer bands may contain additional multiples. -/
theorem regular_middle_glue {S G : Finset ℤ} {k N : ℤ}
    (hlabels : ∀ a∈S,0<a ∧ a≤N)
    (hG : ∀ z∈G,k<z ∧ z<k+3*N)
    (hcover : ∀ a∈S,∀ z,k<z → z<k+3*N → a∣z → z∈G)
    (hreg : ∀ a∈S,a<N ∨ ¬N∣k)
    (hunique : ∀ a∈S,∀ u v : ℤ, k+N<u → u≤k+2*N → k+N<v → v≤k+2*N →
      a∣u → a∣v → u=v) :
    let L := leftBand G k N
    let T := (middleBand G k N).image (fun t : ℤ => 2*t)
    let R := rightBand G k N
    let E := S.image (endpoints k N)
    E.card=S.card ∧ E⊆L×ˢR ∧
      Set.InjOn (fun e : Cell => e.2-e.1) (↑E : Set Cell) ∧
      (∀ e∈E,e.1+e.2∈T) ∧ L.card+T.card+R.card≤G.card := by
  classical
  dsimp only
  refine ⟨Finset.card_image_of_injective _ (endpoint_inj k N),?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hl,hlu,hm,hmu,hr,hru,hdl,hdm,hdr⟩ :=
      one_middle_triple (hlabels a ha) (hreg a ha) (hunique a ha)
    change (upper (k+N) a-a,upper (k+N) a+a) ∈
      leftBand G k N ×ˢ rightBand G k N
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨hcover a ha _ hl (by omega) hdl,hl,hlu⟩,
      Finset.mem_filter.mpr ⟨hcover a ha _ (by omega) hru hdr,hr,hru⟩⟩
  · intro e he f hf hgap
    change e∈S.image (endpoints k N) at he
    change f∈S.image (endpoints k N) at hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
    change (endpoints k N a).2-(endpoints k N a).1 =
      (endpoints k N b).2-(endpoints k N b).1 at hgap
    rw [endpoint_gap,endpoint_gap] at hgap
    have heq : a=b := by omega
    rw [heq]
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hl,hlu,hm,hmu,hr,hru,hdl,hdm,hdr⟩ :=
      one_middle_triple (hlabels a ha) (hreg a ha) (hunique a ha)
    apply Finset.mem_image.mpr
    refine ⟨upper (k+N) a,Finset.mem_filter.mpr
      ⟨hcover a ha _ (by omega) (by omega) hdm,hm,hmu⟩,?_⟩
    unfold endpoints
    dsimp only
    omega
  · have hc : ((middleBand G k N).image (fun t : ℤ => 2*t)).card≤
        (middleBand G k N).card := Finset.card_image_le
    have hh := bands_card hG
    omega

#print axioms cut_spec
#print axioms one_middle_triple
#print axioms endpoint_gap
#print axioms endpoint_inj
#print axioms bands_card
#print axioms regular_middle_glue

end Erdos650PureThree

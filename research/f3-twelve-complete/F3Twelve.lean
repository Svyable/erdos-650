import AllWindows
import F3Nine

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Twelve

/-- The integer cast follows the regular adapter in Regular.lean. -/
theorem nat_windows (S G : Finset ℕ) (k N : ℕ)
    (hS : S.card≤12)
    (ha : ∀ a∈S, 0<a ∧ a≤N)
    (hG : ∀ z∈G, k<z ∧ z<k+3*N)
    (hclosed : ∀ a∈S, ∀ z : ℕ, k<z → z<k+3*N → a∣z → z∈G) :
    S.card≤G.card := by
  classical
  let cast : ℕ → ℤ := fun a => a
  have hinj : Function.Injective cast := by
    intro a b he
    change (a:ℤ)=(b:ℤ) at he
    exact_mod_cast he
  let T := S.image cast
  let H := G.image cast
  have hT : T.card=S.card := Finset.card_image_of_injective S hinj
  have hH : H.card=G.card := Finset.card_image_of_injective G hinj
  have hwin : Window T H (k:ℤ) (N:ℤ) := by
    constructor
    · intro a ha'
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
      have h := ha b hb
      change (0:ℤ)<(b:ℤ) ∧ (b:ℤ)≤N
      exact ⟨by exact_mod_cast (show 0<b by omega),by exact_mod_cast h.2⟩
    · intro z hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
      have h := hG b hb
      change (k:ℤ)<(b:ℤ) ∧ (b:ℤ)<(k:ℤ)+3*(N:ℤ)
      constructor
      · exact_mod_cast h.1
      · exact_mod_cast h.2
    · intro a ha' z hz₁ hz₂ hd
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
      have hz0 : 0≤z := by omega
      let t := z.toNat
      have ht : (t:ℤ)=z := Int.toNat_of_nonneg hz0
      have hk : k<t := by exact_mod_cast (show (k:ℤ)<(t:ℤ) by omega)
      have hu : t<k+3*N := by exact_mod_cast (show (t:ℤ)<(k:ℤ)+3*(N:ℤ) by omega)
      have hdt : b∣t := Int.natCast_dvd_natCast.mp (by
        rw [ht]
        exact hd)
      exact Finset.mem_image.mpr ⟨t,hclosed b hb t hk hu hdt,ht⟩
  have h := all_windows hwin (by omega)
  omega

#print axioms nat_windows
end Erdos650Twelve

namespace Erdos650Three

/-- Use the canonical real-window Hall transport of F3Nine.lean,
with the all-window estimate for every subset through twelve. -/
theorem hall_all_twelve (N : ℕ) (A : Finset ℕ) (hA : A⊆Finset.Icc 1 N)
    (hcard : A.card≤12) (x : ℝ) (hx : 1≤x) (S : Finset A) :
    S.card ≤ (S.biUnion fun a => Neighbors N x a.val).card := by
  classical
  let B := S.image Subtype.val
  let X := ⌊x⌋₊
  let G := B.biUnion (intNeighbors N X)
  have hXle : (X : ℝ)≤x := Nat.floor_le (by linarith)
  have hxX : x<(X:ℝ)+1 := Nat.lt_floor_add_one x
  have hBcard : B.card=S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hB : ∀ a∈B, 0<a ∧ a≤N := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have hh := Finset.mem_Icc.mp (hA i.property)
    omega
  have hB12 : B.card≤12 := by
    have hh := Finset.card_le_univ S
    simp only [Fintype.card_coe] at hh
    omega
  have hG : ∀ b∈G, X<b ∧ b<X+3*N := by
    intro b hb
    obtain ⟨a,_,hb⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1
  have hcover : ∀ a∈B, ∀ b, X<b → b<X+3*N → a∣b → b∈G := by
    intro a ha b hb hb' hd
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  have hBG := Erdos650Twelve.nat_windows B G X N hB12 hB hG hcover
  have hsub : G⊆S.biUnion (fun a => Neighbors N x a.val) := by
    intro b hb
    obtain ⟨a,ha,hba⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hbi,hdiv⟩ := Finset.mem_filter.mp hba
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioo.mp hbi
    have hlo' : (X:ℝ)+1≤b := by exact_mod_cast (show X+1≤b by omega)
    have hhi' : (b:ℝ)<(X:ℝ)+3*(N:ℝ) := by exact_mod_cast hhi
    exact Finset.mem_biUnion.mpr ⟨i,hi,mem_neighbors.mpr ⟨⟨by linarith,by linarith⟩,hdiv⟩⟩
  have hh := Finset.card_le_card hsub
  omega

theorem f3_eq_of_le_twelve (m : ℕ) (hm : m≤12) : f3 m=m := by
  classical
  apply le_antisymm (f3_le m)
  unfold f3
  apply le_csSup ⟨m,fun r hr => good_le hr⟩
  intro N A hA hcard x hx
  have hh : ∀ S : Finset A, S.card ≤ (S.biUnion (fun a => Neighbors N x a.val)).card :=
    hall_all_twelve N A hA (hcard ▸ hm) x hx
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hh
  let e : Fin m ≃ A := (Fintype.equivFinOfCardEq (by simpa using hcard : Fintype.card A=m)).symm
  refine ⟨fun i => (e i).val,fun i => f (e i),?_,hf.comp e.injective,fun i => (e i).property,?_,?_⟩
  · intro i j he
    exact e.injective (Subtype.ext he)
  · intro i
    exact (mem_neighbors.mp (hmem (e i))).1
  · intro i
    exact (mem_neighbors.mp (hmem (e i))).2

theorem f3_twelve : f3 12 = 12 := f3_eq_of_le_twelve 12 (by decide)

#print axioms hall_all_twelve
#print axioms f3_eq_of_le_twelve
#print axioms f3_twelve
end Erdos650Three

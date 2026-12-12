import MissingPairs
import Mathlib.Data.Finset.Sort

namespace Erdos650ElevenPairs
open Finset
open scoped BigOperators

/-- Ordered edges of a finite integer set. -/
def orderedPairs (G : Finset ℤ) : Finset (ℤ × ℤ) :=
  (G ×ˢ G).filter (fun z => z.1 < z.2)

theorem mem_orderedPairs {G : Finset ℤ} {z : ℤ × ℤ} :
    z ∈ orderedPairs G ↔ z.1 ∈ G ∧ z.2 ∈ G ∧ z.1 < z.2 := by
  simp only [orderedPairs, Finset.mem_filter, Finset.mem_product]
  tauto

theorem orderedPairs_card (G : Finset ℤ) :
    2 * (orderedPairs G).card = G.card * (G.card - 1) := by
  let L := G.offDiag.filter (fun z => z.1 < z.2)
  let R := G.offDiag.filter (fun z => ¬ z.1 < z.2)
  have hL : L = orderedPairs G := by
    ext z
    simp only [L, Finset.mem_filter, Finset.mem_offDiag, mem_orderedPairs]
    constructor
    · rintro ⟨⟨h1,h2,_⟩,hlt⟩
      exact ⟨h1,h2,hlt⟩
    · rintro ⟨h1,h2,hlt⟩
      exact ⟨⟨h1,h2,ne_of_lt hlt⟩,hlt⟩
  have hR : R = L.image Prod.swap := by
    ext z
    constructor
    · intro hz
      have hz' : z.1 ∈ G ∧ z.2 ∈ G ∧ z.1 ≠ z.2 :=
        Finset.mem_offDiag.mp (Finset.mem_filter.mp hz).1
      have hlt : z.2 < z.1 := by
        have hh := (Finset.mem_filter.mp hz).2
        omega
      apply Finset.mem_image.mpr
      refine ⟨z.swap, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hz'.2.1,hz'.1,Ne.symm hz'.2.2⟩,hlt⟩
      · cases z
        rfl
    · intro hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      have hw' := Finset.mem_offDiag.mp (Finset.mem_filter.mp hw).1
      have hlt := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨hw'.2.1,hw'.1,Ne.symm hw'.2.2⟩,by
          change ¬ w.2 < w.1
          omega⟩
  have hc : R.card = L.card := by
    rw [hR]
    apply Finset.card_image_of_injective
    intro z w he
    have hh := congrArg Prod.swap he
    simpa using hh
  have hp := Finset.card_filter_add_card_filter_not
    (s := G.offDiag) (fun z : ℤ × ℤ => z.1 < z.2)
  change L.card + R.card = G.offDiag.card at hp
  rw [hc, hL, Finset.offDiag_card] at hp
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- Selected slot edges at the exact integer interval and divisor family. -/
def selectedPairs (S : Finset ℤ) (N x : ℤ) : Finset (ℤ × ℤ) :=
  (S.sigma (Erdos650TenEndpoint.slots N x)).image
    (fun v => (Erdos650TenEndpoint.low x v.1 v.2,Erdos650TenEndpoint.high x v.1 v.2))

def ActualLegal (S : Finset ℤ) (N u v : ℤ) : Prop :=
  ∃ a ∈ S, 0 < a ∧ a ≤ N ∧ a ∣ u ∧
    (v-u=a ∨ (v-u=2*a ∧ N<2*a))

theorem actualLegal_universal {S : Finset ℤ} {N u v : ℤ}
    (h : ActualLegal S N u v) : UniversalLegal N u v := by
  obtain ⟨a,_,ha,haN,hd,hg⟩ := h
  exact ⟨a,ha,haN,hd,hg⟩

theorem selectedPairs_card (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) :
    (selectedPairs S N x).card =
      ∑ a ∈ S, (Erdos650TenEndpoint.slots N x a).card := by
  have hinj : Set.InjOn
      (fun v : Σ a : ℤ, ℤ × ℤ =>
        (Erdos650TenEndpoint.low x v.1 v.2,Erdos650TenEndpoint.high x v.1 v.2))
      ↑(S.sigma (Erdos650TenEndpoint.slots N x)) := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
    obtain ⟨haS,hi⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hbS,hj⟩ := Finset.mem_sigma.mp hb
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    obtain ⟨hab,hij⟩ := Erdos650TenEndpoint.ordered_pair_injective
      (hS a haS).1 (hS a haS).2 (hS b hbS).1 (hS b hbS).2 hi hj h1 h2
    cases hab
    cases hij
    rfl
  unfold selectedPairs
  rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]

theorem selectedPairs_spec {S : Finset ℤ} {N x : ℤ}
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) {z : ℤ × ℤ}
    (hz : z ∈ selectedPairs S N x) :
    z ∈ orderedPairs (Erdos650TenEndpoint.neighbors N x S) ∧
      ActualLegal S N z.1 z.2 := by
  obtain ⟨⟨a,i⟩,hv,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨haS,hi⟩ := Finset.mem_sigma.mp hv
  change a ∈ S at haS
  change i ∈ Erdos650TenEndpoint.slots N x a at hi
  have ha := hS a haS
  obtain ⟨hlo,hlh,hhi⟩ := Erdos650TenEndpoint.slot_bounds hi ha.1 ha.2
  obtain ⟨hdL,hdH⟩ := Erdos650TenEndpoint.slot_dvd x a i
  have hL : Erdos650TenEndpoint.low x a i ∈ Erdos650TenEndpoint.neighbors N x S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hlo,by omega⟩,a,haS,hdL⟩
  have hH : Erdos650TenEndpoint.high x a i ∈ Erdos650TenEndpoint.neighbors N x S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega,hhi⟩,a,haS,hdH⟩
  refine ⟨mem_orderedPairs.mpr ⟨hL,hH,hlh⟩,a,haS,ha.1,ha.2,hdL,?_⟩
  obtain ⟨hw,hw2⟩ := Erdos650TenEndpoint.slot_width hi ha.1 ha.2
  rcases hw with hw | hw
  · left
    simp [Erdos650TenEndpoint.high,hw]
  · right
    refine ⟨?_,hw2 hw⟩
    simp [Erdos650TenEndpoint.high,hw]

theorem actualLegal_gap {S : Finset ℤ} {N u v : ℤ}
    (hhalf : ∀ a ∈ S, N ≤ 2*a) (h : ActualLegal S N u v) :
    N ≤ 2*(v-u) ∧ v-u ≤ 2*N := by
  obtain ⟨a,ha,_,haN,_,hd⟩ := h
  have hh := hhalf a ha
  rcases hd with hd | ⟨hd,_⟩ <;> omega

theorem actualLegal_gap_eq_endpoint {S : Finset ℤ} {N u v : ℤ}
    (h : ActualLegal S N u v) (he : v-u=N) : N ∣ u := by
  obtain ⟨a,_,_,_,hd,hw⟩ := h
  rcases hw with hw | ⟨hw,hwN⟩
  · have ha : a=N := by omega
    simpa [ha] using hd
  · omega

/-- A fifth mutually joined point would force four exact half-N gaps,
then require N to divide two consecutive half-N-separated points. -/
theorem five_high_points_impossible {S : Finset ℤ} {N a b c d e : ℤ}
    (hhalf : ∀ t ∈ S, N ≤ 2*t)
    (_hab : a<b) (_hbc : b<c) (hcd : c<d) (_hde : d<e)
    (h01 : ActualLegal S N a b) (h12 : ActualLegal S N b c)
    (h23 : ActualLegal S N c d) (h34 : ActualLegal S N d e)
    (h04 : ActualLegal S N a e) (h02 : ActualLegal S N a c)
    (h13 : ActualLegal S N b d) : False := by
  have g01 := actualLegal_gap hhalf h01
  have g12 := actualLegal_gap hhalf h12
  have g23 := actualLegal_gap hhalf h23
  have g34 := actualLegal_gap hhalf h34
  have g04 := actualLegal_gap hhalf h04
  have hac : c-a=N := by omega
  have hbd : d-b=N := by omega
  have hgap : 0 < b-a ∧ b-a < N := by omega
  have hNa := actualLegal_gap_eq_endpoint h02 hac
  have hNb := actualLegal_gap_eq_endpoint h13 hbd
  have hdvd : N ∣ b-a := Int.dvd_sub hNb hNa
  have hh := Int.le_of_dvd hgap.1 hdvd
  omega

theorem high_clique_card_le_four (S H : Finset ℤ) (N : ℤ)
    (hhalf : ∀ a ∈ S, N ≤ 2*a)
    (hcomplete : ∀ u ∈ H, ∀ v ∈ H, u<v → ActualLegal S N u v) :
    H.card ≤ 4 := by
  by_contra! hbad
  obtain ⟨K,hKH,hK⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ H.card)
  let e := K.orderEmbOfFin hK
  have he (i : Fin 5) : e i ∈ H := hKH (K.orderEmbOfFin_mem hK i)
  have hlt (i j : Fin 5) (h : i<j) : e i < e j := e.strictMono h
  apply five_high_points_impossible hhalf
    (hlt 0 1 (by decide)) (hlt 1 2 (by decide))
    (hlt 2 3 (by decide)) (hlt 3 4 (by decide))
  · exact hcomplete _ (he 0) _ (he 1) (hlt 0 1 (by decide))
  · exact hcomplete _ (he 1) _ (he 2) (hlt 1 2 (by decide))
  · exact hcomplete _ (he 2) _ (he 3) (hlt 2 3 (by decide))
  · exact hcomplete _ (he 3) _ (he 4) (hlt 3 4 (by decide))
  · exact hcomplete _ (he 0) _ (he 4) (hlt 0 4 (by decide))
  · exact hcomplete _ (he 0) _ (he 2) (hlt 0 2 (by decide))
  · exact hcomplete _ (he 1) _ (he 3) (hlt 1 3 (by decide))

/-- Delete the lower endpoint of every missing edge. What remains is
complete. Thus at most five missing edges on ten vertices force a
five-point clique; the actual arithmetic excludes it. -/
theorem high_selected_capacity (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a ∈ S, 0<a ∧ a≤N)
    (hg : (Erdos650TenEndpoint.neighbors N x S).card=10)
    (hhalf : ∀ a ∈ S, N ≤ 2*a) :
    (selectedPairs S N x).card ≤ 39 := by
  classical
  let G := Erdos650TenEndpoint.neighbors N x S
  let E := selectedPairs S N x
  let D := orderedPairs G \ E
  let C := D.image Prod.fst
  let H := G \ C
  have hsub : E ⊆ orderedPairs G :=
    fun z hz => (selectedPairs_spec hS hz).1
  have htotal : (orderedPairs G).card=45 := by
    have hc := orderedPairs_card G
    change G.card=10 at hg
    rw [hg] at hc
    omega
  have hpart : D.card+E.card=45 := by
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    simpa only [htotal] using hc
  have hC : C.card ≤ D.card := Finset.card_image_le
  have hH : G.card ≤ H.card+C.card := Finset.card_le_card_sdiff_add_card
  have hcomplete : ∀ u ∈ H, ∀ v ∈ H, u<v → ActualLegal S N u v := by
    intro u hu v hv huv
    have huG := (Finset.mem_sdiff.mp hu).1
    have hvG := (Finset.mem_sdiff.mp hv).1
    have hE : (u,v) ∈ E := by
      by_contra hn
      have hd : (u,v) ∈ D := Finset.mem_sdiff.mpr
        ⟨mem_orderedPairs.mpr ⟨huG,hvG,huv⟩,hn⟩
      have hc : u ∈ C := Finset.mem_image.mpr ⟨(u,v),hd,rfl⟩
      exact (Finset.mem_sdiff.mp hu).2 hc
    exact (selectedPairs_spec hS hE).2
  have hfour := high_clique_card_le_four S H N hhalf hcomplete
  change G.card=10 at hg
  change E.card ≤ 39
  omega

/-- The small-divisor witness and the high-divisor clique obstruction
give a uniform improvement from 45 to 39 selected pairs on ten neighbors. -/
theorem selected_pair_capacity_le39 (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a ∈ S, 0<a ∧ a≤N)
    (hg : (Erdos650TenEndpoint.neighbors N x S).card=10) :
    (∑ a ∈ S, (Erdos650TenEndpoint.slots N x a).card) ≤ 39 := by
  classical
  rw [← selectedPairs_card S N x hS]
  by_cases hsmall : ∃ a ∈ S, 2*a<N
  · obtain ⟨a,ha,hasmall⟩ := hsmall
    obtain ⟨F,hF,hmiss⟩ := six_missing_pairs S N x a hS ha hasmall
    let G := Erdos650TenEndpoint.neighbors N x S
    let E := selectedPairs S N x
    have hsub : E ⊆ orderedPairs G := fun z hz => (selectedPairs_spec hS hz).1
    have hFsub : F ⊆ orderedPairs G \ E := by
      intro z hz
      obtain ⟨h1,h2,hlt,hn⟩ := hmiss z hz
      refine Finset.mem_sdiff.mpr ⟨mem_orderedPairs.mpr ⟨h1,h2,hlt⟩,?_⟩
      intro he
      exact hn (actualLegal_universal (selectedPairs_spec hS he).2)
    have hcount := Finset.card_le_card hFsub
    have htotal : (orderedPairs G).card=45 := by
      have hc := orderedPairs_card G
      change G.card=10 at hg
      rw [hg] at hc
      omega
    have hp := Finset.card_sdiff_add_card_eq_card hsub
    change E.card ≤ 39
    omega
  · apply high_selected_capacity S N x hS hg
    intro a ha
    by_contra! hn
    exact hsmall ⟨a,ha,hn⟩

#print axioms orderedPairs_card
#print axioms selectedPairs_card
#print axioms selectedPairs_spec
#print axioms five_high_points_impossible
#print axioms high_clique_card_le_four
#print axioms high_selected_capacity
#print axioms selected_pair_capacity_le39
end Erdos650ElevenPairs

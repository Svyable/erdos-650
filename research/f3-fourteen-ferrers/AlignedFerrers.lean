import AlignedFourteen
import Ferrers

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

namespace Erdos650Twelve.Thirteen

def cutSlots (S : Finset ℤ) (c N : ℤ) : Finset Edge :=
  (S.erase N).image fun a => (c-(slot c N a).1,c+(slot c N a).2)

theorem cutSlots_bounds {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (c : ℤ) (hc : k+N≤c ∧ c≤k+2*N) :
    cutSlots S c N ⊆ beforeCut G c N ×ˢ afterCut G c N ∧
    (cutSlots S c N).card=(S.erase N).card := by
  classical
  have valid (a : ℤ) (ha : a∈S.erase N) : 0<a ∧ a<N := by
    have := h.labels a (Finset.mem_of_mem_erase ha)
    have := (Finset.mem_erase.mp ha).1
    omega
  constructor
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hb,hd,he⟩ := slot_valid (c:=c) (valid a ha)
    have hm := h.multiples a (Finset.mem_of_mem_erase ha)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hm _ (by omega) (by omega) hd,by omega,by omega⟩,
      Finset.mem_filter.mpr ⟨hm _ (by omega) (by omega) he,by omega,by omega⟩⟩
  · unfold cutSlots
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp only at h1 h2
    exact slot_injective (c:=c) (valid a ha) (valid b hb) (Prod.ext (by omega) (by omega))

private theorem occupied {S G : Finset ℤ} {k N c x y : ℤ}
    (h : Window S G k N) (he : (x,y)∈cutSlots S c N) :
    ∃ a∈S.erase N, 0<a ∧ a<N ∧ a∣x ∧ a∣y ∧ slot c N a=(c-x,y-c) := by
  classical
  obtain ⟨a,ha,e⟩ := Finset.mem_image.mp he
  have hl := h.labels a (Finset.mem_of_mem_erase ha)
  have hn := (Finset.mem_erase.mp ha).1
  have hv : 0<a ∧ a<N := by omega
  obtain ⟨_,hx,hy⟩ := slot_valid (c:=c) hv
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  dsimp only at e₁ e₂
  exact ⟨a,ha,hv.1,hv.2,by rwa [e₁] at hx,by rwa [e₂] at hy,Prod.ext (by omega) (by omega)⟩

/-- The minimum left point rules out the outward asymmetric successor overshoot:
its associated label would force another left point farther out. -/
theorem minLeft_successor {S G : Finset ℤ} {k N u y : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hmin : ∀ x∈beforeCut G (k+N) N, u≤x)
    (he : (u,y)∈cutSlots S (k+N) N)
    (hne : y≠2*(k+N)-u) (hlo : k<2*y-u) :
    2*y-u ∈ G := by
  classical
  let c := k+N
  have hc : k+N≤c ∧ c≤k+2*N := by dsimp [c]; omega
  have hb := (cutSlots_bounds h c hc).1 he
  obtain ⟨hlu,hy⟩ := Finset.mem_product.mp hb
  have huu := (Finset.mem_filter.mp hlu).2.1
  obtain ⟨_,_,hyhi⟩ := Finset.mem_filter.mp hy
  change y<c+N at hyhi
  obtain ⟨a,ha,ha0,haN,hu,hy,hslot⟩ := occupied h he
  change slot c N a=(c-u,y-c) at hslot
  have hm := h.multiples a (Finset.mem_of_mem_erase ha)
  have hhi : 2*y-u<k+3*N := by
    by_cases hz : c%a=0
    · rcases anchor_shape (N:=N) hz with ⟨hs,_⟩|⟨hs,_⟩|⟨hs,_⟩
      · rw [hs,Prod.mk.injEq] at hslot
        dsimp [c] at hslot
        omega
      · rw [hs,Prod.mk.injEq] at hslot
        have hd : a∣c-2*a := Int.dvd_sub (Int.dvd_of_emod_eq_zero hz) (Int.dvd_mul_left _ _)
        have hm' : c-2*a∈beforeCut G c N := Finset.mem_filter.mpr
          ⟨hm _ (by dsimp [c] at *; omega) (by dsimp [c] at *; omega) hd,by omega,by omega⟩
        have hh := hmin _ hm'
        omega
      · rw [hs,Prod.mk.injEq] at hslot
        dsimp [c] at *
        omega
    · simp only [slot,if_neg hz,Prod.mk.injEq] at hslot
      dsimp [c] at *
      omega
  exact hm _ hlo hhi (Int.dvd_sub (dvd_mul_of_dvd_right hy 2) hu)


/-- A predecessor overshoots only on one of two explicit graphs. The
asymmetric graph cannot touch the maximum right point. -/
theorem predOvershoot {S G : Finset ℤ} {k N t z : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (he : (t,z)∈cutSlots S (k+2*N) N) (hbad : 2*t-z≤k) :
    t=2*(k+2*N)-z ∨
      (t=3*(k+2*N)-2*z ∧ ∃ z'∈afterCut G (k+2*N) N,z<z') := by
  classical
  let c := k+2*N
  obtain ⟨a,ha,ha0,haN,_,_,hslot⟩ := occupied h he
  change slot c N a=(c-t,z-c) at hslot
  by_cases hz : c%a=0
  · rcases anchor_shape (N:=N) hz with ⟨hs,_⟩|⟨hs,_⟩|⟨hs,_⟩
    · rw [hs,Prod.mk.injEq] at hslot
      exact Or.inl (by dsimp [c] at *; omega)
    · rw [hs,Prod.mk.injEq] at hslot
      have hb := (cutSlots_bounds h c (by dsimp [c]; omega)).1 he
      have hzz := (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).2.2
      dsimp [c] at *
      omega
    · rw [hs,Prod.mk.injEq] at hslot
      have hb := (cutSlots_bounds h c (by dsimp [c]; omega)).1 he
      have htt := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2.1
      have h2 : 2*a<N := by dsimp [c] at htt hslot; omega
      have hd : a∣c+2*a := Int.dvd_add (Int.dvd_of_emod_eq_zero hz) (Int.dvd_mul_left _ _)
      have hm := h.multiples a (Finset.mem_of_mem_erase ha)
      refine Or.inr ⟨by dsimp [c] at *; omega,c+2*a,?_,by omega⟩
      exact Finset.mem_filter.mpr ⟨hm _ (by dsimp [c]; omega) (by dsimp [c]; omega) hd,by omega,by omega⟩
  · simp only [slot,if_neg hz,Prod.mk.injEq] at hslot
    have hb := (cutSlots_bounds h c (by dsimp [c]; omega)).1 he
    have htt := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2.1
    dsimp [c] at *
    omega

theorem strictSuffixRank {S G : Finset ℤ} {k N t z : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hL : (beforeCut G (k+N) N).Nonempty)
    (he : (t,z)∈cutSlots S (k+2*N) N)
    (hgood : k<2*t-z) :
    suffixRank (afterCut G (k+N) N) t ≤ suffixRank (afterCut G (k+2*N) N) z +
      ((beforeCut G (k+N) N).card*(afterCut G (k+N) N).card-(S.erase N).card+1) := by
  classical
  let L := beforeCut G (k+N) N
  let M := afterCut G (k+N) N
  let R := afterCut G (k+2*N) N
  let E := cutSlots S (k+N) N
  let u := L.min' hL
  have hu : u∈L := Finset.min'_mem _ _
  have humin : ∀ x∈L,u≤x := fun x hx => Finset.min'_le _ _ hx
  have bF := (cutSlots_bounds h (k+2*N) (by omega)).1 he
  obtain ⟨ht,hz⟩ := Finset.mem_product.mp bF
  have htM : t∈M := by
    obtain ⟨htG,htlo,hthi⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htG,by omega,by omega⟩
  obtain ⟨_,hzlo,hzhi⟩ := Finset.mem_filter.mp hz
  obtain ⟨_,htlo,hthi⟩ := Finset.mem_filter.mp htM
  obtain ⟨a,ha,_,_,hat,haz,_⟩ := occupied h he
  have hp : 2*t-z∈G := h.multiples a (Finset.mem_of_mem_erase ha) _ hgood (by omega)
    (Int.dvd_sub (dvd_mul_of_dvd_right hat 2) haz)
  have hu' : u≤2*t-z := by
    by_cases hh : 2*t-z<k+N
    · exact humin _ (Finset.mem_filter.mpr ⟨hp,by omega,hh⟩)
    · have hout := (Finset.mem_filter.mp hu).2.2
      omega
  let U := M.filter (fun y => t≤y)
  let V := row E u M
  let Q := (U∩V).erase (2*(k+N)-u)
  have hsub : Q.image (fun y => 2*y-u) ⊆ R.filter (fun v => z≤v) := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyU,hyV⟩ := Finset.mem_inter.mp hy
    have hyt := (Finset.mem_filter.mp hyU).2
    have hG := minLeft_successor h hN humin (mem_row.mp hyV).2 hne (by omega)
    have hGi := h.interior _ hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hG,by omega,by omega⟩,by omega⟩
  have hi : Function.Injective (fun y : ℤ => 2*y-u) := by intro a b hh; change 2*a-u=2*b-u at hh; omega
  have hcap := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi] at hcap
  have hQ : (U∩V).card≤Q.card+1 := by
    by_cases hh : 2*(k+N)-u∈U∩V
    · exact (Finset.card_erase_add_one hh).ge
    · dsimp [Q]
      rw [Finset.erase_eq_of_notMem hh]
      omega
  have hun := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun y => t≤y) M)
    (Finset.filter_subset _ M) : U∪V⊆M)
  have hc := Finset.card_union_add_card_inter U V
  have hE := cutSlots_bounds h (k+N) (by omega)
  have hrow := row_capacity E L M u hu hE.1
  change E.card≤(L.card-1)*M.card+V.card at hrow
  have hEq := hE.2
  change E.card=(S.erase N).card at hEq
  have hl := Finset.card_pos.mpr hL
  have hident : L.card*M.card=(L.card-1)*M.card+M.card := by
    calc
      L.card*M.card = (L.card-1+1)*M.card :=
        congrArg (fun v => v*M.card) (Nat.sub_add_cancel hl).symm
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  have hprod := Finset.card_le_card hE.1
  rw [Finset.card_product] at hprod
  change E.card≤L.card*M.card at hprod
  change U.card≤(R.filter (fun v => z≤v)).card+(L.card*M.card-(S.erase N).card+1)
  omega


/-- Endpoint-sensitive reflection for strict slots, including deficient cuts.
The three exception graphs cost at most (3r-1); the asymmetric graph
cannot reach the last column. -/
theorem strict_ferrers {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hL : (beforeCut G (k+N) N).Nonempty)
    (hR : (afterCut G (k+2*N) N).Nonempty) :
    let l := (beforeCut G (k+N) N).card
    let m := (afterCut G (k+N) N).card
    let r := (afterCut G (k+2*N) N).card
    (S.erase N).card ≤ ferrersCount m r (l*m-(S.erase N).card+1) + r+(r-1) := by
  classical
  let c := k+2*N
  let M := afterCut G (k+N) N
  let R := afterCut G c N
  let F := cutSlots S c N
  let d := (beforeCut G (k+N) N).card*M.card-(S.erase N).card+1
  let C := F.filter (fun e => e.1=2*c-e.2)
  let D := F.filter (fun e => e.1=3*c-2*e.2 ∧ ∃ z'∈R,e.2<z')
  let A := F.filter (fun e => suffixRank M e.1≤suffixRank R e.2+d)
  have hF := cutSlots_bounds h c (by dsimp [c]; omega)
  have eF (e : Edge) (he : e∈F) : e.1∈M ∧ e.2∈R := by
    obtain ⟨ht,hz⟩ := Finset.mem_product.mp (hF.1 he)
    obtain ⟨htG,htlo,hthi⟩ := Finset.mem_filter.mp ht
    exact ⟨Finset.mem_filter.mpr ⟨htG,by dsimp [c] at *; omega,by dsimp [c] at *; omega⟩,hz⟩
  have hcover : F⊆(A∪C)∪D := by
    rintro ⟨t,z⟩ he
    by_cases hh : k<2*t-z
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨he,strictSuffixRank h hN hL he hh⟩))
    rcases predOvershoot h hN he (by omega) with he'|he'
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,he'⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,he'⟩)
  have hA : A.card≤ferrersCount M.card R.card d := by
    unfold ferrersCount
    apply Finset.card_le_card_of_injOn (fun e : Edge => (suffixRank M e.1,suffixRank R e.2))
    · intro e he
      obtain ⟨he',hr⟩ := Finset.mem_filter.mp he
      obtain ⟨ht,hz⟩ := eF e he'
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨suffixRank_mem ht,suffixRank_mem hz⟩,hr⟩
    · intro e he e' he' heq
      obtain ⟨ht,hz⟩ := eF e (Finset.mem_filter.mp he).1
      obtain ⟨ht',hz'⟩ := eF e' (Finset.mem_filter.mp he').1
      exact Prod.ext (suffixRank_injOn M ht ht' (congrArg Prod.fst heq))
        (suffixRank_injOn R hz hz' (congrArg Prod.snd heq))
  have hC : C.card≤R.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e he
      exact (eF e (Finset.mem_filter.mp he).1).2
    · intro e he e' he' heq
      have hh := (Finset.mem_filter.mp he).2
      have hh' := (Finset.mem_filter.mp he').2
      exact Prod.ext (by omega) heq
  have hD : D.card≤R.card-1 := by
    rw [← Finset.card_erase_of_mem (R.max'_mem hR)]
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨he',_,z',hz',hlt⟩ := Finset.mem_filter.mp he
      exact Finset.mem_erase.mpr ⟨by have := R.le_max' z' hz'; omega,(eF e he').2⟩
    · intro e he e' he' heq
      have hh := (Finset.mem_filter.mp he).2.1
      have hh' := (Finset.mem_filter.mp he').2.1
      exact Prod.ext (by omega) heq
  have hcap := Finset.card_le_card hcover
  have h₁ := Finset.card_union_le A C
  have h₂ := Finset.card_union_le (A∪C) D
  have heq := hF.2
  change F.card=(S.erase N).card at heq
  change (S.erase N).card≤ferrersCount M.card R.card d+R.card+(R.card-1)
  omega

/-- An actual aligned fourteen-label counterexample can only have strict
strip profile (3,5,3). The (2,7,2) profile has thirteen labels to place
but only ten legal second-cut slots. -/
theorem aligned_fourteen_residual {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=14) (hmem : N∈S)
    (hd : N∣k) (hbad : G.card≤13) :
    (beforeCut G (k+N) N).card=3 ∧ (afterCut G (k+N) N).card=5 ∧
      (afterCut G (k+2*N) N).card=3 := by
  classical
  rcases aligned_profile14_of_window h hN hS hmem hd hbad with ⟨hl,hm,hr⟩|hp
  · exfalso
    have hL := Finset.card_pos.mp (show 0<(beforeCut G (k+N) N).card by omega)
    have hR := Finset.card_pos.mp (show 0<(afterCut G (k+2*N) N).card by omega)
    have hcap := strict_ferrers h hN hL hR
    dsimp only at hcap
    rw [hl,hm,hr,Finset.card_erase_of_mem hmem,hS] at hcap
    have hc : ferrersCount 7 2 2 = 7 := by decide
    change 13≤ferrersCount 7 2 2+2+1 at hcap
    omega
  · exact hp

#print axioms cutSlots_bounds
#print axioms minLeft_successor
#print axioms predOvershoot
#print axioms strictSuffixRank
#print axioms strict_ferrers
#print axioms aligned_fourteen_residual

end Erdos650Twelve.Thirteen

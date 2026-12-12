import Saturation
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650Twelve.Thirteen

/-- For the least point t in the open middle third there is at most one
right point whose second-cut slot does not yield a predecessor strictly
in the open left third. The two possible exceptions are mutually exclusive. -/
def badRight (k N t : ℤ) : ℤ :=
  if 2*t≤2*k+3*N then 2*(k+2*N)-t else 2*t-(k+N)

theorem predecessor_of_good_right {S G : Finset ℤ} {k N t z : ℤ}
    (h : Window S G k N) (_hN : 0<N)
    (hF : FullCut S G (k+2*N) N)
    (ht : t∈afterCut G (k+N) N)
    (hmin : ∀ y∈afterCut G (k+N) N,t≤y)
    (hz : z∈afterCut G (k+2*N) N)
    (hgood : z≠badRight k N t) :
    2*t-z∈beforeCut G (k+N) N := by
  obtain ⟨htG,htlo,hthi⟩ := Finset.mem_filter.mp ht
  obtain ⟨hzG,hzlo,hzhi⟩ := Finset.mem_filter.mp hz
  rcases cell_classify h (c:=k+2*N) (by omega) hF
      (u:=k+2*N-t) (v:=z-(k+2*N))
      (by omega) (by omega) (by omega) (by omega)
      (by convert htG using 1; ring) (by convert hzG using 1; ring)
    with ⟨ha,haN,hd,hd'⟩|⟨he,hlarge⟩
  · have hae : k+2*N-t+(z-(k+2*N))=z-t := by ring
    rw [hae] at ha haN hd hd'
    rw [show k+2*N-(k+2*N-t)=t by ring] at hd
    have hp : 2*t-z∈G := h.multiples _ (Finset.mem_of_mem_erase ha) _ (by omega) (by omega)
      (by
        have hh := Int.dvd_sub hd (Int.dvd_refl (z-t))
        rwa [show t-(z-t)=2*t-z by ring] at hh)
    have hleft : 2*t-z<k+N := by
      by_contra! hn
      by_cases he : 2*t-z=k+N
      · apply hgood
        unfold badRight
        rw [if_neg (by omega)]
        omega
      · have hh : 2*t-z∈afterCut G (k+N) N :=
          Finset.mem_filter.mpr ⟨hp,by omega,by omega⟩
        have := hmin _ hh
        omega
    exact Finset.mem_filter.mpr ⟨hp,by omega,hleft⟩
  · exfalso
    apply hgood
    unfold badRight
    rw [if_pos (by omega)]
    omega

/-- Every middle point except possibly the symmetric slot at the first cut
reflects into the open right third, starting from the good-right predecessor. -/
theorem reflected_middle_subset {S G : Finset ℤ} {k N t z : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hE : FullCut S G (k+N) N)
    (hF : FullCut S G (k+2*N) N)
    (ht : t∈afterCut G (k+N) N)
    (hmin : ∀ y∈afterCut G (k+N) N,t≤y)
    (hz : z∈afterCut G (k+2*N) N)
    (hgood : z≠badRight k N t) :
    ((afterCut G (k+N) N).erase (2*(k+N)-(2*t-z))).image
      (fun y => 2*y-(2*t-z)) ⊆ afterCut G (k+2*N) N := by
  let w := 2*t-z
  have hw := predecessor_of_good_right h hN hF ht hmin hz hgood
  change w∈beforeCut G (k+N) N at hw
  obtain ⟨hwG,hwlo,hwhi⟩ := Finset.mem_filter.mp hw
  obtain ⟨_,hzlo,_⟩ := Finset.mem_filter.mp hz
  intro r hr
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hr
  obtain ⟨hne,hym⟩ := Finset.mem_erase.mp hy
  obtain ⟨hyG,hylo,hyhi⟩ := Finset.mem_filter.mp hym
  have htmin := hmin y hym
  rcases cell_classify h (c:=k+N) (by omega) hE
      (u:=k+N-w) (v:=y-(k+N))
      (by omega) (by omega) (by omega) (by omega)
      (by convert hwG using 1; ring) (by convert hyG using 1; ring)
    with ⟨ha,haN,hd,hd'⟩|⟨he',_⟩
  · have hae : k+N-w+(y-(k+N))=y-w := by ring
    rw [hae] at ha haN hd hd'
    rw [show k+N+(y-(k+N))=y by ring] at hd'
    have hrG := h.multiples _ (Finset.mem_of_mem_erase ha) (2*y-w)
      (by dsimp [w]; omega) (by omega)
      (by
        have hh := Int.dvd_add hd' (Int.dvd_refl (y-w))
        rwa [show y+(y-w)=2*y-w by ring] at hh)
    rw [← he] at *
    change 2*y-w∈afterCut G (k+2*N) N
    exact Finset.mem_filter.mpr ⟨hrG,by dsimp [w]; omega,by omega⟩
  · exfalso
    apply hne
    dsimp [w] at he'
    omega

/-- For each good right point, all but at most one middle point inject into
the right. In the equality case the good point must be the minimum right
point, so two distinct good points cannot coexist. -/
theorem good_right_capacity {S G : Finset ℤ} {k N t z : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hE : FullCut S G (k+N) N)
    (hF : FullCut S G (k+2*N) N)
    (ht : t∈afterCut G (k+N) N)
    (hmin : ∀ y∈afterCut G (k+N) N,t≤y)
    (hz : z∈afterCut G (k+2*N) N)
    (hgood : z≠badRight k N t) :
    (afterCut G (k+N) N).card≤(afterCut G (k+2*N) N).card+1 ∧
    ((afterCut G (k+N) N).card=(afterCut G (k+2*N) N).card+1 →
      ∀ y∈afterCut G (k+2*N) N,z≤y) := by
  classical
  let M := afterCut G (k+N) N
  let R := afterCut G (k+2*N) N
  let w := 2*t-z
  let Q := M.erase (2*(k+N)-w)
  let f (y : ℤ) := 2*y-w
  have hsub : Q.image f ⊆ R := reflected_middle_subset h hN hE hF ht hmin hz hgood
  have hcard := Finset.card_le_card hsub
  have hi : Function.Injective f := by
    intro i j he
    dsimp [f] at he
    omega
  rw [Finset.card_image_of_injective _ hi] at hcard
  have hQ : M.card≤Q.card+1 := by
    by_cases he : 2*(k+N)-w∈M
    · exact (Finset.card_erase_add_one he).ge
    · have hh : Q=M := Finset.erase_eq_of_notMem he
      rw [hh]; omega
  refine ⟨by change M.card≤R.card+1; omega,?_⟩
  intro he y hy
  change M.card=R.card+1 at he
  have hfull : Q.image f=R := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hi]
    omega)
  change y∈R at hy
  rw [← hfull] at hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have hh := hmin v (Finset.mem_of_mem_erase hv)
  dsimp [f,w]
  omega

theorem two_full_capacity {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hE : FullCut S G (k+N) N)
    (hF : FullCut S G (k+2*N) N)
    (hM : (afterCut G (k+N) N).Nonempty)
    (hR : 2≤(afterCut G (k+2*N) N).card) :
    (afterCut G (k+N) N).card≤(afterCut G (k+2*N) N).card+1 ∧
    (3≤(afterCut G (k+2*N) N).card →
      (afterCut G (k+N) N).card≤(afterCut G (k+2*N) N).card) := by
  classical
  let M := afterCut G (k+N) N
  let R := afterCut G (k+2*N) N
  let t := M.min' hM
  have ht : t∈M := Finset.min'_mem _ _
  have hmin : ∀ y∈M,t≤y := fun y hy => Finset.min'_le _ _ hy
  let Q := R.erase (badRight k N t)
  have hQ : R.card≤Q.card+1 := by
    by_cases he : badRight k N t∈R
    · exact (Finset.card_erase_add_one he).ge
    · have hh : Q=R := Finset.erase_eq_of_notMem he
      rw [hh]; omega
  have hQn : Q.Nonempty := Finset.card_pos.mp (by change 2≤R.card at hR; omega)
  obtain ⟨z,hz⟩ := hQn
  have hz' := Finset.mem_erase.mp hz
  have hcap := good_right_capacity h hN hE hF ht hmin hz'.2 hz'.1
  refine ⟨hcap.1,?_⟩
  intro hr
  by_contra! hn
  have he : M.card=R.card+1 := by
    change R.card<M.card at hn
    have hh := hcap.1
    change M.card≤R.card+1 at hh
    omega
  have hsmall : Q.card≤1 := Finset.card_le_one.mpr (by
    intro x hx y hy
    obtain ⟨hxn,hxR⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyn,hyR⟩ := Finset.mem_erase.mp hy
    have hxy := (good_right_capacity h hN hE hF ht hmin hxR hxn).2 he y hyR
    have hyx := (good_right_capacity h hN hE hF ht hmin hyR hyn).2 he x hxR
    omega)
  change 3≤R.card at hr
  omega

#print axioms predecessor_of_good_right
#print axioms reflected_middle_subset
#print axioms good_right_capacity
#print axioms two_full_capacity

end Erdos650Twelve.Thirteen

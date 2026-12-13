import F3Nine

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Three.ProjectionCounterexample

def scale : ℕ := 49004
def origin : ℕ :=
  106032386675329929738336040852730773977507993345265620828488720339148729517363984363206319023635113724415998708992393118624236012722441

-- Each row contains a label and the offset of its first multiple.
def rows : Finset (ℕ × ℕ) :=
  {(42450,19809), (42451,19808), (42452,19807), (42453,19806),
   (42486,19737), (42487,19736), (42488,19735), (42489,19734),
   (42522,19665), (42523,19664), (42524,19663),
   (45690,19809), (45691,19808), (45692,19807), (45693,19806),
   (45726,19737), (45727,19736), (45728,19735), (45729,19734),
   (45762,19665), (45763,19664), (45764,19663),
   (48930,19809), (48931,19808), (48932,19807), (48933,19806),
   (48966,19737), (48967,19736), (48968,19735), (48969,19734),
   (49002,19665), (49003,19664), (49004,19663)}

def labels : Finset ℕ := rows.image Prod.fst

def marks : Finset ℕ :=
  {19663,19664,19665,19734,19735,19736,19737,19806,19807,19808,19809,
   62187,62223,62259,65427,65463,65499,68667,68703,68739,
   104709,104710,104711,104712,111189,111190,111191,111192,
   117669,117670,117671,117672}

theorem labels_card : labels.card = 33 := by decide +kernel
theorem marks_card : marks.card = 32 := by decide +kernel

theorem row_check : ∀ p ∈ rows,
    0 < p.1 ∧ p.1 ≤ scale ∧ 0 < p.2 ∧ p.2 ≤ p.1 ∧
    p.1 ∣ origin + p.2 ∧ p.2 + 2*p.1 < 3*scale ∧
    3*scale ≤ p.2 + 3*p.1 ∧
    p.2 ∈ marks ∧ p.2+p.1 ∈ marks ∧ p.2+2*p.1 ∈ marks := by
  decide +kernel

/-- A checked first multiple and two endpoint inequalities exhaust all
multiples in the open window. No enumeration up to the origin is needed. -/
theorem exhaust_three {a d x N y : ℕ}
    (ha : 0<a) (hd : d≤a) (hfirst : a ∣ x+d)
    (hnext : 3*N≤d+3*a) (hlo : x<y) (hhi : y<x+3*N)
    (hy : a∣y) :
    y-x=d ∨ y-x=d+a ∨ y-x=d+2*a := by
  have hle : x+d≤y := by
    by_contra! hh
    have hsub : a∣(x+d)-y := Nat.dvd_sub hfirst hy
    have hpos : 0<(x+d)-y := by omega
    have hbound := Nat.le_of_dvd hpos hsub
    omega
  obtain ⟨t, ht⟩ := Nat.dvd_sub hy hfirst
  have he : y=x+d+a*t := by omega
  have ht3 : t<3 := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_left a hh
    rw [Nat.mul_comm a 3] at hmul
    omega
  rw [Nat.mul_comm a t] at he
  have hc : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases hc with rfl | rfl | rfl <;> omega

theorem labels_subset : labels ⊆ Finset.Icc 1 scale := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hpos,hN,_⟩ := row_check p hp
  exact Finset.mem_Icc.mpr ⟨by omega,hN⟩

theorem cover_offsets {a y : ℕ} (ha : a∈labels)
    (hlo : origin<y) (hhi : y<origin+3*scale) (hy : a∣y) :
    y-origin∈marks := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ha,_,_,hd,hfirst,_,hnext,h0,h1,h2⟩ := row_check p hp
  rcases exhaust_three ha hd hfirst hnext hlo hhi hy with he|he|he
  · rw [he]; exact h0
  · rw [he]; exact h1
  · rw [he]; exact h2

/-- Exact upper bound on the canonical real-endpoint matching predicate. -/
theorem good33_le32 {r : ℕ} (h : Good 33 r) : r≤32 := by
  classical
  have hx : (1 : ℝ)≤(origin : ℝ) := by
    exact_mod_cast (show 1≤origin by decide +kernel)
  obtain ⟨a,b,_,hb,hm,hi,hdiv⟩ :=
    h scale labels labels_subset labels_card (origin : ℝ) hx
  have hlo (i : Fin r) : origin<b i := by
    exact_mod_cast (hi i).1
  have hhi (i : Fin r) : b i<origin+3*scale := by
    exact_mod_cast (hi i).2
  let f : Fin r → (marks : Set ℕ) := fun i =>
    ⟨b i-origin, cover_offsets (hm i) (hlo i) (hhi i) (hdiv i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : b i-origin=b j-origin := congrArg Subtype.val hij
    have hi' := hlo i
    have hj' := hlo j
    exact hb (by omega)
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin, Fintype.card_coe, marks_card] using hcard

theorem f3_33_le_32 : f3 33≤32 := by
  unfold f3
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro N A hA hm x hx
    refine ⟨Fin.elim0,Fin.elim0,?_,?_,?_,?_,?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  · intro r hr
    exact good33_le32 hr

theorem not_good33 : ¬ Good 33 33 := by
  intro h
  have := good33_le32 h
  omega

#print axioms labels_card
#print axioms marks_card
#print axioms row_check
#print axioms exhaust_three
#print axioms labels_subset
#print axioms cover_offsets
#print axioms good33_le32
#print axioms f3_33_le_32
#print axioms not_good33

end Erdos650Three.ProjectionCounterexample

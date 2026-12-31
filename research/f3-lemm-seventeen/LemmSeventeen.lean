import F3Nine

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Three.LemmCounterexample

/-- Lemm's seven-point sums-differences pattern, compressed in its square
and lifted to a strict open interval by compatible congruences. -/
def scale : ℕ := 1811
def origin : ℕ := 10560216278952803440879138996347219778358565593624

def rows : Finset (ℕ × ℕ) :=
  {(1361,1350), (1376,1320), (1451,1350), (1466,1350), (1481,1320), (1496,1320), (1556,1140), (1571,1140), (1586,1110), (1601,1110), (1616,1080), (1676,1140), (1691,1110), (1706,1110), (1721,1080), (1796,900), (1811,900)}

def labels : Finset ℕ := rows.image Prod.fst

def marks : Finset ℕ :=
  {900, 1080, 1110, 1140, 1320, 1350, 2696, 2711, 2801, 2816, 4072, 4252, 4282, 4312, 4492, 4522}

theorem labels_card : labels.card = 17 := by decide +kernel
theorem marks_card : marks.card = 16 := by decide +kernel

theorem row_check : ∀ p ∈ rows,
    0 < p.1 ∧ p.1 ≤ scale ∧ 0 < p.2 ∧ p.2 ≤ p.1 ∧
    p.1 ∣ origin + p.2 ∧ p.2 + 2*p.1 < 3*scale ∧
    3*scale ≤ p.2 + 3*p.1 ∧
    p.2 ∈ marks ∧ p.2+p.1 ∈ marks ∧ p.2+2*p.1 ∈ marks := by
  decide +kernel

/-- A checked first multiple and two endpoint inequalities exhaust all
multiples in the open window. No enumeration up to the origin is needed. -/
theorem exhaust_three {a d x N y : ℕ}
    (_ha : 0<a) (hd : d≤a) (hfirst : a ∣ x+d)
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

/-- Keep origin and the finite target opaque during elaboration. -/
private theorem good_le_of_offset_cover {m N X : ℕ} {A G : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hm : A.card = m) (hX : 1 ≤ X)
    (cover : ∀ a ∈ A, ∀ b : ℕ, X < b → b < X+3*N → a∣b → b-X∈G)
    {r : ℕ} (h : Good m r) : r ≤ G.card := by
  classical
  have hx : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  obtain ⟨a,b,_,hb,ha,hw,hd⟩ := h N A hA hm (X : ℝ) hx
  have hlo (i : Fin r) : X < b i := by exact_mod_cast (hw i).1
  have hhi (i : Fin r) : b i < X+3*N := by exact_mod_cast (hw i).2
  let f : Fin r → G := fun i => ⟨b i-X,cover (a i) (ha i) (b i) (hlo i) (hhi i) (hd i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : (f i).val = (f j).val := congrArg Subtype.val hij
    change b i-X = b j-X at he
    have hi' := hlo i
    have hj' := hlo j
    exact hb (by omega)
  have hcard := Fintype.card_le_of_injective f hf
  simpa using hcard

theorem good17_le16 {r : ℕ} (h : Good 17 r) : r≤16 := by
  have hX : 1 ≤ origin := by decide +kernel
  have hc := good_le_of_offset_cover labels_subset labels_card hX
    (G := marks) (fun _ ha _ hlo hhi hd => cover_offsets ha hlo hhi hd) h
  rw [marks_card] at hc
  exact hc

theorem f3_17_le_16 : f3 17≤16 := by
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
    exact good17_le16 hr

theorem not_good17 : ¬ Good 17 17 := by
  intro h
  have := good17_le16 h
  omega

#print axioms labels_card
#print axioms marks_card
#print axioms row_check
#print axioms exhaust_three
#print axioms labels_subset
#print axioms cover_offsets
#print axioms good17_le16
#print axioms f3_17_le_16
#print axioms not_good17

end Erdos650Three.LemmCounterexample

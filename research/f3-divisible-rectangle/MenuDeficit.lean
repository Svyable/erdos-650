import Regular
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650Twelve.MenuDeficit

def divMarks (B : Finset ℤ) (a : ℤ) : Finset ℤ :=
  B.filter fun z => a ∣ z

private theorem floorData (c a : ℤ) (ha : 0 < a) :
    a ∣ c-c%a ∧ c-c%a ≤ c ∧ c < c-c%a+a := by
  have h₀ := Int.emod_nonneg c (by omega : a ≠ 0)
  have h₁ := Int.emod_lt_of_pos c ha
  refine ⟨?_, by omega, by omega⟩
  exact ⟨c/a, by have h := Int.emod_add_mul_ediv c a; omega⟩

/-- At most t multiples can lie in a half-open band of width at most t*a.
No bound on the absolute positions is used. -/
theorem halfopen_upper (B : Finset ℤ) (c N a : ℤ) (t : ℕ)
    (ha : 0 < a) (hN : N ≤ (t : ℤ)*a)
    (hB : ∀ z∈B, c-N < z ∧ z ≤ c ∧ a ∣ z) :
    B.card ≤ t := by
  classical
  let w := c-c%a
  obtain ⟨hw, hwle, hwgt⟩ := floorData c a ha
  change a ∣ w at hw
  change w ≤ c at hwle
  change c < w+a at hwgt
  let A := (Finset.range t).image (fun i : ℕ => w-(i:ℤ)*a)
  have hsub : B ⊆ A := by
    intro z hz
    obtain ⟨hzlo,hzhi,hzd⟩ := hB z hz
    obtain ⟨j,hj⟩ := Int.dvd_sub hw hzd
    have hj0 : 0 ≤ j := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) ha.le
      rw [mul_neg_one] at hm
      omega
    have hjt : j < (t:ℤ) := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_left hh ha.le
      rw [mul_comm a (t:ℤ)] at hm
      omega
    have hjcast := Int.toNat_of_nonneg hj0
    have hjrange : j.toNat ∈ Finset.range t := by
      apply Finset.mem_range.mpr
      exact_mod_cast (show (j.toNat:ℤ) < (t:ℤ) by omega)
    apply Finset.mem_image.mpr
    refine ⟨j.toNat,hjrange,?_⟩
    rw [hjcast, mul_comm j a]
    omega
  calc
    B.card ≤ A.card := Finset.card_le_card hsub
    _ ≤ (Finset.range t).card := Finset.card_image_le
    _ = t := Finset.card_range t

/-- A complete actual band contains t distinct a-multiples whenever
t*a <= its width. The open left endpoint is respected by the last
multiple construction. -/
theorem band_lower {S G : Finset ℤ} {k N a c : ℤ}
    (h : Window S G k N) (ha : a∈S)
    (hc : c=k+N ∨ c=k+2*N) (t : ℕ) (ht : (t:ℤ)*a ≤ N) :
    t ≤ (divMarks (G.filter fun z => c-N<z ∧ z≤c) a).card := by
  classical
  have hap := (h.labels a ha).1
  have hN := (h.labels a ha).2
  let w := c-c%a
  obtain ⟨hw,hwle,hwgt⟩ := floorData c a hap
  change a ∣ w at hw
  change w ≤ c at hwle
  change c < w+a at hwgt
  have hcard : (Finset.range t).card ≤
      (divMarks (G.filter fun z => c-N<z ∧ z≤c) a).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => w-(i:ℤ)*a)
    · intro i hi
      have hit : i<t := Finset.mem_range.mp hi
      have hic : (i:ℤ)+1 ≤ (t:ℤ) := by exact_mod_cast (show i+1≤t by omega)
      have hm := mul_le_mul_of_nonneg_right hic hap.le
      rw [add_mul,one_mul] at hm
      have hmul0 : 0 ≤ (i:ℤ)*a := mul_nonneg (by positivity) hap.le
      have hlow : c-N < w-(i:ℤ)*a := by omega
      have hhigh : w-(i:ℤ)*a ≤ c := by omega
      have hd : a ∣ w-(i:ℤ)*a :=
        Int.dvd_sub hw (Int.dvd_mul_left _ _)
      have hg := h.multiples a ha (w-(i:ℤ)*a)
        (by rcases hc with hc|hc <;> omega)
        (by rcases hc with hc|hc <;> omega) hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hg,hlow,hhigh⟩,hd⟩
    · intro i _ j _ he
      change w-(i:ℤ)*a = w-(j:ℤ)*a at he
      have he' : (i:ℤ) = (j:ℤ) := by
        rcases lt_trichotomy (i:ℤ) (j:ℤ) with hh|hh|hh
        · have hm := mul_lt_mul_of_pos_right hh hap
          omega
        · exact hh
        · have hm := mul_lt_mul_of_pos_right hh hap
          omega
      exact_mod_cast he'
  simpa only [Finset.card_range] using hcard

theorem left_lower {S G : Finset ℤ} {k N a : ℤ}
    (h : Window S G k N) (ha : a∈S) (t : ℕ) (ht : (t:ℤ)*a≤N) :
    t ≤ (divMarks (Lcut G k N) a).card := by
  have hb := band_lower h ha (c:=k+N) (Or.inl rfl) t ht
  have he : G.filter (fun z => k+N-N<z ∧ z≤k+N) = Lcut G k N := by
    ext z
    simp only [Finset.mem_filter,Lcut]
    constructor
    · rintro ⟨hz,_,hh⟩
      exact ⟨hz,hh⟩
    · rintro ⟨hz,hh⟩
      exact ⟨hz,by have := (h.interior z hz).1; omega,hh⟩
  rwa [he] at hb

theorem middle_lower {S G : Finset ℤ} {k N a : ℤ}
    (h : Window S G k N) (ha : a∈S) (t : ℕ) (ht : (t:ℤ)*a≤N) :
    t ≤ (divMarks (Mcut G k N) a).card := by
  have hb := band_lower h ha (c:=k+2*N) (Or.inr rfl) t ht
  have he : G.filter (fun z => k+2*N-N<z ∧ z≤k+2*N) = Mcut G k N := by
    ext z
    simp only [Finset.mem_filter,Mcut]
    exact and_congr_right fun _ => by omega
  rwa [he] at hb

/-- Strict right endpoint: this direction deliberately needs t*a < N. -/
theorem right_lower {S G : Finset ℤ} {k N a : ℤ}
    (h : Window S G k N) (ha : a∈S) (t : ℕ) (ht : (t:ℤ)*a<N) :
    t ≤ (divMarks (Rcut G k N) a).card := by
  classical
  have hap := (h.labels a ha).1
  have hN := (h.labels a ha).2
  let c := k+2*N
  let w := c-c%a
  obtain ⟨hw,hwle,hwgt⟩ := floorData c a hap
  change a ∣ w at hw
  change w ≤ c at hwle
  change c < w+a at hwgt
  have hcard : (Finset.range t).card ≤ (divMarks (Rcut G k N) a).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => w+((i:ℤ)+1)*a)
    · intro i hi
      have hit : i<t := Finset.mem_range.mp hi
      have hic : (i:ℤ)+1 ≤ (t:ℤ) := by exact_mod_cast (show i+1≤t by omega)
      have hm := mul_le_mul_of_nonneg_right hic hap.le
      have hmul0 : 0 ≤ (i:ℤ)*a := mul_nonneg (by positivity) hap.le
      have hlow : c < w+((i:ℤ)+1)*a := by rw [add_mul,one_mul]; omega
      have hhigh : w+((i:ℤ)+1)*a < k+3*N := by dsimp [c] at *; omega
      have hd : a ∣ w+((i:ℤ)+1)*a := Int.dvd_add hw (Int.dvd_mul_left _ _)
      have hg := h.multiples a ha _ (by dsimp [c] at *; omega) hhigh hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hg,hlow⟩,hd⟩
    · intro i _ j _ he
      change w+((i:ℤ)+1)*a = w+((j:ℤ)+1)*a at he
      have he' : (i:ℤ) = (j:ℤ) := by
        rcases lt_trichotomy (i:ℤ) (j:ℤ) with hh|hh|hh
        · have hm := mul_lt_mul_of_pos_right (show (i:ℤ)+1 < (j:ℤ)+1 by omega) hap
          omega
        · exact hh
        · have hm := mul_lt_mul_of_pos_right (show (j:ℤ)+1 < (i:ℤ)+1 by omega) hap
          omega
      exact_mod_cast he'
  simpa only [Finset.card_range] using hcard

/-- Charge the entire divisible subrectangle, not isolated collisions.
Every occupied cell in it has an a-divisible label. Inject those labels
into the same left band's a-multiples. Equality forces every cell outside
the divisible subrectangle to be occupied. -/
theorem cut_rectangle {S G L R : Finset ℤ} {k N a c : ℤ}
    (h : Window S G k N) (ha : a∈S)
    (hc : c=k+N ∨ c=k+2*N)
    (hL : ∀ z∈G, c-N<z → z≤c → z∈L)
    (hsub : cutEdges S G c ⊆ L ×ˢ R) :
    let E := cutEdges S G c
    let U := divMarks L a
    let V := divMarks R a
    E.card+U.card*V.card≤L.card*R.card+U.card ∧
      (E.card+U.card*V.card=L.card*R.card+U.card →
        E ∪ (U ×ˢ V)=L ×ˢ R) := by
  classical
  let E := cutEdges S G c
  let U := divMarks L a
  let V := divMarks R a
  let C := U ×ˢ V
  have hap := (h.labels a ha).1
  let w := c-c%a
  obtain ⟨hw,hwle,hwgt⟩ := floorData c a hap
  change a ∣ w at hw
  change w ≤ c at hwle
  change c < w+a at hwgt
  have hI : (E∩C).card≤U.card := by
    apply Finset.card_le_card_of_injOn (fun e : Edge => w+a-(e.2-e.1))
    · rintro ⟨x,y⟩ he
      obtain ⟨he,hc'⟩ := Finset.mem_inter.mp he
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hc'
      have hdx := (Finset.mem_filter.mp hx).2
      have hdy := (Finset.mem_filter.mp hy).2
      obtain ⟨_,_,hxc,hcy,hs,_⟩ := mem_cutEdges.mp he
      have hg := h.labels _ hs
      have hd := Int.dvd_sub hdy hdx
      have hge := Int.le_of_dvd (show 0<y-x by omega) hd
      have hnew : a ∣ w+a-(y-x) := Int.dvd_sub (Int.dvd_add hw (dvd_refl _)) hd
      have hlo : c-N<w+a-(y-x) := by omega
      have hhi : w+a-(y-x)≤c := by omega
      have hm := h.multiples a ha _ (by rcases hc with hc|hc <;> omega)
        (by rcases hc with hc|hc <;> omega) hnew
      exact Finset.mem_filter.mpr ⟨hL _ hm hlo hhi,hnew⟩
    · intro e he f hf heq
      apply cut_gap_inj (fun b hb => (h.labels b hb).1)
        (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp hf).1
      change w+a-(e.2-e.1)=w+a-(f.2-f.1) at heq
      omega
  have hcover : E∪C⊆L×ˢR := by
    apply Finset.union_subset hsub
    intro e he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp he
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hy).1⟩
  have hcard := Finset.card_le_card hcover
  have hsum := Finset.card_union_add_card_inter E C
  rw [Finset.card_product] at hcard
  have hC : C.card=U.card*V.card := Finset.card_product U V
  change E.card+U.card*V.card≤L.card*R.card+U.card ∧
    (E.card+U.card*V.card=L.card*R.card+U.card → E∪C=L×ˢR)
  refine ⟨by omega,?_⟩
  intro he
  apply Finset.eq_of_subset_of_card_le hcover
  rw [Finset.card_product]
  omega

theorem left_rectangle {S G : Finset ℤ} {k N a : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hreg : ∀ b∈S, b<N ∨ ¬ N∣k) (ha : a∈S) :
    let E := cutEdges S G (k+N)
    let L := Lcut G k N
    let M := Mcut G k N
    let U := divMarks L a
    let V := divMarks M a
    E.card+U.card*V.card≤L.card*M.card+U.card ∧
      (E.card+U.card*V.card=L.card*M.card+U.card → E∪(U×ˢV)=L×ˢM) :=
  cut_rectangle h ha (Or.inl rfl)
    (fun z hz _ hh => Finset.mem_filter.mpr ⟨hz,hh⟩)
    (actual_geometry h hN hreg).left_sub

theorem right_rectangle {S G : Finset ℤ} {k N a : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hreg : ∀ b∈S, b<N ∨ ¬ N∣k) (ha : a∈S) :
    let F := cutEdges S G (k+2*N)
    let M := Mcut G k N
    let R := Rcut G k N
    let U := divMarks M a
    let V := divMarks R a
    F.card+U.card*V.card≤M.card*R.card+U.card ∧
      (F.card+U.card*V.card=M.card*R.card+U.card → F∪(U×ˢV)=M×ˢR) :=
  cut_rectangle h ha (Or.inr rfl)
    (fun z hz hlo hhi => Finset.mem_filter.mpr ⟨hz,by omega,hhi⟩)
    (actual_geometry h hN hreg).right_sub

/-- Uniform two-cut budget: a menu with t+1 middle marks forces
at least t^2 missing cells on the first cut and (t+1)(t-1) on the second. -/
theorem middle_menu_budget {S G : Finset ℤ} {k N a : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hreg : ∀ b∈S, b<N ∨ ¬ N∣k) (ha : a∈S)
    (t : ℕ) (htpos : 0<t) (ht : t+1≤(divMarks (Mcut G k N) a).card) :
    S.card+t*t≤(Lcut G k N).card*(Mcut G k N).card ∧
    S.card+(t+1)*(t-1)≤(Mcut G k N).card*(Rcut G k N).card := by
  classical
  let L := Lcut G k N
  let M := Mcut G k N
  let R := Rcut G k N
  let x := (divMarks L a).card
  let y := (divMarks M a).card
  let z := (divMarks R a).card
  change t+1≤y at ht
  have hap := (h.labels a ha).1
  have hspan : (t:ℤ)*a<N := by
    by_contra! hn
    have hb := halfopen_upper (divMarks M a) (k+2*N) N a t hap hn (by
      intro b hb
      obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hb
      obtain ⟨_,hlo,hhi⟩ := Finset.mem_filter.mp hb
      exact ⟨by omega,hhi,hd⟩)
    change y≤t at hb
    omega
  have hx : t≤x := left_lower h ha t hspan.le
  have hz : t≤z := right_lower h ha t hspan
  have hcapL := (left_rectangle h hN hreg ha).1
  have hcapR := (right_rectangle h hN hreg ha).1
  rw [cut_card h hN hreg _ (Or.inl rfl)] at hcapL
  rw [cut_card h hN hreg _ (Or.inr rfl)] at hcapR
  change S.card+x*y≤L.card*M.card+x at hcapL
  change S.card+y*z≤M.card*R.card+y at hcapR
  have hmL := Nat.mul_le_mul_left x ht
  rw [Nat.mul_add,Nat.mul_one] at hmL
  have hmL' := Nat.mul_le_mul_right t hx
  have hmR := Nat.mul_le_mul_left y hz
  have hts : t-1+1=t := Nat.sub_add_cancel htpos
  have heR : y*(t-1)+y=y*t := by
    calc
      y*(t-1)+y = y*(t-1)+y*1 := by rw [Nat.mul_one]
      _ = y*t := by rw [←Nat.mul_add,hts]
  have hmR' := Nat.mul_le_mul_right (t-1) ht
  change S.card+t*t≤L.card*M.card ∧ S.card+(t+1)*(t-1)≤M.card*R.card
  omega

/-- Applies to regular AND aligned fourteen-label windows. Erasing N
removes the exceptional endpoint label but retains every mark in G.
No four-middle-term menu is possible in a thirteen-mark obstruction. -/
theorem fourteen_no_four_middle {S G : Finset ℤ} {k N a : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=14)
    (hG : G.card≤13) (ha : a∈S) :
    (divMarks (Mcut G k N) a).card≤3 := by
  classical
  by_contra! hn
  have hap := (h.labels a ha).1
  have hspan : 3*a<N := by
    by_contra! hh
    have hc := halfopen_upper (divMarks (Mcut G k N) a)
      (k+2*N) N a 3 hap (by exact hh) (by
        intro b hb
        obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hb
        obtain ⟨_,hlo,hhi⟩ := Finset.mem_filter.mp hb
        exact ⟨by omega,hhi,hd⟩)
    omega
  let T := S.erase N
  have hT : Window T G k N :=
    ⟨fun b hb => h.labels b (Finset.mem_of_mem_erase hb), h.interior,
      fun b hb => h.multiples b (Finset.mem_of_mem_erase hb)⟩
  have hreg : ∀ b∈T,b<N ∨ ¬ N∣k := by
    intro b hb
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hb
    exact Or.inl (by have := (h.labels b hs).2; omega)
  have haT : a∈T := Finset.mem_erase.mpr ⟨by omega,ha⟩
  have hTcard : 13≤T.card := by
    by_cases hmem : N∈S
    · simp [T,Finset.card_erase_of_mem hmem,hS]
    · simp [T,Finset.erase_eq_of_notMem hmem,hS]
  obtain ⟨h₁,h₂⟩ := middle_menu_budget hT hN hreg haT 3 (by decide) (by omega)
  have hs := (cut_partition G k N hN).2
  let l := (Lcut G k N).card
  let m := (Mcut G k N).card
  let r := (Rcut G k N).card
  change l+m+r=G.card at hs
  change T.card+3*3≤l*m at h₁
  change T.card+(3+1)*(3-1)≤m*r at h₂
  have hm : m≤13 := by omega
  interval_cases m <;> omega

/-- Saturating a four-cell deficit forces a smaller label, which then
costs six missing cells. This kills every three-middle menu at a tight
first cut with at least three left marks. -/
theorem tight_left_no_three_middle {S G : Finset ℤ} {k N a : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hreg : ∀ b∈S,b<N ∨ ¬ N∣k) (ha : a∈S)
    (hleft : (Lcut G k N).card*(Mcut G k N).card≤S.card+4)
    (hL : 3≤(Lcut G k N).card) :
    (divMarks (Mcut G k N) a).card≤2 := by
  classical
  let L := Lcut G k N
  let M := Mcut G k N
  let E := cutEdges S G (k+N)
  let U := divMarks L a
  let V := divMarks M a
  change L.card*M.card≤S.card+4 at hleft
  change 3≤L.card at hL
  change V.card≤2
  by_contra! hn
  have hap := (h.labels a ha).1
  have hspan : 2*a<N := by
    by_contra! hh
    have hc := halfopen_upper V (k+2*N) N a 2 hap (by exact hh) (by
      intro b hb
      obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hb
      obtain ⟨_,hlo,hhi⟩ := Finset.mem_filter.mp hb
      exact ⟨by omega,hhi,hd⟩)
    omega
  have hU : 2≤U.card := left_lower h ha 2 (by omega)
  have hE : E.card=S.card := cut_card h hN hreg _ (Or.inl rfl)
  have hcap := left_rectangle h hN hreg ha
  change E.card+U.card*V.card≤L.card*M.card+U.card ∧
      (E.card+U.card*V.card=L.card*M.card+U.card → E∪(U×ˢV)=L×ˢM) at hcap
  have hmul := Nat.mul_le_mul_left U.card (show 3≤V.card by omega)
  have hU2 : U.card=2 := by omega
  have hV3 : V.card=3 := by rw [hU2] at hcap; omega
  have hsmall : N<3*a := by
    by_contra! hh
    have hh' := left_lower h ha 3 (by exact hh)
    change 3≤U.card at hh'
    omega
  have heq : E.card+U.card*V.card=L.card*M.card+U.card := by
    rw [hU2,hV3]
    have hh := hcap.1
    rw [hU2,hV3] at hh
    omega
  have hfull := hcap.2 heq
  obtain ⟨w,hwL,hwU⟩ : ∃ w∈L,w∉U := by
    by_contra! hh
    have hc := Finset.card_le_card (show L⊆U from hh)
    omega
  have hVn : V.Nonempty := Finset.card_pos.mp (by omega)
  let p := V.min' hVn
  let q := V.max' hVn
  have hp : p∈V := Finset.min'_mem _ _
  have hq : q∈V := Finset.max'_mem _ _
  have hgap : 2*a≤q-p := by
    by_contra! hh
    have hb := halfopen_upper V q (2*a) a 2 hap (by omega) (by
      intro z hz
      have hlo : p≤z := Finset.min'_le _ _ hz
      have hhi : z≤q := Finset.le_max' _ _ hz
      exact ⟨by omega,hhi,(Finset.mem_filter.mp hz).2⟩)
    omega
  have edge (z : ℤ) (hz : z∈V) : (w,z)∈E := by
    have hm : (w,z)∈E∪(U×ˢV) := by
      rw [hfull]
      exact Finset.mem_product.mpr ⟨hwL,(Finset.mem_filter.mp hz).1⟩
    rcases Finset.mem_union.mp hm with he|he
    · exact he
    · exact False.elim (hwU (Finset.mem_product.mp he).1)
  have hb : p-w∈S := (mem_cutEdges.mp (edge p hp)).2.2.2.2.1
  have hd : q-w∈S := (mem_cutEdges.mp (edge q hq)).2.2.2.2.1
  have hbound := (h.labels _ hd).2
  have hnew : 3*(p-w)<N := by omega
  have hX := left_lower h hb 3 (by omega)
  have hY := middle_lower h hb 3 (by omega)
  have hcap' := (left_rectangle h hN hreg hb).1
  rw [cut_card h hN hreg _ (Or.inl rfl)] at hcap'
  let X := (divMarks L (p-w)).card
  let Y := (divMarks M (p-w)).card
  change 3≤X at hX
  change 3≤Y at hY
  change S.card+X*Y≤L.card*M.card+X at hcap'
  have hm := Nat.mul_le_mul_left X hY
  omega

#print axioms halfopen_upper
#print axioms band_lower
#print axioms left_lower
#print axioms middle_lower
#print axioms right_lower
#print axioms cut_rectangle
#print axioms left_rectangle
#print axioms right_rectangle
#print axioms middle_menu_budget
#print axioms fourteen_no_four_middle
#print axioms tight_left_no_three_middle

end Erdos650Twelve.MenuDeficit

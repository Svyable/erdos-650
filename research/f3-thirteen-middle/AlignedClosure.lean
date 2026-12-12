import RowKinds

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Erdos650Middle
open Finset Erdos650Twelve

/-- Exact classification of a strictly short label whose middle mark
is preserved. A short label must divide one of the two cuts. -/
theorem short_shape {a c N : ℤ} (ha : 0<a ∧ 2*a<N)
    (hm : (pairAt c N a).2=(pairAt (c+N) N a).1) :
    (c%a=0 ∧ (c+N)%a≠0 ∧ N<3*a ∧ (pairAt c N a).2=c+2*a) ∨
    (c%a≠0 ∧ (c+N)%a=0 ∧ N<3*a ∧ (pairAt c N a).2=c+N-2*a) ∨
    (c%a=0 ∧ (c+N)%a=0 ∧ (N=3*a ∨ N=4*a)) := by
  have h0 := Int.emod_nonneg c (by omega : a≠0)
  have h1 := Int.emod_lt_of_pos c ha.1
  have h2 := Int.emod_nonneg (c+N) (by omega : a≠0)
  have h3 := Int.emod_lt_of_pos (c+N) ha.1
  by_cases hz : c%a=0
  · by_cases hw : (c+N)%a=0
    · right; right
      refine ⟨hz,hw,?_⟩
      rcases anchor_shape (N:=N) hz with ⟨hA,hA'⟩|⟨hA,_⟩|⟨hA,_⟩ <;>
        rcases anchor_shape (N:=N) hw with ⟨hB,hB'⟩|⟨hB,_⟩|⟨hB,_⟩ <;>
        simp only [pairAt,hA,hB,Prod.fst,Prod.snd] at hm <;> omega
    · left
      refine ⟨hz,hw,?_,?_⟩
      all_goals
        rcases anchor_shape (N:=N) hz with ⟨hA,hA'⟩|⟨hA,_⟩|⟨hA,_⟩ <;>
          simp only [pairAt,hA,slot,if_neg hw,Prod.fst,Prod.snd] at hm ⊢ <;> omega
  · by_cases hw : (c+N)%a=0
    · right; left
      refine ⟨hz,hw,?_,?_⟩
      all_goals
        rcases anchor_shape (N:=N) hw with ⟨hB,hB'⟩|⟨hB,_⟩|⟨hB,_⟩ <;>
          simp only [pairAt,hB,slot,if_neg hz,Prod.fst,Prod.snd] at hm ⊢ <;> omega
    · simp only [pairAt,slot,if_neg hz,if_neg hw,Prod.fst,Prod.snd] at hm
      omega

private theorem three_exhaust {L : Finset ℤ} {x y z : ℤ}
    (hL : L.card=3) (hx : x∈L) (hy : y∈L) (hz : z∈L)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    L={x,y,z} := by
  have hsub : ({x,y,z}:Finset ℤ)⊆L := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hsub (by simp [hL,hxy,hxz,hyz])).symm

private theorem left_mark {S G : Finset ℤ} {k N a z : ℤ} (h : Window S G k N)
    (ha : a∈S) (hd : a∣z) (hz : k<z ∧ z<k+N) :
    z∈beforeCut G (k+N) N :=
  Finset.mem_filter.mpr ⟨h.multiples a ha z hz.1 (by have := (h.labels a ha).1; have := (h.labels a ha).2; omega) hd,
    by omega,hz.2⟩

private theorem middle_mark {S G : Finset ℤ} {k N a z : ℤ} (h : Window S G k N)
    (ha : a∈S) (hd : a∣z) (hz : k+N<z ∧ z<k+2*N) :
    z∈afterCut G (k+N) N :=
  Finset.mem_filter.mpr ⟨h.multiples a ha z (by have := (h.labels a ha).1; have := (h.labels a ha).2; omega)
    (by have := (h.labels a ha).1; have := (h.labels a ha).2; omega) hd,hz.1,by omega⟩

private theorem right_mark {S G : Finset ℤ} {k N a z : ℤ} (h : Window S G k N)
    (ha : a∈S) (hd : a∣z) (hz : k+2*N<z ∧ z<k+3*N) :
    z∈afterCut G (k+2*N) N :=
  Finset.mem_filter.mpr ⟨h.multiples a ha z (by have := (h.labels a ha).1; have := (h.labels a ha).2; omega)
    hz.2 hd,hz.1,by omega⟩

private theorem dvd_of_modzero {a c : ℤ} (hz : c%a=0) : a∣c :=
  ⟨c/a,by have hh := Int.emod_add_mul_ediv c a; omega⟩

private theorem sub_mul_dvd {a c : ℤ} (h : a∣c) (m : ℤ) : a∣c-m*a :=
  Int.dvd_sub h (Int.dvd_mul_left m a)

private theorem add_mul_dvd {a c : ℤ} (h : a∣c) (m : ℤ) : a∣c+m*a :=
  Int.dvd_add h (Int.dvd_mul_left m a)

/-- Every short label supplies two consecutive points in a full
open strip. The construction has no assumption on anchor divisibility. -/
private theorem left_two {S G : Finset ℤ} {k N a : ℤ} (h : Window S G k N)
    (ha : a∈S) (hs : 2*a<N) :
    ∃ z, z-a∈beforeCut G (k+N) N ∧ z∈beforeCut G (k+N) N := by
  let c := k+N
  let z := c-1-(c-1)%a
  have ha' := h.labels a ha
  have h0 := Int.emod_nonneg (c-1) (by omega : a≠0)
  have h1 := Int.emod_lt_of_pos (c-1) ha'.1
  have hd : a∣z := ⟨(c-1)/a,by dsimp [z]; have hh := Int.emod_add_mul_ediv (c-1) a; omega⟩
  have hc : c=k+N := rfl
  have hz : c-a≤z ∧ z<c := by dsimp [z]; omega
  exact ⟨z,left_mark h ha (Int.dvd_sub hd (dvd_refl _)) (by omega),
    left_mark h ha hd (by omega)⟩

/-- The quarter-step boundary would occupy all three left points with
one spacing; no second short label is compatible. -/
theorem quarter_unique {S G : Finset ℤ} {k N a b : ℤ} (h : Window S G k N)
    (hL : (beforeCut G (k+N) N).card=3)
    (ha : a∈S) (hb : b∈S) (hza : (k+N)%a=0) (hN : N=4*a)
    (hs : 2*b<N) : a=b := by
  have ha' := h.labels a ha
  have hb' := h.labels b hb
  have hd := dvd_of_modzero hza
  have h1 := left_mark h ha (sub_mul_dvd hd 1) (by omega : k<k+N-1*a ∧ k+N-1*a<k+N)
  have h2 := left_mark h ha (sub_mul_dvd hd 2) (by omega : k<k+N-2*a ∧ k+N-2*a<k+N)
  have h3 := left_mark h ha (sub_mul_dvd hd 3) (by omega : k<k+N-3*a ∧ k+N-3*a<k+N)
  have he := three_exhaust hL h1 h2 h3 (by omega) (by omega) (by omega)
  obtain ⟨z,hz,hz'⟩ := left_two h hb hs
  rw [he] at hz hz'
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz hz'
  omega

private theorem unique_first_short {S G : Finset ℤ} {k N a b : ℤ} (h : Window S G k N)
    (hL : (beforeCut G (k+N) N).card=3)
    (ha : a∈S) (hb : b∈S)
    (ha' : N≤3*a ∧ 2*a<N) (hb' : N≤3*b ∧ 2*b<N)
    (hza : (k+N)%a=0) (hzb : (k+N)%b=0) : a=b := by
  have ha0 := (h.labels a ha).1
  have hb0 := (h.labels b hb).1
  by_contra hne
  have hd := dvd_of_modzero hza
  have he := dvd_of_modzero hzb
  have h1 := left_mark h ha (sub_mul_dvd hd 1) (by omega : k<k+N-1*a ∧ k+N-1*a<k+N)
  have h2 := left_mark h ha (sub_mul_dvd hd 2) (by omega : k<k+N-2*a ∧ k+N-2*a<k+N)
  have h3 := left_mark h hb (sub_mul_dvd he 1) (by omega : k<k+N-1*b ∧ k+N-1*b<k+N)
  have h4 := left_mark h hb (sub_mul_dvd he 2) (by omega : k<k+N-2*b ∧ k+N-2*b<k+N)
  have hE := three_exhaust hL h1 h2 h3 (by omega) (by omega) (by omega)
  rw [hE] at h4
  simp only [Finset.mem_insert,Finset.mem_singleton] at h4
  omega

private theorem unique_second_short {S G : Finset ℤ} {k N a b : ℤ} (h : Window S G k N)
    (hR : (afterCut G (k+2*N) N).card=3)
    (ha : a∈S) (hb : b∈S)
    (ha' : N≤3*a ∧ 2*a<N) (hb' : N≤3*b ∧ 2*b<N)
    (hza : (k+2*N)%a=0) (hzb : (k+2*N)%b=0) : a=b := by
  have ha0 := (h.labels a ha).1
  have hb0 := (h.labels b hb).1
  by_contra hne
  have hd := dvd_of_modzero hza
  have he := dvd_of_modzero hzb
  have h1 := right_mark h ha (add_mul_dvd hd 1) (by omega : k+2*N<k+2*N+1*a ∧ k+2*N+1*a<k+3*N)
  have h2 := right_mark h ha (add_mul_dvd hd 2) (by omega : k+2*N<k+2*N+2*a ∧ k+2*N+2*a<k+3*N)
  have h3 := right_mark h hb (add_mul_dvd he 1) (by omega : k+2*N<k+2*N+1*b ∧ k+2*N+1*b<k+3*N)
  have h4 := right_mark h hb (add_mul_dvd he 2) (by omega : k+2*N<k+2*N+2*b ∧ k+2*N+2*b<k+3*N)
  have hE := three_exhaust hR h1 h2 h3 (by omega) (by omega) (by omega)
  rw [hE] at h4
  simp only [Finset.mem_insert,Finset.mem_singleton] at h4
  omega

/-- Complete exclusion of the aligned thirteen-label obstruction.
Regular windows remain a separate arithmetic problem. -/
theorem aligned_thirteen_impossible {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hs : S.card=13) (hg : G.card≤12)
    (hmem : N∈S) (hd : N∣k) : False := by
  classical
  let c := k+N
  let L := beforeCut G c N
  let M := afterCut G c N
  let R := afterCut G (c+N) N
  let T := S.erase N
  let H := S.filter fun a => 2*a<N
  have hc : c=k+N := rfl
  have hshift : c+N=k+2*N := by omega
  have hN := (h.labels N hmem).1
  obtain ⟨hl,hm,hr,hshort⟩ := aligned_thirteen_narrow h hs hg hmem hd
  obtain ⟨_,hL,hR,hmid⟩ := aligned_thirteen_transport h hs hg hmem hd
  have hl' : L.card=3 := hl
  have hm' : M.card=4 := hm
  have hr' : R.card=3 := by dsimp [R]; rw [hshift]; exact hr
  have hL' : T.image (pairAt c N)=L ×ˢ M := hL
  have hR' : T.image (pairAt (c+N) N)=M ×ˢ R := by dsimp [T,M,R]; rw [hshift]; exact hR
  have hmid' : ∀ a∈T,(pairAt c N a).2=(pairAt (c+N) N a).1 := by
    intro a ha
    rw [hshift]
    exact hmid a ha
  have ht : ∀ a∈T,0<a ∧ a<N := by
    intro a ha
    have hh := h.labels a (Finset.mem_of_mem_erase ha)
    have hn := (Finset.mem_erase.mp ha).1
    omega
  have hH : 2≤H.card := hshort
  have short_mem (a : ℤ) (ha : a∈H) : a∈S ∧ 0<a ∧ 2*a<N ∧ a∈T := by
    obtain ⟨hs',hh⟩ := Finset.mem_filter.mp ha
    have ha' := h.labels a hs'
    exact ⟨hs',ha'.1,hh,Finset.mem_erase.mpr ⟨by omega,hs'⟩⟩
  have shape (a : ℤ) (ha : a∈H) :=
    short_shape (c:=c) ⟨(short_mem a ha).2.1,(short_mem a ha).2.2.1⟩
      (hmid' a (short_mem a ha).2.2.2)
  have noquarter (a : ℤ) (ha : a∈H) (hqa : N=4*a) : False := by
    have hza : c%a=0 := by
      rcases shape a ha with h'|h'|h'
      · exact h'.1
      · have := h'.2.2.1
        have := (short_mem a ha).2.1
        omega
      · exact h'.1
    have hle : H.card≤1 := by
      apply Finset.card_le_one.mpr
      intro b hb d hd'
      have hb' := quarter_unique h hl (short_mem a ha).1 (short_mem b hb).1 hza hqa (short_mem b hb).2.2.1
      have hd'' := quarter_unique h hl (short_mem a ha).1 (short_mem d hd').1 hza hqa (short_mem d hd').2.2.1
      omega
    omega
  have hsize (a : ℤ) (ha : a∈H) : N≤3*a ∧ 2*a<N := by
    have hh := short_mem a ha
    refine ⟨?_,hh.2.2.1⟩
    rcases shape a ha with h'|h'|h'
    · omega
    · omega
    · rcases h'.2.2 with he|he
      · omega
      · exact (noquarter a ha he).elim
  have first_unique (a b : ℤ) (ha : a∈H) (hb : b∈H)
      (hza : c%a=0) (hzb : c%b=0) : a=b :=
    unique_first_short h hl (short_mem a ha).1 (short_mem b hb).1 (hsize a ha) (hsize b hb) hza hzb
  have second_unique (a b : ℤ) (ha : a∈H) (hb : b∈H)
      (hza : (c+N)%a=0) (hzb : (c+N)%b=0) : a=b := by
    rw [hshift] at hza hzb
    exact unique_second_short h hr (short_mem a ha).1 (short_mem b hb).1 (hsize a ha) (hsize b hb) hza hzb
  have has_anchor (a : ℤ) (ha : a∈H) : c%a=0 ∨ (c+N)%a=0 := by
    rcases shape a ha with h'|h'|h'
    · exact Or.inl h'.1
    · exact Or.inr h'.2.1
    · exact Or.inl h'.1
  have hex : ∃ a∈H,∃ b∈H,a≠b := by
    by_contra hn
    have hle : H.card≤1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      by_contra hne
      exact hn ⟨a,ha,b,hb,hne⟩)
    omega
  obtain ⟨p,hp,q,hq,hpq⟩ := hex
  have hab : ∃ a∈H,∃ b∈H,c%a=0 ∧ (c+N)%b=0 ∧ a≠b := by
    rcases has_anchor p hp with hzp|hzp
    · rcases has_anchor q hq with hzq|hzq
      · exact (hpq (first_unique p q hp hq hzp hzq)).elim
      · exact ⟨p,hp,q,hq,hzp,hzq,hpq⟩
    · rcases has_anchor q hq with hzq|hzq
      · exact ⟨q,hq,p,hp,hzq,hzp,hpq.symm⟩
      · exact (hpq (second_unique p q hp hq hzp hzq)).elim
  obtain ⟨a,ha,b,hb,hza,hzb,hab⟩ := hab
  have ha_other : (c+N)%a≠0 := fun hz => hab (second_unique a b ha hb hz hzb)
  have hb_other : c%b≠0 := fun hz => hab (first_unique a b ha hb hza hz)
  have hsa : N<3*a ∧ (pairAt c N a).2=c+2*a := by
    rcases shape a ha with h'|h'|h'
    · exact h'.2.2
    · exact (h'.1 hza).elim
    · exact (ha_other h'.2.1).elim
  have hsb : N<3*b ∧ (pairAt c N b).2=c+N-2*b := by
    rcases shape b hb with h'|h'|h'
    · exact (hb_other h'.1).elim
    · exact h'.2.2
    · exact (hb_other h'.1).elim
  have hHa (t : ℤ) (ht' : t∈H) : t=a ∨ t=b := by
    rcases has_anchor t ht' with hz|hz
    · exact Or.inl (first_unique t a ht' ha hz hza)
    · exact Or.inr (second_unique t b ht' hb hz hzb)
  have haS := (short_mem a ha).1
  have hbS := (short_mem b hb).1
  have ha0 := (short_mem a ha).2.1
  have hb0 := (short_mem b hb).2.1
  have ha2 := (short_mem a ha).2.2.1
  have hb2 := (short_mem b hb).2.2.1
  have hda := dvd_of_modzero hza
  have hdb := dvd_of_modzero hzb
  have hLo : c+a∈M := by
    change c+a∈afterCut G (k+N) N
    apply middle_mark h haS
    · exact Int.dvd_add hda (dvd_refl _)
    · omega
  have hHi : c+N-b∈M := by
    change c+N-b∈afterCut G (k+N) N
    exact middle_mark h hbS (Int.dvd_sub hdb (dvd_refl _)) (by omega)
  have clean_lo : ∀ t∈T,(pairAt c N t).2=c+a → N≤2*t := by
    intro t ht' he
    by_contra! hlt
    have hth : t∈H := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ht',hlt⟩
    rcases hHa t hth with rfl|rfl <;> omega
  have clean_hi : ∀ t∈T,(pairAt c N t).2=c+N-b → N≤2*t := by
    intro t ht' he
    by_contra! hlt
    have hth : t∈H := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ht',hlt⟩
    rcases hHa t hth with rfl|rfl <;> omega
  have hla : c-a∈L := left_mark h haS (Int.dvd_sub hda (dvd_refl _)) (by omega)
  have hla2 : c-2*a∈L := left_mark h haS (sub_mul_dvd hda 2) (by omega)
  have hrb : c+N+b∈R := by
    change c+N+b∈afterCut G (c+N) N
    rw [hshift]
    exact right_mark h hbS (Int.dvd_add hdb (dvd_refl _)) (by omega)
  have hrb2 : c+N+2*b∈R := by
    change c+N+2*b∈afterCut G (c+N) N
    rw [hshift]
    exact right_mark h hbS (add_mul_dvd hdb 2) (by omega)
  have hlo2 : SecondRow L R c N (c+a) := by
    rcases clean_row_kind ht hL' hR' hmid' hLo clean_lo with h0|h1|h2
    · have hlim := h0.2.1 _ hla2
      omega
    · have hlim := h1.2.2
      omega
    · exact h2
  have hhi1 : FirstRow L R c N (c+N-b) := by
    rcases clean_row_kind ht hL' hR' hmid' hHi clean_hi with h0|h1|h2
    · have hlim := h0.2.2 _ hrb2
      omega
    · exact h1
    · have hlim := h2.2.2
      omega
  have hExtraL : c-N+b∈L := by
    have he := hhi1.2.1
    convert he using 1 <;> ring
  have hExtraR : c+2*N-a∈R := by
    have he := hlo2.2.1
    convert he using 1 <;> ring
  have hLe := three_exhaust hl' hla hla2 hExtraL (by omega) (by omega) (by omega)
  have hRe := three_exhaust hr' hrb hrb2 hExtraR (by omega) (by omega) (by omega)
  have ha3 : c+3*a∈R := by
    change c+3*a∈afterCut G (c+N) N
    rw [hshift]
    exact right_mark h haS (add_mul_dvd hda 3) (by omega)
  have hb3 : c+N-3*b∈L := left_mark h hbS (sub_mul_dvd hdb 3) (by omega)
  rw [hRe] at ha3
  rw [hLe] at hb3
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha3 hb3
  omega

#print axioms short_shape
#print axioms quarter_unique
#print axioms aligned_thirteen_impossible
end Erdos650Middle

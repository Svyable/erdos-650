import DenseFive
import Regular
import ProfileFourteen
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650Fourteen.DenseFive
open Erdos650Twelve
local notation "TP" => Triple

def encode (t : ℕ) (f : ℕ → Option ℕ) (L : List ℕ) : List TP :=
  L.filterMap fun i => (f i).map fun z => (i,t,z)

lemma mem_encode {t : ℕ} {f : ℕ → Option ℕ} {L : List ℕ} {i u z : ℕ} :
    (i,u,z) ∈ encode t f L ↔ i ∈ L ∧ u=t ∧ f i=some z := by
  unfold encode
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j,hj,he⟩
    cases hf : f j with
    | none => simp [hf] at he
    | some w =>
      simp [hf] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      exact ⟨hj,rfl,hf⟩
  · rintro ⟨hi,rfl,hf⟩
    exact ⟨i,hi,by simp [hf]⟩

lemma encode_mem_gen (t : ℕ) (f : ℕ → Option ℕ)
    (L : List ℕ) (cap : ℕ) (hs : L.Pairwise (· < ·))
    (hbd : ∀ i ∈ L, ∀ z, f i=some z → z<cap ∧ t<z ∧ (i<5 ∨ 8≤z))
    (hanti : ∀ i j z w, i<j → f i=some z → f j=some w → w<z) :
    encode t f L ∈ genRow t L cap := by
  induction L generalizing cap with
  | nil => simp [encode,genRow]
  | cons i L ih =>
    have hs' := (List.pairwise_cons.mp hs)
    cases hf : f i with
    | none =>
      simp only [encode, List.filterMap_cons, hf, Option.map_none]
      unfold genRow
      apply List.mem_append_left
      exact ih cap hs'.2 (fun j hj z hz => hbd j (List.mem_cons_of_mem _ hj) z hz)
    | some z =>
      obtain ⟨hz,hzt,hzside⟩ := hbd i (by simp) z hf
      simp only [encode, List.filterMap_cons, hf, Option.map_some]
      unfold genRow
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨z,by simp [hz,hzt,hzside],?_⟩
      apply List.mem_map.mpr
      refine ⟨encode t f L,ih z hs'.2 ?_,rfl⟩
      intro j hj w hw
      exact ⟨hanti i j z w (hs'.1 j hj) hf hw,
        (hbd j (List.mem_cons_of_mem _ hj) w hw).2⟩

def good (x : ℕ → ℤ) (E F : Finset Edge) (t i z : ℕ) : Prop :=
  i<t ∧ t<z ∧ z<13 ∧ (i<5 ∨ 8≤z) ∧ x i+x z=2*x t ∧
    (i<5 → (x i,x t)∈E) ∧ (8≤z → (x t,x z)∈F)

noncomputable def pick (x : ℕ → ℤ) (E F : Finset Edge) (t i : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ z, good x E F t i z then some (Classical.choose h) else none

lemma good_of_pick {x : ℕ → ℤ} {E F : Finset Edge} {t i z : ℕ} (h : pick x E F t i=some z) : good x E F t i z := by
  classical
  unfold pick at h
  split at h
  · rename_i hw
    exact Option.some.inj h ▸ Classical.choose_spec hw
  · simp at h

lemma pick_of_good {x : ℕ → ℤ} {E F : Finset Edge} {t i z : ℕ}
    (hx : ∀ i j, i<j → j<13 → x i<x j) (h : good x E F t i z) : pick x E F t i=some z := by
  classical
  unfold pick
  rw [dif_pos ⟨z,h⟩]
  apply congrArg some
  let hzex : ∃ z, good x E F t i z := ⟨z,h⟩
  change Classical.choose hzex = z
  have hg := Classical.choose_spec hzex
  obtain ⟨_,_,hz,_,he,_,_⟩ := h
  obtain ⟨_,_,hw,_,he',_,_⟩ := hg
  rcases lt_trichotomy (Classical.choose hzex) z with ht|ht|ht
  · have := hx _ _ ht hz
    omega
  · exact ht
  · have := hx _ _ ht hw
    omega

noncomputable def rowAt (x : ℕ → ℤ) (E F : Finset Edge) (t : ℕ) : List TP := encode t (pick x E F t) (List.range t)

lemma mem_rowAt {x : ℕ → ℤ} {E F : Finset Edge} {i u z t : ℕ}
    (hx : ∀ i j, i<j → j<13 → x i<x j) :
    (i,u,z)∈rowAt x E F t ↔ u=t ∧ good x E F t i z := by
  rw [rowAt,mem_encode]
  constructor
  · rintro ⟨_,rfl,he⟩; exact ⟨rfl,good_of_pick he⟩
  · rintro ⟨rfl,hg⟩; exact ⟨List.mem_range.mpr hg.1,rfl,pick_of_good hx hg⟩

lemma rowAt_mem_gen {x : ℕ → ℤ} {E F : Finset Edge} {t : ℕ}
    (hx : ∀ i j, i<j → j<13 → x i<x j) :
    rowAt x E F t ∈ genRow t (List.range t) 13 := by
  apply encode_mem_gen _ _ _ _ List.pairwise_lt_range
  · intro i _ z hz
    obtain ⟨_,ht,hz,hs,_⟩ := good_of_pick hz
    exact ⟨hz,ht,hs⟩
  · intro i j z w hij hz hw
    obtain ⟨_,_,_,_,he,_,_⟩ := good_of_pick hz
    obtain ⟨hjt,htw,hw,_,he',_,_⟩ := good_of_pick hw
    have hi := hx i j hij (by omega)
    by_contra! hn
    rcases lt_or_eq_of_le hn with hn|rfl
    · have hw' := hx _ _ hn hw
      omega
    · omega

lemma rowAt_compatible {x : ℕ → ℤ} {E F : Finset Edge} {t u : ℕ}
    (hx : ∀ i j, i<j → j<13 → x i<x j) (htu : t<u) (hu : u<13) :
    compatible (rowAt x E F t) (rowAt x E F u) = true := by
  rw [compatible,List.all_eq_true]
  rintro ⟨i,j,z⟩ hp
  rw [List.all_eq_true]
  rintro ⟨ii,jj,zz⟩ hq
  obtain ⟨hj,hit,htz,hz,_,he,_,_⟩ := (mem_rowAt hx).mp hp
  obtain ⟨hjj,hju,huz,hzz,_,he',_,_⟩ := (mem_rowAt hx).mp hq
  subst j
  subst jj
  apply decide_eq_true
  by_contra! hn
  have hle : ∀ i j, i≤j → j<13 → x i≤x j := by
    intro i j h hj
    rcases lt_or_eq_of_le h with hl|rfl
    · exact (hx i j hl hj).le
    · exact le_rfl
  have hi := hle ii i hn.1 (by omega)
  have hz' := hle zz z hn.2 hz
  have ht := hx t u htu hu
  omega


lemma coords_inj {x : ℕ → ℤ} (hx : ∀ i j, i<j → j<13 → x i<x j)
    {i j : ℕ} (hi : i<13) (hj : j<13) (he : x i=x j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((ne_of_lt (hx _ _ h hj)) he)
  · exact h
  · exact False.elim ((ne_of_gt (hx _ _ h hi)) he)

lemma rowAt_nodup {x : ℕ → ℤ} {E F : Finset Edge} (t : ℕ) :
    (rowAt x E F t).Nodup := by
  unfold rowAt encode
  apply List.Pairwise.nodup (r := fun a b : TP => a.1 < b.1)
  apply List.Pairwise.filterMap _ _ List.pairwise_lt_range
  rintro i j hij a ha b hb
  cases hi : pick x E F t i <;> simp [hi] at ha
  cases hj : pick x E F t j <;> simp [hj] at hb
  subst a
  subst b
  exact hij

noncomputable def whole (x : ℕ → ℤ) (E F : Finset Edge) : List TP :=
  rowAt x E F 5 ++ rowAt x E F 6 ++ rowAt x E F 7

lemma mem_whole {x : ℕ → ℤ} {E F : Finset Edge} {i t z : ℕ}
    (hx : ∀ i j, i<j → j<13 → x i<x j) :
    (i,t,z)∈whole x E F ↔ (5≤t ∧ t<8) ∧ good x E F t i z := by
  simp only [whole,List.mem_append,mem_rowAt hx]
  constructor
  · intro h
    rcases h with (⟨rfl,h⟩|⟨rfl,h⟩)|⟨rfl,h⟩ <;> exact ⟨by omega,h⟩
  · intro ⟨ht,hg⟩
    have : t=5 ∨ t=6 ∨ t=7 := by omega
    rcases this with rfl|rfl|rfl <;> simp [hg]

lemma whole_nodup {x : ℕ → ℤ} {E F : Finset Edge}
    (hx : ∀ i j, i<j → j<13 → x i<x j) :
    (whole x E F).Nodup := by
  have hd : ∀ t u : ℕ, t≠u → ∀ a ∈ rowAt x E F t, a ∉ rowAt x E F u := by
    rintro t u hn ⟨i,j,z⟩ hp hq
    exact hn (((mem_rowAt hx).mp hp).1.symm.trans ((mem_rowAt hx).mp hq).1)
  simp only [whole, List.nodup_append, rowAt_nodup, true_and]
  refine ⟨?_,?_⟩
  · intro a ha b hb he
    subst b
    exact hd 5 6 (by decide) a ha hb
  · intro a ha b hb he
    subst b
    rcases List.mem_append.mp ha with h|h
    · exact hd 5 7 (by decide) a h hb
    · exact hd 6 7 (by decide) a h hb

def screen (right : Bool) (l : List TP) : List TP :=
  l.filter fun a => if right then decide (8≤a.2.2) else decide (a.1<5)

def proj (x : ℕ → ℤ) (right : Bool) (a : TP) : Edge :=
  if right then (x a.2.1,x a.2.2) else (x a.1,x a.2.1)

lemma proj_inj {x : ℕ → ℤ} {E F : Finset Edge}
    (hx : ∀ i j, i<j → j<13 → x i<x j) (right : Bool)
    {a b : TP} (ha : a∈whole x E F) (hb : b∈whole x E F)
    (he : proj x right a=proj x right b) : a=b := by
  obtain ⟨i,t,z⟩ := a
  obtain ⟨j,u,w⟩ := b
  obtain ⟨ht,hi,htz,hz,_,hlin,_,_⟩ := (mem_whole hx).mp ha
  obtain ⟨hu,hj,huw,hw,_,hlin',_,_⟩ := (mem_whole hx).mp hb
  cases right
  · simp [proj] at he
    have h₁ := coords_inj hx (by omega) (by omega) he.1
    have h₂ := coords_inj hx (by omega) (by omega) he.2
    have h₃ := coords_inj hx hz hw (by omega : x z = x w)
    subst j; subst u; subst w; rfl
  · simp [proj] at he
    have h₂ := coords_inj hx (by omega) (by omega) he.1
    have h₃ := coords_inj hx hz hw he.2
    have h₁ := coords_inj hx (by omega) (by omega) (by omega : x i = x j)
    subst j; subst u; subst w; rfl

lemma row_le_five {x : ℕ → ℤ} {E F : Finset Edge}
    (hx : ∀ i j, i<j → j<13 → x i<x j) {t : ℕ} (ht : 5≤t ∧ t<8)
    (right : Bool) : (screen right (rowAt x E F t)).length ≤ 5 := by
  let A := screen right (rowAt x E F t)
  let j : TP → ℕ := fun a => if right then a.2.2-8 else a.1
  have hb (a : TP) (ha : a∈A) : a∈whole x E F ∧ j a<5 := by
    obtain ⟨i,u,z⟩ := a
    obtain ⟨ha,hs⟩ := List.mem_filter.mp ha
    have h := (mem_rowAt hx).mp ha
    have hz := h.2.2.2.1
    refine ⟨(mem_whole hx).mpr ⟨by rw [h.1]; exact ht,by rw [h.1]; exact h.2⟩,?_⟩
    cases right <;> simp [j] at hs ⊢ <;> omega
  have hn : (A.map j).Nodup := List.Nodup.map_on (fun a ha b hb' h => by
    obtain ⟨i,u,z⟩ := a
    obtain ⟨ii,uu,zz⟩ := b
    have hU := ((mem_rowAt hx).mp (List.mem_filter.mp ha).1).1
    have hUU := ((mem_rowAt hx).mp (List.mem_filter.mp hb').1).1
    have hs := (List.mem_filter.mp ha).2
    have hs' := (List.mem_filter.mp hb').2
    apply proj_inj hx right (hb _ ha).1 (hb _ hb').1
    cases right <;> simp [j,proj] at h hs hs' ⊢
    · exact ⟨by rw [h],by rw [hU,hUU]⟩
    · exact ⟨by rw [hU,hUU],by rw [show z=zz by omega]⟩
    ) (List.Nodup.filter _ (rowAt_nodup t))
  have hsub : (A.map j).toFinset ⊆ Finset.range 5 := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (hb _ ha).2
  have hh := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn,List.length_map,Finset.card_range] at hh
  exact hh

lemma counts_eq {x : ℕ → ℤ} {E F : Finset Edge}
    (hx : ∀ i j, i<j → j<13 → x i<x j) (right : Bool)
    (hcover : ∀ e ∈ (if right then F else E),
       ∃ a ∈ screen right (whole x E F), proj x right a=e) :
    (screen right (whole x E F)).length = (if right then F else E).card := by
  let A := screen right (whole x E F)
  have hnd : (A.map (proj x right)).Nodup := List.Nodup.map_on (fun a ha b hb he =>
    proj_inj hx right (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 he)
    (List.Nodup.filter _ (whole_nodup hx))
  have he : (A.map (proj x right)).toFinset = (if right then F else E) := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨i,t,z⟩,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      obtain ⟨ha,hs⟩ := List.mem_filter.mp ha
      obtain ⟨_,_,_,_,_,_,hl,hr⟩ := (mem_whole hx).mp ha
      cases right
      · simpa [proj] using hl (by simpa using hs)
      · simpa [proj] using hr (by simpa using hs)
    · intro he
      obtain ⟨a,ha,rfl⟩ := hcover _ he
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [← he,List.toFinset_card_of_nodup hnd,List.length_map]


/-- The complete rank-packet obstruction with no generator membership hypotheses. -/
theorem exclude_ranked {x : ℕ → ℤ} {E F : Finset Edge}
    (hx : ∀ i j, i<j → j<13 → x i<x j)
    (hE : E.card=14) (hF : F.card=14)
    (hcover : ∀ right : Bool, ∀ e ∈ (if right then F else E),
      ∃ a ∈ screen right (whole x E F), proj x right a=e)
    (hinj : ∀ a∈E, ∀ b∈E, a.2-a.1=b.2-b.1 → a=b) : False := by
  have htotal (b : Bool) : (screen b (rowAt x E F 5)).length +
      (screen b (rowAt x E F 6)).length + (screen b (rowAt x E F 7)).length = 14 := by
    have h := counts_eq hx b (hcover b)
    cases b <;> simpa [screen,whole,List.filter_append,List.length_append,hE,hF,Nat.add_assoc] using h
  have hbd (b : Bool) {t : ℕ} (ht : 5≤t ∧ t<8) :
      4 ≤ (screen b (rowAt x E F t)).length ∧ (screen b (rowAt x E F t)).length ≤ 5 := by
    have h5 := row_le_five (E:=E) (F:=F) hx (t := 5) (by decide) b
    have h6 := row_le_five (E:=E) (F:=F) hx (t := 6) (by decide) b
    have h7 := row_le_five (E:=E) (F:=F) hx (t := 7) (by decide) b
    have hh := htotal b
    have hs : t=5 ∨ t=6 ∨ t=7 := by omega
    rcases hs with rfl|rfl|rfl <;> omega
  have hchoices {t : ℕ} (ht : 5≤t ∧ t<8) : rowAt x E F t ∈ choices t := by
    obtain ⟨l₁,l₂⟩ := hbd false ht
    obtain ⟨r₁,r₂⟩ := hbd true ht
    exact List.mem_filter.mpr ⟨rowAt_mem_gen hx,by
      change decide (4 ≤ (screen false (rowAt x E F t)).length ∧
        4 ≤ (screen true (rowAt x E F t)).length ∧
        (screen false (rowAt x E F t)).length ≤ 5 ∧
        (screen true (rowAt x E F t)).length ≤ 5)=true
      exact decide_eq_true ⟨l₁,r₁,l₂,r₂⟩⟩
  apply dense_packet_false x _ _ _ (hchoices (by decide : 5≤5 ∧ 5<8))
    (hchoices (by decide : 5≤6 ∧ 6<8)) (hchoices (by decide : 5≤7 ∧ 7<8))
  · unfold accepted
    rw [rowAt_compatible hx (by decide : 5<6) (by decide),rowAt_compatible hx (by decide : 5<7) (by decide),
      rowAt_compatible hx (by decide : 6<7) (by decide)]
    have h5 := htotal false
    have h7 := htotal true
    change decide ((screen false (rowAt x E F 5)).length + (screen false (rowAt x E F 6)).length +
      (screen false (rowAt x E F 7)).length=14 ∧
      (screen true (rowAt x E F 5)).length + (screen true (rowAt x E F 6)).length +
      (screen true (rowAt x E F 7)).length=14) && true && true && true = true
    simp [h5,h7]
  · rintro ⟨i,t,z⟩ hp
    exact ((mem_whole hx).mp hp).2.2.2.2.2.1
  · rintro ⟨i,t,z⟩ hp ⟨j,u,w⟩ hq hi hj he
    change x t - x i = x u - x j at he
    have hp' := (mem_whole hx).mp hp
    have hq' := (mem_whole hx).mp hq
    have hh := hinj _ (hp'.2.2.2.2.2.2.1 hi) _ (hq'.2.2.2.2.2.2.1 hj) he
    change (i,t) = (j,u)
    exact Prod.ext
      (coords_inj hx (by have := hp'.2.1; have := hp'.1.2; omega)
        (by have := hq'.2.1; have := hq'.1.2; omega) (congrArg Prod.fst hh))
      (coords_inj hx (by have := hp'.1.2; omega) (by have := hq'.1.2; omega) (congrArg Prod.snd hh))


noncomputable def coord (L M R : Finset ℤ)
    (hL : L.card=5) (hM : M.card=3) (hR : R.card=5) (i : ℕ) : ℤ :=
  if hi : i<5 then L.orderEmbOfFin hL ⟨i,hi⟩
  else if hj : i<8 then M.orderEmbOfFin hM ⟨i-5,by omega⟩
  else if hk : i<13 then R.orderEmbOfFin hR ⟨i-8,by omega⟩
  else 0

theorem dense_geometry_false {L M R : Finset ℤ} {E F : Finset Edge}
    (g : Geometry L M R E F)
    (hL : L.card=5) (hM : M.card=3) (hR : R.card=5)
    (hE : E.card=14) (hF : F.card=14) : False := by
  let x := coord L M R hL hM hR
  have hxl {i : ℕ} (hi : i<5) : x i ∈ L := by
    simp [x,coord,hi]
  have hxm {i : ℕ} (hi : 5≤i) (hj : i<8) : x i ∈ M := by
    have hh : ¬i<5 := by omega
    simp [x,coord,hh,hj]
  have hxr {i : ℕ} (hi : 8≤i) (hj : i<13) : x i ∈ R := by
    have h₁ : ¬i<5 := by omega
    have h₂ : ¬i<8 := by omega
    simp [x,coord,h₁,h₂,hj]
  have hLMR {a c : ℤ} (ha : a∈L) (hc : c∈R) : a<c := by
    have hm : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b,hb⟩ := hm
    exact (g.LM _ ha _ hb).trans (g.MR _ hb _ hc)
  have hx : ∀ i j, i<j → j<13 → x i<x j := by
    intro i j hij hj
    by_cases ji : j<5
    · have ii : i<5 := by omega
      simpa [x,coord,ji,ii] using (L.orderEmbOfFin hL).strictMono (show (⟨i,ii⟩ : Fin 5)<⟨j,ji⟩ from hij)
    by_cases jm : j<8
    · have j5 : 5≤j := by omega
      by_cases ii : i<5
      · exact g.LM _ (hxl ii) _ (hxm j5 jm)
      · have hp : (⟨i-5,by omega⟩ : Fin 3)<⟨j-5,by omega⟩ := by
          change i-5<j-5
          omega
        have hh := (M.orderEmbOfFin hM).strictMono hp
        simpa only [x,coord,dif_neg ii,dif_neg ji,dif_pos jm,
          dif_pos (show i<8 by omega)] using hh
    · have j8 : 8≤j := by omega
      by_cases ii : i<5
      · exact hLMR (hxl ii) (hxr j8 hj)
      · by_cases im : i<8
        · exact g.MR _ (hxm (by omega) im) _ (hxr j8 hj)
        · have hp : (⟨i-8,by omega⟩ : Fin 5)<⟨j-8,by omega⟩ := by
            change i-8<j-8
            omega
          have hh := (R.orderEmbOfFin hR).strictMono hp
          simpa only [x,coord,dif_neg ii,dif_neg im,dif_neg ji,dif_neg jm,dif_pos hj,
            dif_pos (show i<13 by omega)] using hh
  have hl {y : ℤ} (hy : y∈L) : ∃ i<5, x i=y := by
    let i := (L.orderIsoOfFin hL).symm ⟨y,hy⟩
    refine ⟨i,i.isLt,?_⟩
    rw [show x i.val=L.orderEmbOfFin hL i by simp [x,coord,i.isLt]]
    exact congrArg Subtype.val ((L.orderIsoOfFin hL).apply_symm_apply ⟨y,hy⟩)
  have hm {y : ℤ} (hy : y∈M) : ∃ i, 5≤i ∧ i<8 ∧ x i=y := by
    let i := (M.orderIsoOfFin hM).symm ⟨y,hy⟩
    have hi := i.isLt
    refine ⟨i.val+5,by omega,by omega,?_⟩
    rw [show x (i.val+5)=M.orderEmbOfFin hM i by
      simp [x,coord,show ¬i.val+5<5 by omega,show i.val+5<8 by omega]]
    exact congrArg Subtype.val ((M.orderIsoOfFin hM).apply_symm_apply ⟨y,hy⟩)
  have hr {y : ℤ} (hy : y∈R) : ∃ i, 8≤i ∧ i<13 ∧ x i=y := by
    let i := (R.orderIsoOfFin hR).symm ⟨y,hy⟩
    have hi := i.isLt
    refine ⟨i.val+8,by omega,by omega,?_⟩
    rw [show x (i.val+8)=R.orderEmbOfFin hR i by
      simp [x,coord,show ¬i.val+8<5 by omega,show ¬i.val+8<8 by omega,show i.val+8<13 by omega]]
    exact congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨y,hy⟩)
  have hun {y : ℤ} (hy : y∈L∪M∪R) : ∃ i<13, x i=y := by
    rcases Finset.mem_union.mp hy with hy|hy
    · rcases Finset.mem_union.mp hy with hy|hy
      · obtain ⟨i,hi,hh⟩ := hl hy
        exact ⟨i,by omega,hh⟩
      · obtain ⟨i,_,hi,hh⟩ := hm hy
        exact ⟨i,by omega,hh⟩
    · obtain ⟨i,_,hi,hh⟩ := hr hy
      exact ⟨i,hi,hh⟩
  have hlt {i j : ℕ} (hi : i<13) (hj : j<13) (h : x i<x j) : i<j := by
    by_contra! hn
    rcases lt_or_eq_of_le hn with hn|rfl
    · exact (not_lt_of_gt (hx j i hn hi)) h
    · exact (lt_irrefl _ h)
  apply exclude_ranked hx hE hF _ g.gap_left
  intro right
  cases right
  · rintro ⟨w,t⟩ (he : (w,t)∈E)
    obtain ⟨hw,ht⟩ := Finset.mem_product.mp (g.left_sub he)
    obtain ⟨i,hi,ei⟩ := hl hw
    obtain ⟨j,hj5,hj8,ej⟩ := hm ht
    obtain ⟨z,hz,ez⟩ := hun (g.succ _ _ he)
    have hij : i<j := by omega
    have hjz : j<z := hlt (by omega) hz (by rw [ej,ez]; have := g.LM _ hw _ ht; omega)
    have hgood : good x E F j i z := by
      refine ⟨hij,hjz,hz,Or.inl hi,by omega,fun _ => by simpa [ei,ej] using he,?_⟩
      intro hrz
      have hmem := hxr hrz hz
      rw [ez] at hmem
      simpa [ej,ez] using g.forward _ _ he hmem
    exact ⟨(i,j,z),List.mem_filter.mpr
      ⟨(mem_whole hx).mpr ⟨⟨hj5,hj8⟩,hgood⟩,decide_eq_true hi⟩,by simp [proj,ei,ej]⟩
  · rintro ⟨t,z⟩ (he : (t,z)∈F)
    obtain ⟨ht,hz⟩ := Finset.mem_product.mp (g.right_sub he)
    obtain ⟨j,hj5,hj8,ej⟩ := hm ht
    obtain ⟨k,hk8,hk,ek⟩ := hr hz
    obtain ⟨i,hi,ei⟩ := hun (g.pred _ _ he)
    have hjk : j<k := by omega
    have hij : i<j := hlt hi (by omega) (by rw [ei,ej]; have := g.MR _ ht _ hz; omega)
    have hgood : good x E F j i k := by
      refine ⟨hij,hjk,hk,Or.inr hk8,by omega,?_,fun _ => by simpa [ej,ek] using he⟩
      intro hli
      have hmem := hxl hli
      rw [ei] at hmem
      simpa [ei,ej] using g.backward _ _ he hmem
    exact ⟨(i,j,k),List.mem_filter.mpr
      ⟨(mem_whole hx).mpr ⟨⟨hj5,hj8⟩,hgood⟩,decide_eq_true hk8⟩,by simp [proj,ej,ek]⟩

theorem dense_actual_window_false {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hreg : ∀ a∈S, a<N ∨ ¬ N∣k) (hS : S.card=14)
    (hL : (Lcut G k N).card=5) (hM : (Mcut G k N).card=3)
    (hR : (Rcut G k N).card=5) : False :=
  dense_geometry_false (actual_geometry h hN hreg) hL hM hR
    ((cut_card h hN hreg _ (Or.inl rfl)).trans hS)
    ((cut_card h hN hreg _ (Or.inr rfl)).trans hS)

#print axioms exclude_ranked
#print axioms dense_geometry_false
#print axioms dense_actual_window_false


/-- The actual regular 3N window must have one of the remaining eight profiles. -/
theorem regular_profile14_without_dense {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=14) (hG : G.card=13)
    (hreg : ∀ a∈S, a<N ∨ ¬ N∣k) :
    let l := (Lcut G k N).card
    let m := (Mcut G k N).card
    let r := (Rcut G k N).card
    Erdos650Twelve.Thirteen.Profile14 l m r ∧ ¬ (l=5 ∧ m=3 ∧ r=5) := by
  refine ⟨Erdos650Twelve.Thirteen.regular_profile14_of_window h hN hS hG hreg,?_⟩
  rintro ⟨hl,hm,hr⟩
  exact dense_actual_window_false h hN hreg hS hl hm hr

#print axioms regular_profile14_without_dense
end Erdos650Fourteen.DenseFive

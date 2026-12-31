import PinnedDefinitions
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Three.FirstFailure

/-- The actual matching statement restricted to windows whose scale is
the maximum label. The hypothesis m>0 below is necessary for max'. -/
def GoodAtMax (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card=m → N∈A →
  ∀ x : ℝ, 1≤x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i∈A) ∧
    (∀ i, (b i : ℝ)∈Set.Ioo x (x+3*(N:ℝ))) ∧
    (∀ i, a i∣b i)

/-- No loss of generality in taking N=max A for nonempty label sets. -/
theorem good_at_max_iff {m r : ℕ} (hm : 0<m) :
    GoodAtMax m r ↔ Good m r := by
  constructor
  · intro h N A hA hcard x hx
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let M := A.max' hne
    have hmem : M∈A := Finset.max'_mem A hne
    have hMN : M≤N := (Finset.mem_Icc.mp (hA hmem)).2
    have hsub : A⊆Finset.Icc 1 M := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA ha)).1,Finset.le_max' A a ha⟩
    obtain ⟨a,b,ha,hb,hma,hmb,hd⟩ := h M A hsub hcard hmem x hx
    refine ⟨a,b,ha,hb,hma,?_,hd⟩
    intro i
    obtain ⟨hl,hu⟩ := hmb i
    have hcast : (M:ℝ)≤(N:ℝ) := by exact_mod_cast hMN
    exact ⟨hl,by linarith⟩
  · intro h N A hA hcard _hmax x hx
    exact h N A hA hcard x hx

noncomputable def marksBetween (G : Finset ℕ) (u v : ℝ) : Finset ℕ := by
  classical
  exact G.filter (fun b => (b:ℝ)∈Set.Ioo u v)

theorem mem_marksBetween {G : Finset ℕ} {u v : ℝ} {b : ℕ} :
    b∈marksBetween G u v ↔ b∈G ∧ (b:ℝ)∈Set.Ioo u v := by
  classical
  unfold marksBetween
  exact Finset.mem_filter

/-- Every already-good proper label family must find all its distinct
representatives in every shorter subwindow of the original window. -/
theorem contained_window_card {B G : Finset ℕ} {M N : ℕ} {x y : ℝ}
    (hgood : Good B.card B.card) (hB : B⊆Finset.Icc 1 M)
    (hx : 1≤x) (hxy : x≤y) (hhi : y+3*(M:ℝ)≤x+3*(N:ℝ))
    (hcover : ∀ a∈B,∀ b : ℕ,(b:ℝ)∈Set.Ioo x (x+3*(N:ℝ)) →
      a∣b → b∈G) :
    B.card≤(marksBetween G y (y+3*(M:ℝ))).card := by
  classical
  obtain ⟨a,b,_,hb,ha,hw,hd⟩ := hgood M B hB rfl y (hx.trans hxy)
  let F : Fin B.card → (marksBetween G y (y+3*(M:ℝ)) : Set ℕ) := fun i =>
    ⟨b i,mem_marksBetween.mpr
      ⟨hcover (a i) (ha i) (b i)
        ⟨lt_of_le_of_lt hxy (hw i).1,lt_of_lt_of_le (hw i).2 hhi⟩ (hd i),hw i⟩⟩
  have hF : Function.Injective F := by
    intro i j hij
    exact hb (congrArg Subtype.val hij)
  have hc := Fintype.card_le_of_injective F hF
  simpa using hc

/-- A span with fewer than j interior marks is strictly shorter than
three times the maximum of any already-good j-label family.
This is the sliding-prefix rank inequality, before sorting labels. -/
theorem sliding_span_barrier {B G : Finset ℕ} {M N : ℕ} {x u v : ℝ}
    (hgood : Good B.card B.card) (hB : B⊆Finset.Icc 1 M)
    (hx : 1≤x) (hxu : x≤u) (hv : v≤x+3*(N:ℝ))
    (hcover : ∀ a∈B,∀ b : ℕ,(b:ℝ)∈Set.Ioo x (x+3*(N:ℝ)) →
      a∣b → b∈G)
    (hfew : (marksBetween G u v).card<B.card) :
    v-u<3*(M:ℝ) := by
  by_contra! hspan
  have hs : u+3*(M:ℝ)≤v := by linarith
  have hc := contained_window_card hgood hB hx hxu (hs.trans hv) hcover
  have hsub : marksBetween G u (u+3*(M:ℝ))⊆marksBetween G u v := by
    intro b hb
    obtain ⟨hbG,hbw⟩ := mem_marksBetween.mp hb
    exact mem_marksBetween.mpr ⟨hbG,hbw.1,lt_of_lt_of_le hbw.2 hs⟩
  exact (not_lt_of_ge (hc.trans (Finset.card_le_card hsub))) hfew

/-- Labels capable of fitting their own strict three-step window inside a given span. -/
noncomputable def spanShortLabels (D : Finset ℕ) (u v : ℝ) : Finset ℕ := by
  classical
  exact D.filter (fun a => 3 * (a : ℝ) ≤ v - u)

/-- Divide the cut by the positive ambient scale, without changing which labels
satisfy the weak comparison used in the SMT clause. -/
theorem spanShortLabels_normalized {D : Finset ℕ} {N : ℕ} {u v : ℝ}
    (hN : 0 < N) :
    spanShortLabels D u v = (by
      classical
      exact D.filter (fun a : ℕ => 3 * ((a : ℝ) / N) ≤ (v - u) / N)) := by
  classical
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  ext a
  simp only [spanShortLabels, Finset.mem_filter, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hN']

/-- The actual sliding-cardinality clause of the first-failure model: a span with
at most `j - 1` marks cannot fit the windows of `j` distinct labels when size
`j` is already known good. The weak comparison in `spanShortLabels` is intentional:
a window exactly as long as the span still contains only its interior marks. -/
theorem sliding_span_atMost {D G : Finset ℕ} {j N : ℕ} {x u v : ℝ}
    (hj : 0 < j) (hgood : Good j j) (hD : D ⊆ Finset.Icc 1 N)
    (hx : 1 ≤ x) (hxu : x ≤ u) (hv : v ≤ x + 3 * (N : ℝ))
    (hcover : ∀ a ∈ D, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) →
      a ∣ b → b ∈ G)
    (hfew : (marksBetween G u v).card < j) :
    (spanShortLabels D u v).card ≤ j - 1 := by
  classical
  by_contra! hcount
  have hjcard : j ≤ (spanShortLabels D u v).card := by omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hjcard
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  let M := B.max' hBne
  have hM : M ∈ B := Finset.max'_mem B hBne
  have hmem (a : ℕ) (ha : a ∈ B) : a ∈ D ∧ 3 * (a : ℝ) ≤ v - u := by
    have hh := hBsub ha
    unfold spanShortLabels at hh
    exact Finset.mem_filter.mp hh
  have hB : B ⊆ Finset.Icc 1 M := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hD (hmem a ha).1)).1,
      Finset.le_max' B a ha⟩
  have hgoodB : Good B.card B.card := by rwa [hBcard]
  have hfewB : (marksBetween G u v).card < B.card := hBcard ▸ hfew
  have hbarrier := sliding_span_barrier hgoodB hB hx hxu hv
    (fun a ha => hcover a (hmem a ha).1) hfewB
  exact (not_lt_of_ge (hmem M hM).2) hbarrier

/-- If the original mark budget is exactly (or at most) the cardinality
of a good proper family, every mark survives every contained subwindow
of that family's own scale. -/
theorem contained_window_eq {B G : Finset ℕ} {M N : ℕ} {x y : ℝ}
    (hgood : Good B.card B.card) (hB : B⊆Finset.Icc 1 M)
    (hx : 1≤x) (hxy : x≤y) (hhi : y+3*(M:ℝ)≤x+3*(N:ℝ))
    (hcover : ∀ a∈B,∀ b : ℕ,(b:ℝ)∈Set.Ioo x (x+3*(N:ℝ)) →
      a∣b → b∈G) (hcard : G.card≤B.card) :
    marksBetween G y (y+3*(M:ℝ))=G := by
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    exact (mem_marksBetween.mp hb).1
  · exact hcard.trans (contained_window_card hgood hB hx hxy hhi hcover)

/-- Deleting the largest label in a first failure leaves a good
(q-1)-label family. Both endpoint clearances are then forced, not an
extra heuristic assumption on the geometry. -/
theorem largest_deleted_clearance {A G : Finset ℕ} {M N z : ℕ} {x : ℝ}
    (hmax : N∈A) (hMN : M≤N) (hB : A.erase N⊆Finset.Icc 1 M)
    (hgood : Good (A.card-1) (A.card-1)) (hx : 1≤x)
    (hcover : ∀ a∈A,∀ b : ℕ,(b:ℝ)∈Set.Ioo x (x+3*(N:ℝ)) →
      a∣b → b∈G) (hdef : G.card<A.card) (hz : z∈G) :
    x+3*((N:ℝ)-(M:ℝ))<(z:ℝ) ∧ (z:ℝ)<x+3*(M:ℝ) := by
  let B := A.erase N
  have hc : B.card=A.card-1 := Finset.card_erase_of_mem hmax
  have hg : Good B.card B.card := by rwa [hc]
  have hcoverB : ∀ a∈B,∀ b : ℕ,(b:ℝ)∈Set.Ioo x (x+3*(N:ℝ)) →
      a∣b → b∈G := by
    intro a ha b hb hd
    exact hcover a (Finset.mem_of_mem_erase ha) b hb hd
  have hcard : G.card≤B.card := by omega
  have hMN' : (M:ℝ)≤(N:ℝ) := by exact_mod_cast hMN
  have hleft := contained_window_eq hg hB hx (le_refl x)
    (show x+3*(M:ℝ)≤x+3*(N:ℝ) by linarith) hcoverB hcard
  have hright := contained_window_eq hg hB hx
    (show x≤x+3*((N:ℝ)-(M:ℝ)) by linarith)
    (show (x+3*((N:ℝ)-(M:ℝ)))+3*(M:ℝ)≤x+3*(N:ℝ) by linarith)
    hcoverB hcard
  have hzl : z∈marksBetween G x (x+3*(M:ℝ)) := by rw [hleft]; exact hz
  have hzr : z∈marksBetween G (x+3*((N:ℝ)-(M:ℝ)))
      ((x+3*((N:ℝ)-(M:ℝ)))+3*(M:ℝ)) := by rw [hright]; exact hz
  exact ⟨(mem_marksBetween.mp hzr).2.1,(mem_marksBetween.mp hzl).2.2⟩

/-- A rank distance bounds how many actual marks lie strictly between the two
indexed endpoints. The family may contain either endpoint as an extra point. -/
theorem marksBetween_card_rank {G : Finset ℕ} {m : ℕ}
    {z : Fin m → ℝ} (hz : StrictMono z)
    (hEnum : ∀ b ∈ G, ∃ t, z t = (b : ℝ)) (i k : Fin m) :
    (marksBetween G (z i) (z k)).card ≤ k.val - i.val - 1 := by
  classical
  have hs : ((marksBetween G (z i) (z k)).image (fun b : ℕ => (b : ℝ))) ⊆
      (Finset.Ioo i k).image z := by
    intro w hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hbG, hbw⟩ := mem_marksBetween.mp hb
    obtain ⟨t, ht⟩ := hEnum b hbG
    rw [← ht] at hbw ⊢
    exact Finset.mem_image.mpr ⟨t,
      Finset.mem_Ioo.mpr ⟨hz.lt_iff_lt.mp hbw.1, hz.lt_iff_lt.mp hbw.2⟩, rfl⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_image_of_injective _ hz.injective, Fin.card_Ioo] at hh
  exact hh

/-- The rank-indexed cardinality clause generated by the first-failure solver.
The ambient ordered family may append the two real endpoints as extra points. -/
theorem sliding_rank_atMost {D G : Finset ℕ} {j N m : ℕ} {x : ℝ}
    {z : Fin m → ℝ} (hz : StrictMono z)
    (hEnum : ∀ b ∈ G, ∃ t, z t = (b : ℝ)) {i k : Fin m}
    (hspan : k.val = i.val + j)
    (hj : 0 < j) (hgood : Good j j) (hD : D ⊆ Finset.Icc 1 N)
    (hx : 1 ≤ x) (hxi : x ≤ z i) (hk : z k ≤ x + 3 * (N : ℝ))
    (hcover : ∀ a ∈ D, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) →
      a ∣ b → b ∈ G) :
    (spanShortLabels D (z i) (z k)).card ≤ j - 1 := by
  have hh := marksBetween_card_rank hz hEnum i k
  exact sliding_span_atMost hj hgood hD hx hxi hk hcover (by omega)


end Erdos650Three.FirstFailure

namespace Erdos650FirstFailureDual

noncomputable def owners {α β : Type*} [DecidableEq β]
    (A : Finset α) (menu : α → Finset β) (T : Finset β) : Finset α := by
  classical
  exact A.filter (fun a => ∃ t∈T,t∈menu a)

theorem mem_owners {α β : Type*} [DecidableEq β]
    {A : Finset α} {menu : α → Finset β} {T : Finset β} {a : α} :
    a∈owners A menu T ↔ a∈A ∧ ∃ t∈T,t∈menu a := by
  classical
  unfold owners
  exact Finset.mem_filter

/-- All nonempty mark subsets in a minimal Hall obstruction have at
least one more owner than their own cardinality. -/
theorem dual_owner_cut {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (menu : α → Finset β) (T : Finset β)
    (hdef : (A.biUnion menu).card<A.card)
    (hproper : ∀ B⊆A,B≠A → B.card≤(B.biUnion menu).card)
    (hT : T⊆A.biUnion menu) (hne : T.Nonempty) :
    T.card+1≤(owners A menu T).card := by
  classical
  let O := owners A menu T
  let B := A \ O
  have hOA : O⊆A := fun a ha => (mem_owners.mp ha).1
  have hBA : B⊆A := Finset.sdiff_subset
  have hBne : B≠A := by
    obtain ⟨t,ht⟩ := hne
    obtain ⟨a,ha,htm⟩ := Finset.mem_biUnion.mp (hT ht)
    have haO : a∈O := mem_owners.mpr ⟨ha,t,ht,htm⟩
    intro he
    have haB : a∈B := by rw [he]; exact ha
    exact (Finset.mem_sdiff.mp haB).2 haO
  have hsub : B.biUnion menu⊆(A.biUnion menu)\T := by
    intro t ht
    obtain ⟨a,ha,htm⟩ := Finset.mem_biUnion.mp ht
    have haA := (Finset.mem_sdiff.mp ha).1
    have haO := (Finset.mem_sdiff.mp ha).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a,haA,htm⟩,?_⟩
    intro htT
    exact haO (mem_owners.mpr ⟨haA,t,htT,htm⟩)
  have hb := (hproper B hBA hBne).trans (Finset.card_le_card hsub)
  have hba : B.card+O.card=A.card := Finset.card_sdiff_add_card_eq_card hOA
  have ht := Finset.card_sdiff_add_card_eq_card hT
  change B.card≤((A.biUnion menu)\T).card at hb
  change T.card+1≤O.card
  omega

end Erdos650FirstFailureDual

#print axioms Erdos650Three.FirstFailure.good_at_max_iff
#print axioms Erdos650Three.FirstFailure.contained_window_card
#print axioms Erdos650Three.FirstFailure.sliding_span_barrier
#print axioms Erdos650Three.FirstFailure.sliding_span_atMost
#print axioms Erdos650Three.FirstFailure.spanShortLabels_normalized
#print axioms Erdos650Three.FirstFailure.contained_window_eq
#print axioms Erdos650Three.FirstFailure.largest_deleted_clearance
#print axioms Erdos650FirstFailureDual.dual_owner_cut

#print axioms Erdos650Three.FirstFailure.marksBetween_card_rank
#print axioms Erdos650Three.FirstFailure.sliding_rank_atMost

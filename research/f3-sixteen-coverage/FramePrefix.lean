/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import CertificateTrees

set_option autoImplicit false

namespace PacketSixteen

variable {x : ℕ → ℤ} {n L H : ℕ} {s : Bool} {S P : Family}

/-- Unlike Clash, a frame rejection may depend on the window walls. -/
def FrameReject (n L H : ℕ) (s : Bool) (P : Family) : Prop :=
  ∀ x : ℕ → ℤ, Model x n L H s P → False

theorem Model.restrict (h : Model x n L H s S) (sub : P ⊆ S) : Model x n L H s P :=
  ⟨h.frame, fun b hb => h.blocks b (sub hb),
    fun a ha b hb => h.unique a (sub ha) b (sub hb)⟩

theorem FrameReject.mono (r : FrameReject n L H s P) (sub : P ⊆ S) :
    FrameReject n L H s S :=
  fun x h => r x (h.restrict sub)

theorem FrameReject.of_clash (c : Clash n P) : FrameReject n L H s P :=
  fun _ m => m.noClash c

/-- The four-hit row's span from its first to third rank reaches from
the left band to the anchored 2N wall. That span is the other row's step. -/
theorem anchored_two_row_cut {a b c d z : ℕ}
    (p : Block.mk a b c b c d ∈ P) (q : Block.mk z b d z b d ∈ P)
    (atWall : c = H-1) : FrameReject n L H true P := by
  intro x m
  obtain ⟨u, ru⟩ := m.blocks _ p
  obtain ⟨v, rv⟩ := m.blocks _ q
  have left : a < L := ru.shape.1
  have nL := m.frame.sizes
  have la := m.frame.le (show a ≤ L-1 by omega) (show L-1 < n by omega)
  have wa := (m.frame.anchors rfl).2
  rw [← atWall] at wa
  have eu := ru.ap
  have ev := rv.ap
  have cap := rv.step.2.2 rfl
  change x b - x a = u ∧ x c - x b = u ∧
    x c - x b = u ∧ x d - x c = u at eu
  change x b - x z = v ∧ x d - x b = v ∧
    x b - x z = v ∧ x d - x b = v at ev
  have wall := m.frame.cuts.1
  omega

/-- The three-row configuration forces the last row's step to span
strictly more than a whole N between the two outer bands. -/
theorem two_wall_three_row_cut {a b c d e f g : ℕ}
    (p : Block.mk a e g a e g ∈ P) (q : Block.mk b c e c e f ∈ P)
    (r : Block.mk d c g d c g ∈ P) : FrameReject n L H s P := by
  intro x m
  obtain ⟨u, ru⟩ := m.blocks _ p
  obtain ⟨v, rv⟩ := m.blocks _ q
  obtain ⟨w, rw'⟩ := m.blocks _ r
  have left : a < L := ru.shape.1
  have right : H ≤ f := rv.shape.2.2.2.2.1
  have fn : f < n := rv.shape.2.2.2.2.2.1
  have nL := m.frame.sizes
  have la := m.frame.le (show a ≤ L-1 by omega) (show L-1 < n by omega)
  have rf := m.frame.le right fn
  have walls := m.frame.cuts
  have eu := ru.ap
  have ev := rv.ap
  have ew := rw'.ap
  have cap := rw'.step.2.1
  change x e - x a = u ∧ x g - x e = u ∧
    x e - x a = u ∧ x g - x e = u at eu
  change x c - x b = v ∧ x e - x c = v ∧
    x e - x c = v ∧ x f - x e = v at ev
  change x c - x d = w ∧ x g - x c = w ∧
    x c - x d = w ∧ x g - x c = w at ew
  omega

open WindowBudget Finset

/-- If there are at most as many colors as rows still needed, every color
must be used unless the candidate already clashes. -/
theorem Search.hits_frame_color {n L H T c : ℕ} {s : Bool} {S P U : Family} {x : ℕ → ℤ}
    (model : Model x n L H s S) (search : Search n L H s T S)
    (hp : P ⊆ S) (hu : S \ P ⊆ U)
    (col : Block → Fin c) (j : Fin c)
    (separate : ∀ a ∈ U, ∀ b ∈ U, Edge a b → col a = col b →
      FrameReject n L H s (insert a (insert b P)))
    (tight : P.card + c ≤ T) :
    ∃ b ∈ S \ P, col b = j := by
  have inj : Set.InjOn col (S \ P : Family) := by
    intro a ha b hb eq
    by_contra ne
    change a ∈ S \ P at ha
    change b ∈ S \ P at hb
    have sa := (mem_sdiff.mp ha).1
    have sb := (mem_sdiff.mp hb).1
    exact ((separate a (hu ha) b (hu hb) (search.edge sa sb ne) eq).mono
      (insert_subset sa (insert_subset sb hp))) x model
  have hs := card_sdiff_add_card_eq_card hp
  have hcS := search.count
  have allColors : (S \ P).image col = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_fin, card_image_of_injOn inj]
    omega
  exact mem_image.mp (by rw [allColors]; exact mem_univ j)

/-- Branch over only one chosen color class. For each possible row in it,
a child certificate may discard incompatible rows and additional proved
clashes. There is no branch omitting the whole color class. -/
theorem Search.frame_color_sound {n L H T c : ℕ} {s : Bool} {S P U : Family} {x : ℕ → ℤ}
    (model : Model x n L H s S) (search : Search n L H s T S)
    (hp : P ⊆ S) (hu : S \ P ⊆ U)
    (col : Block → Fin c) (j : Fin c)
    (separate : ∀ a ∈ U, ∀ b ∈ U, Edge a b → col a = col b →
      FrameReject n L H s (insert a (insert b P)))
    (tight : P.card + c ≤ T)
    (children : ∀ b ∈ U, col b = j → ∃ V : Family,
      (∀ a ∈ U.erase b, Edge a b → a ∉ V → FrameReject n L H s (insert a (insert b P))) ∧
      (insert b P ⊆ S → S \ insert b P ⊆ V → False)) :
    False := by
  obtain ⟨b, hb, color⟩ := search.hits_frame_color model hp hu col j separate tight
  have sb := (mem_sdiff.mp hb).1
  obtain ⟨V, cut, tree⟩ := children b (hu hb) color
  apply tree (insert_subset sb hp)
  intro a ha
  obtain ⟨sa, notInsert⟩ := mem_sdiff.mp ha
  have ne : a ≠ b := fun e => notInsert (e ▸ mem_insert_self b P)
  have na : a ∉ P := fun h => notInsert (mem_insert_of_mem h)
  have au := hu (mem_sdiff.mpr ⟨sa, na⟩)
  by_contra miss
  exact ((cut a (mem_erase.mpr ⟨ne, au⟩) (search.edge sa sb ne) miss).mono
    (insert_subset sa (insert_subset sb hp))) x model

/-- A coverage tree can mix existing checked subtrees and tight-color pivots. -/
inductive FrameTree (n T L H : ℕ) (s : Bool) : Family → Family → Prop where
  | ordinary {P U : Family} : Refute n T P U → FrameTree n T L H s P U
  | frame {P U : Family} : FrameReject n L H s P → FrameTree n T L H s P U
  | split {P U V : Family} (b : Block) (hb : b ∈ U)
      (cut : ∀ a ∈ U.erase b, Edge a b → a ∉ V → FrameReject n L H s (insert a (insert b P)))
      (skip : FrameTree n T L H s P (U.erase b))
      (pick : FrameTree n T L H s (insert b P) V) : FrameTree n T L H s P U
  | tight {P U : Family} {c : ℕ} (col : Block → Fin c) (j : Fin c)
      (V : Block → Family)
      (separate : ∀ a ∈ U, ∀ b ∈ U, Edge a b → col a = col b →
        FrameReject n L H s (insert a (insert b P)))
      (budget : P.card + c ≤ T)
      (cuts : ∀ b ∈ U, col b = j → ∀ a ∈ U.erase b, Edge a b → a ∉ V b →
        FrameReject n L H s (insert a (insert b P)))
      (children : ∀ b ∈ U, col b = j → FrameTree n T L H s (insert b P) (V b)) :
      FrameTree n T L H s P U

theorem FrameTree.sound {n T L H : ℕ} {s : Bool} {P U S : Family} {x : ℕ → ℤ}
    (cert : FrameTree n T L H s P U) (search : Search n L H s T S)
    (hp : P ⊆ S) (hu : S \ P ⊆ U) (model : Model x n L H s S) : False := by
  induction cert with
  | ordinary t => exact model.noClash (t.sound search hp hu)
  | frame r => exact r x (model.restrict hp)
  | @split P U V b hb cut _ _ ihSkip ihPick =>
    by_cases sb : b ∈ S
    · apply ihPick (insert_subset sb hp)
      intro a ha
      obtain ⟨sa, notInsert⟩ := mem_sdiff.mp ha
      have ne : a ≠ b := fun e => notInsert (e ▸ mem_insert_self b P)
      have na : a ∉ P := fun h => notInsert (mem_insert_of_mem h)
      have au := hu (mem_sdiff.mpr ⟨sa, na⟩)
      by_contra miss
      exact ((cut a (mem_erase.mpr ⟨ne, au⟩) (search.edge sa sb ne) miss).mono
        (insert_subset sa (insert_subset sb hp))) x model
    · apply ihSkip hp
      intro a ha
      exact mem_erase.mpr ⟨fun h => sb (h ▸ (mem_sdiff.mp ha).1), hu ha⟩
  | tight col j V sep budget cuts _ ih =>
    exact search.frame_color_sound model hp hu col j sep budget
      (fun b hb ec => ⟨V b, cuts b hb ec, fun h₁ h₂ => ih b hb ec h₁ h₂⟩)

/-- This forest has the same root obligations as the original forest. -/
def FrameForest : Prop :=
  ∀ n L H : ℕ, n ≤ 15 → 0 < L → L < H → H < n →
    ∀ s : Bool, let T := if s then n else n+1
    T ≤ L * (H-L-(if s then 1 else 0)) → T ≤ (H-L)*(n-H) →
    ∃ U : Family, (∀ b, Shape n L H s b → b ∈ U) ∧ FrameTree n T L H s ∅ U

def FrameCoverage : Prop :=
  ∀ n L H : ℕ, n ≤ 15 → 0 < L → L < H → H < n →
    ∀ (s : Bool) (S : Family) (x : ℕ → ℤ),
      Search n L H s (if s then n else n+1) S → Model x n L H s S → False

theorem frame_forest_coverage (trees : FrameForest) : FrameCoverage := by
  intro n L H hn l m r s S x h model
  obtain ⟨U,pool,tree⟩ := trees n L H hn l m r s h.cellCaps.1 h.cellCaps.2
  apply tree.sound h (Finset.empty_subset _) ?_ model
  intro b hb
  exact pool b (h.shape b (Finset.mem_sdiff.mp hb).1)

theorem deficit_with_frame {k N : ℤ} {D : Marks} (size : D.card ≤ 16) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N)
    (bad : (D.biUnion (Multiples k N)).card < D.card) :
    ∃ n L H, n ≤ 15 ∧ 0 < L ∧ L < H ∧ H < n ∧
      ∃ (s : Bool) (S : Family), Search n L H s (if s then n else n+1) S ∧ (∃ x, Model x n L H s S) := by
  let A := D.biUnion (Multiples k N)
  let n := A.card
  change n < D.card at bad
  have small : n ≤ 15 := by omega
  have inside : A ⊆ Ioo k (k+3*N) := by
    intro z hz
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp ha).1
  obtain ⟨B,sub,sizeB⟩ := exists_subset_card_eq (show n+1 ≤ D.card by omega)
  have covers (a : ℤ) (ha : a ∈ B) (z : ℤ) (dvd : a ∣ z)
      (lo : k < z) (hi : z < k+3*N) : z ∈ A :=
    mem_biUnion.mpr ⟨a,sub ha,mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,dvd⟩⟩
  suffices aux : ∃ (s : Bool) (E : Marks), Data k N E A ∧ E.Nonempty ∧
      E.card = (if s then n else n+1) ∧ (s = true → N ∉ E) ∧
      (s = true → k+N ∈ A ∧ k+2*N ∈ A) by
    obtain ⟨s,E,d,p,sz,remN,anc⟩ := aux
    obtain ⟨x,L,H,r⟩ := rankWindow d p inside rfl small (by change n ≤ _; split_ifs at sz <;> omega) remN anc
    obtain ⟨S,c,u⟩ := r.model
    have t : Search n L H s E.card S :=
      ⟨c,u.candidate.uniqueL,u.candidate.uniqueR,u.candidate.shape,
        fun _ _ _ _ _ _ a b => (u.candidate.order _ _ _ (.inl a) _ _ _ (.inl b)).1⟩
    rw [sz] at t
    exact ⟨n,L,H,small,r.frame.sizes.1,r.frame.sizes.2.1,r.frame.sizes.2.2,s,S,t,⟨x,u⟩⟩
  by_cases exc : N ∈ B ∧ N ∣ k
  · have np := (bound N (sub exc.1)).1
    have an : k+N ∈ A ∧ k+2*N ∈ A :=
      ⟨covers _ exc.1 _ (Int.dvd_add exc.2 (dvd_refl N)) (by omega) (by omega),
       covers _ exc.1 _ (Int.dvd_add exc.2 (Int.dvd_mul_left _ _)) (by omega) (by omega)⟩
    have pos : 0 < n := card_pos.mpr ⟨_,an.1⟩
    have sz : (B.erase N).card = n := by rw [card_erase_of_mem exc.1,sizeB]; omega
    refine ⟨true,B.erase N,⟨?_,?_,?_⟩,card_pos.mp (sz.symm ▸ pos),sz,fun _ => notMem_erase _ _,fun _ => an⟩
    · exact fun a ha => bound a (sub (mem_of_mem_erase ha))
    · exact fun h => (notMem_erase _ _ h).elim
    · exact fun a ha => covers a (mem_of_mem_erase ha)
  · exact ⟨false,B,⟨fun a ha => bound a (sub ha),fun h e => exc ⟨h,e⟩,covers⟩,
      card_pos.mp (by omega),sizeB,by simp,by simp⟩

theorem matching_of_frame_coverage (h : FrameCoverage) (k N : ℤ) (D : Marks)
    (size : D.card ≤ 16) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N) :
    ∃ f : D → ℤ, Function.Injective f ∧
      ∀ a : D, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a := by
  let t : D → Marks := fun a => Multiples k N a.val
  have hall (U : Finset D) : U.card ≤ (U.biUnion t).card := by
    let B := U.image Subtype.val
    have sub : B ⊆ D := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact b.property
    have eq : B.biUnion (Multiples k N) = U.biUnion t := by
      ext z
      simp [B,t]
    have card : B.card = U.card := card_image_of_injective _ Subtype.val_injective
    by_contra! w
    rw [←eq,←card] at w
    obtain ⟨n,L,H,hn,lp,lh,hr,s,S,r,c⟩ :=
      deficit_with_frame ((card_le_card sub).trans size) (fun a ha => bound a (sub ha)) w
    obtain ⟨x, model⟩ := c
    exact h n L H hn lp lh hr s S x r model
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨f,inj,fun a => ?_⟩
  obtain ⟨v,d⟩ := mem_filter.mp (hf a)
  exact ⟨(mem_Ioo.mp v).1,(mem_Ioo.mp v).2,d⟩


end PacketSixteen

namespace SixteenApex
open Erdos650Three Finset

theorem good_of_frame_coverage (cover : PacketSixteen.FrameCoverage) {m : ℕ} (hm : m ≤ 16) :
    Good m m := by
  classical
  intro N A hA size x hx
  let D : Finset ℤ := A.image (fun a : ℕ => (a : ℤ))
  have castInj : Function.Injective (fun a : ℕ => (a : ℤ)) := by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    omega
  have ds : D.card = m := (card_image_of_injective _ castInj).trans size
  have bd (a : ℤ) (ha : a ∈ D) : 0 < a ∧ a ≤ (N : ℤ) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨l,r⟩ := mem_Icc.mp (hA hv)
    omega
  let k : ℤ := ⌊x⌋
  have lo : (k : ℝ) ≤ x := Int.floor_le x
  have hi : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have kp : 1 ≤ k := Int.le_floor.mpr (by simpa using hx)
  obtain ⟨f,inj,hf⟩ := PacketSixteen.matching_of_frame_coverage cover k N D (by omega) bd
  let e : Fin m ≃ D := (Fintype.equivFinOfCardEq (show Fintype.card D = m by rw [Fintype.card_coe,ds])).symm
  have pos (i : Fin m) := (bd _ (e i).property).1
  have fp (i : Fin m) : 0 < f (e i) := by have := (hf (e i)).1; omega
  refine ⟨fun i => (e i).val.toNat,fun i => (f (e i)).toNat,?_,?_,?_,?_,?_⟩
  · intro i j he
    apply e.injective
    apply Subtype.ext
    have := pos i
    have := pos j
    dsimp only at he
    omega
  · intro i j he
    apply e.injective
    apply inj
    have := fp i
    have := fp j
    dsimp only at he
    omega
  · intro i
    obtain ⟨v,hv,eq⟩ := mem_image.mp (e i).property
    change (e i).val.toNat ∈ A
    change (v : ℤ) = (e i).val at eq
    rw [←eq,Int.toNat_natCast]
    exact hv
  · intro i
    have p := fp i
    obtain ⟨l,r,_⟩ := hf (e i)
    have left : (k : ℝ)+1 ≤ ((f (e i)).toNat : ℝ) := by
      exact_mod_cast (show k+1 ≤ ((f (e i)).toNat : ℤ) by omega)
    have right : ((f (e i)).toNat : ℝ) < (k : ℝ)+3*N := by
      exact_mod_cast (show ((f (e i)).toNat : ℤ) < k+3*N by omega)
    exact ⟨hi.trans_le left,right.trans_le (by linarith)⟩
  · intro i
    have p := pos i
    have q := fp i
    have dvd : (((e i).val.toNat : ℕ) : ℤ) ∣ (((f (e i)).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg p.le,Int.toNat_of_nonneg q.le]
      exact (hf (e i)).2.2
    exact_mod_cast dvd

theorem exact_of_frame_coverage (cover : PacketSixteen.FrameCoverage) {m : ℕ} (hm : m ≤ 16) :
    f3 m = m := by
  refine le_antisymm (f3_le m) ?_
  exact le_csSup (show BddAbove {r : ℕ | Good m r} from
    ⟨m,fun _ hr => good_le hr⟩) (good_of_frame_coverage cover hm)

theorem first_failure_of_frame_coverage (cover : PacketSixteen.FrameCoverage) :
    IsLeast {m : ℕ | f3 m < m} 17 := by
  refine ⟨f3_seventeen_lt,?_⟩
  intro m h
  change f3 m < m at h
  by_contra! low
  exact h.ne (exact_of_frame_coverage cover (by omega))

theorem first_failure_of_frame_forest (t : PacketSixteen.FrameForest) :
    IsLeast {m : ℕ | f3 m < m} 17 :=
  first_failure_of_frame_coverage (PacketSixteen.frame_forest_coverage t)

end SixteenApex

#print axioms PacketSixteen.anchored_two_row_cut
#print axioms PacketSixteen.two_wall_three_row_cut

#print axioms PacketSixteen.frame_forest_coverage
#print axioms SixteenApex.first_failure_of_frame_forest

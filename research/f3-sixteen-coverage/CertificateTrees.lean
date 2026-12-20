import SixteenApex
import WidthControl
import RankLifting
import TrianglePruning
import Mathlib.Data.Finset.Range
import Mathlib.Order.Interval.Finset.Nat
set_option autoImplicit false
namespace PacketSixteen
open Finset

theorem Equal.mono {S T : Family} (h : S ⊆ T) {i j a b : ℕ}
    (e : Equal S i j a b) : Equal T i j a b := by
  induction e with
  | refl i j => exact .refl i j
  | ap ht =>
    obtain ⟨u, hu, ht⟩ := ht
    exact .ap ⟨u, h hu, ht⟩
  | paired hu => exact .paired (h hu)
  | fourth hu lt => exact .fourth (h hu) lt
  | symm _ ih => exact .symm ih
  | trans _ _ e f => exact .trans e f
  | swap _ ih => exact .swap ih
  | add _ _ e f => exact .add e f
  | cross _ _ e f => exact .cross e f
  | half _ _ _ e f g => exact .half e f g

theorem Shorter.mono {S T : Family} (h : S ⊆ T) {n i j a b : ℕ}
    (e : Shorter n S i j a b) : Shorter n T i j a b := by
  induction e with
  | width u v => exact .width (h u) (h v)
  | nested u v w l r => exact .nested u v w l r
  | move u _ v ih => exact .move (u.mono h) ih (v.mono h)
  | swap _ ih => exact .swap ih
  | chain _ _ p q => exact .chain p q
  | add _ _ p q => exact .add p q
  | half u v _ ih => exact .half (u.mono h) (v.mono h) ih

theorem Clash.mono {S T : Family} (h : S ⊆ T) {n : ℕ}
    (c : Clash n S) : Clash n T := by
  cases c with
  | linear cert => exact .linear fun x mono eqs => cert x mono (fun b hb => eqs b (h hb))
  | cycle e => exact .cycle (e.mono h)
  | nested e u v w l r => exact .nested (e.mono h) u v w l r
  | left e f g ne =>
    obtain ⟨a, ha, fa⟩ := f
    obtain ⟨b, hb, gb⟩ := g
    exact .left (e.mono h) ⟨a, h ha, fa⟩ ⟨b, h hb, gb⟩ ne
  | right e f g ne =>
    obtain ⟨a, ha, fa⟩ := f
    obtain ⟨b, hb, gb⟩ := g
    exact .right (e.mono h) ⟨a, h ha, fa⟩ ⟨b, h hb, gb⟩ ne
  | steps hb hd ne forced =>
    exact .steps (h hb) (h hd) ne fun x eqs => forced x fun c hc => eqs c (h hc)

/-- One of the endpoint triples of a block, represented as three ranks. -/
def Endpoint (a : Block) (i t j : ℕ) : Prop :=
  (a.i=i ∧ a.u=t ∧ a.t=j) ∨ (a.s=i ∧ a.v=t ∧ a.j=j)

/-- Compatibility checks the two cut cells and order on all four pairs of endpoint triples. -/
def Edge (a b : Block) : Prop :=
  (a.i,a.u) ≠ (b.i,b.u) ∧ (a.v,a.j) ≠ (b.v,b.j) ∧
    (∀ i t j i' t' j', Endpoint a i t j → Endpoint b i' t' j' →
      Ordered i t j i' t' j' ∧ Ordered i' t' j' i t j)

theorem Search.edge {n L H T : ℕ} {s : Bool} {S : Family}
    (h : Search n L H s T S) {a b : Block} (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
    Edge a b := by
  refine ⟨fun e => ne (h.uniqueL a ha b hb (congrArg Prod.fst e) (congrArg Prod.snd e)),
    fun e => ne (h.uniqueR a ha b hb (congrArg Prod.fst e) (congrArg Prod.snd e)), ?_⟩
  intro i t j i' t' j' ea eb
  have ta : Triple S i t j := ⟨a, ha, ea⟩
  have tb : Triple S i' t' j' := ⟨b, hb, eb⟩
  exact ⟨h.order _ _ _ _ _ _ ta tb, h.order _ _ _ _ _ _ tb ta⟩

/-- Sound rules for certificates. The branching order and coloring are untrusted data;
a caller must supply every branch or an actual coloring/contradiction proof. -/
inductive Refute (n T : ℕ) : Family → Family → Prop where
  | clash {P U : Family} : Clash n P → Refute n T P U
  | color {P U : Family} {c : ℕ} (col : Block → Fin c) :
      (∀ a ∈ U, ∀ b ∈ U, Edge a b → col a = col b → Clash n (insert a (insert b P))) →
      P.card + c < T → Refute n T P U
  | prune {P U V : Family} (cut : ∀ a ∈ U, a ∉ V → Clash n (insert a P)) :
      Refute n T P V → Refute n T P U
  | split {P U V : Family} (b : Block) (hb : b ∈ U)
      (hV : ∀ a ∈ U.erase b, Edge a b → a ∈ V) :
      Refute n T P (U.erase b) →
      Refute n T (insert b P) V →
      Refute n T P U

/-- A generator can thin the include-branch adjacency list with proved
clashes (including arithmetic pair or prefix tests), not only old edges. -/
theorem Refute.split_with_clashes {n T : ℕ} {P U V : Family}
    (b : Block) (hb : b ∈ U)
    (cut : ∀ a ∈ U.erase b, Edge a b → a ∉ V → Clash n (insert a (insert b P)))
    (skip : Refute n T P (U.erase b)) (pick : Refute n T (insert b P) V) :
    Refute n T P U := by
  classical
  let W := (U.erase b).filter (fun a => Edge a b)
  refine .split b hb (V := W) (fun a ha e => mem_filter.mpr ⟨ha,e⟩) skip ?_
  apply Refute.prune ?_ pick
  intro a ha hv
  obtain ⟨ha,e⟩ := mem_filter.mp ha
  exact cut a ha e hv

theorem Refute.sound {n L H T : ℕ} {s : Bool} {P U S : Family}
    (cert : Refute n T P U) (search : Search n L H s T S)
    (hp : P ⊆ S) (hu : S \ P ⊆ U) : Clash n S := by
  induction cert with
  | clash c => exact c.mono hp
  | @prune P U V cut _ ih =>
    by_contra bad
    apply bad
    apply ih hp
    intro a ha
    by_contra miss
    exact bad ((cut a (hu ha) miss).mono (insert_subset (mem_sdiff.mp ha).1 hp))
  | @color P U c col hc bound =>
    by_contra bad
    have Hc : (S \ P).card ≤ c := by
      have inj : Set.InjOn col (S \ P : Family) := by
        intro a ha b hb eq
        by_contra ne
        change a ∈ S \ P at ha
        change b ∈ S \ P at hb
        have as' := (mem_sdiff.mp ha).1
        have bs := (mem_sdiff.mp hb).1
        exact bad ((hc a (hu ha) b (hu hb) (search.edge as' bs ne) eq).mono
          (insert_subset as' (insert_subset bs hp)))
      rw [← card_image_of_injOn inj]
      exact (card_le_card (subset_univ _)).trans_eq (card_univ.trans (Fintype.card_fin c))
    have hcard := card_sdiff_add_card_eq_card hp
    have hcS := search.count
    omega
  | @split P U V b hb hV no yes ihNo ihYes =>
    by_cases hbs : b ∈ S
    · apply ihYes (insert_subset hbs hp)
      intro a ha
      obtain ⟨has, hn⟩ := mem_sdiff.mp ha
      have ne : a ≠ b := fun h => hn (h ▸ mem_insert_self b P)
      have haP : a ∉ P := fun h => hn (mem_insert_of_mem h)
      exact hV a (mem_erase.mpr ⟨ne, hu (mem_sdiff.mpr ⟨has, haP⟩)⟩) (search.edge has hbs ne)
    · apply ihNo hp
      intro a ha
      exact mem_erase.mpr ⟨fun h => hbs (h ▸ (mem_sdiff.mp ha).1), hu ha⟩

theorem Search.cellCaps {n L H T : ℕ} {s : Bool} {S : Family}
    (h : Search n L H s T S) :
    T ≤ L * (H - L - (if s then 1 else 0)) ∧ T ≤ (H - L) * (n - H) := by
  have li : Set.InjOn (fun b : Block => (b.i,b.u)) S := by
    intro a ha b hb e
    exact h.uniqueL a ha b hb (congrArg Prod.fst e) (congrArg Prod.snd e)
  have ri : Set.InjOn (fun b : Block => (b.v,b.j)) S := by
    intro a ha b hb e
    exact h.uniqueR a ha b hb (congrArg Prod.fst e) (congrArg Prod.snd e)
  have lp : S.image (fun b => (b.i,b.u)) ⊆
      (range L) ×ˢ (Ico L (H - (if s then 1 else 0))) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have ⟨i,u,uv,v,_,_,align,_⟩ := h.shape b hb
    apply mem_product.mpr
    refine ⟨mem_range.mpr i,mem_Ico.mpr ⟨u,?_⟩⟩
    cases s <;> simp_all <;> omega
  have rp : S.image (fun b => (b.v,b.j)) ⊆ (Ico L H) ×ˢ (Ico H n) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have ⟨_,u,uv,v,j,jn,_,_⟩ := h.shape b hb
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨u.trans uv,v⟩,mem_Ico.mpr ⟨j,jn⟩⟩
  have hl := card_le_card lp
  have hr := card_le_card rp
  rw [card_image_of_injOn li, h.count, card_product, card_range, Nat.card_Ico] at hl
  rw [card_image_of_injOn ri, h.count, card_product, Nat.card_Ico, Nat.card_Ico] at hr
  rw [Nat.sub_sub, Nat.add_comm, ← Nat.sub_sub] at hl
  exact ⟨hl,hr⟩



/-- A finite proof tree per profile remaining after both cut capacities.
An over-approximation of the vertex pool suffices. -/
def Forest : Prop :=
  ∀ n L H : ℕ, n ≤ 15 → 0 < L → L < H → H < n →
    ∀ s : Bool, let T := if s then n else n+1
    T ≤ L * (H-L-(if s then 1 else 0)) → T ≤ (H-L)*(n-H) →
    ∃ U : Family, (∀ b, Shape n L H s b → b ∈ U) ∧ Refute n T ∅ U

/-- A stored core may first be embedded into the window ranks, then used
as a clash leaf as soon as its rows are present in the prefix. -/
theorem Refute.of_rank_template {n m T : ℕ} {C P U : Family} {f : ℕ → ℕ}
    (hf : StrictMono f) (bounds : ∀ k < n, f k < m)
    (core : Clash n C) (inside : Family.reindex f C ⊆ P) :
    Refute m T P U :=
  .clash ((core.reindex hf bounds).mono inside)

/-- A triangle can prune an entire branch, not just reject a complete family. -/
theorem Refute.of_triangle {m T : ℕ} {P U : Family} {f : ℕ → ℕ}
    (hf : StrictMono f) (bounds : ∀ k < 8, f k < m)
    (inside : Family.reindex f triangleRows ⊆ P) : Refute m T P U :=
  .of_rank_template hf bounds triangleRows_clash inside

/-- A concrete branch can be pruned before inspecting any other blocks. -/
theorem prune_width {P U : Family} {T : ℕ}
    (p : Block.mk 2 5 10 2 5 10 ∈ P)
    (q : Block.mk 3 5 8 5 8 10 ∈ P)
    (f : Block.mk 2 8 12 2 8 12 ∈ P)
    (rest : Refute 15 T P U) : Refute 15 T P (insert (Block.mk 4 7 10 4 7 10) U) := by
  refine Refute.prune ?_ rest
  intro a ha miss
  obtain rfl := (mem_insert.mp ha).resolve_right miss
  exact control_core (mem_insert_of_mem p) (mem_insert_of_mem q)
    (mem_insert_of_mem f) (mem_insert_self _ _)

theorem forest_coverage (trees : Forest) : Coverage := by
  intro n L H hn l m r s S h
  obtain ⟨U,pool,tree⟩ := trees n L H hn l m r s h.cellCaps.1 h.cellCaps.2
  apply tree.sound h (empty_subset _)
  intro b hb
  exact pool b (h.shape b (mem_sdiff.mp hb).1)

theorem first_failure_of_forest (trees : Forest) :
    IsLeast {m : ℕ | Erdos650Three.f3 m < m} 17 :=
  SixteenApex.first_failure_of_coverage (forest_coverage trees)

end PacketSixteen
#print axioms PacketSixteen.prune_width
#print axioms PacketSixteen.Shorter.mono
#print axioms PacketSixteen.Refute.sound
#print axioms PacketSixteen.Search.cellCaps
#print axioms PacketSixteen.forest_coverage
#print axioms PacketSixteen.first_failure_of_forest
#print axioms PacketSixteen.Refute.of_rank_template

#print axioms PacketSixteen.Refute.split_with_clashes

#print axioms PacketSixteen.Refute.of_triangle

import Window16
set_option autoImplicit false
namespace PacketRanks
open Finset

theorem Equal.mono {S T : Family} (h : S ⊆ T) {i j a b : ℕ}
    (e : Equal S i j a b) : Equal T i j a b := by
  induction e with
  | refl i j => exact .refl i j
  | ap ht =>
    obtain ⟨u, hu, ht⟩ := ht
    exact .ap ⟨u, h hu, ht⟩
  | paired hu => exact .paired (h hu)
  | symm _ ih => exact .symm ih
  | trans _ _ e f => exact .trans e f
  | swap _ ih => exact .swap ih
  | add _ _ e f => exact .add e f
  | cross _ _ e f => exact .cross e f
  | half _ _ _ e f g => exact .half e f g

theorem Clash.mono {S T : Family} (h : S ⊆ T) {n : ℕ}
    (c : Clash n S) : Clash n T := by
  cases c with
  | nested e u v w l r => exact .nested (e.mono h) u v w l r
  | left e f g ne =>
    obtain ⟨a, ha, fa⟩ := f
    obtain ⟨b, hb, gb⟩ := g
    exact .left (e.mono h) ⟨a, h ha, fa⟩ ⟨b, h hb, gb⟩ ne
  | right e f g ne =>
    obtain ⟨a, ha, fa⟩ := f
    obtain ⟨b, hb, gb⟩ := g
    exact .right (e.mono h) ⟨a, h ha, fa⟩ ⟨b, h hb, gb⟩ ne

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
      (∀ a ∈ U, ∀ b ∈ U, Edge a b → col a ≠ col b) →
      P.card + c < T → Refute n T P U
  | split {P U V : Family} (b : Block) (hb : b ∈ U)
      (hV : ∀ a ∈ U.erase b, Edge a b → a ∈ V) :
      Refute n T P (U.erase b) →
      Refute n T (insert b P) V →
      Refute n T P U

theorem Refute.sound {n L H T : ℕ} {s : Bool} {P U S : Family}
    (cert : Refute n T P U) (search : Search n L H s T S)
    (hp : P ⊆ S) (hu : S \ P ⊆ U) : Clash n S := by
  induction cert with
  | clash c => exact c.mono hp
  | @color P U c col hc bound =>
    have Hc : (S \ P).card ≤ c := by
      have inj : Set.InjOn col (S \ P : Family) := by
        intro a ha b hb eq
        by_contra ne
        change a ∈ S \ P at ha
        change b ∈ S \ P at hb
        apply hc a (hu ha) b (hu hb) (search.edge (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ne) eq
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

end PacketRanks

#print axioms PacketRanks.Clash.mono
#print axioms PacketRanks.Search.edge
#print axioms PacketRanks.Refute.sound

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650.SupportTree
open Finset

/-- The complete row neighborhood of a mark subset. -/
def touches (S : Finset ℕ) (t : ℕ → Finset ℕ) (U : Finset ℕ) : Finset ℕ :=
  S.filter fun a => ∃ b ∈ U, b ∈ t a

/-- Dual minimal-deficiency conditions from unsolved-math-lab #151.
We keep an explicit mark inventory G; no normalized divisibility is assumed. -/
def StrictExpansion (S G : Finset ℕ) (t : ℕ → Finset ℕ) : Prop :=
  S.card = G.card+1 ∧
    ∀ U : Finset ℕ, U⊆G → U.Nonempty → U.card+1≤(touches S t U).card

/-- A rank-oriented support tree: every mark labels one parent-child edge;
every nonroot row is the child of exactly one edge. Both endpoints support
the SAME original mark. Rank descent rules out all directed cycles. -/
structure Rooted (S G : Finset ℕ) (t : ℕ → Finset ℕ) (root : ℕ) where
  child : ℕ → ℕ
  parent : ℕ → ℕ
  rank : ℕ → ℕ
  root_mem : root ∈ S
  child_inj : Set.InjOn child (G : Set ℕ)
  child_image : G.image child = S.erase root
  child_support : ∀ b ∈ G, b ∈ t (child b)
  parent_mem : ∀ b ∈ G, parent b ∈ S
  parent_support : ∀ b ∈ G, b ∈ t (parent b)
  descent : ∀ b ∈ G, rank (parent b) < rank (child b)

/-- Match the marks to all rows except an arbitrary root. The strict Hall
surplus pays deletion of that root, regardless of its support. -/
theorem child_matching (S G : Finset ℕ) (t : ℕ → Finset ℕ)
    (h : StrictExpansion S G t) {root : ℕ} (hr : root∈S) :
    ∃ f : ℕ → ℕ, Set.InjOn f (G : Set ℕ) ∧ G.image f = S.erase root ∧
      ∀ b∈G, b∈t (f b) := by
  classical
  let e (b : (↑G : Set ℕ)) := (S.erase root).filter (fun a => b.val ∈ t a)
  have hHall : ∀ V : Finset (↑G : Set ℕ), V.card ≤ (V.biUnion e).card := by
    intro V
    let U := V.image Subtype.val
    have hu : U⊆G := by
      intro b hb
      obtain ⟨v,_,rfl⟩ := mem_image.mp hb
      exact v.property
    have hc : U.card=V.card := card_image_of_injective _ Subtype.val_injective
    have he : V.biUnion e = (touches S t U).erase root := by
      ext a
      constructor
      · intro ha
        obtain ⟨b,hb,hba⟩ := mem_biUnion.mp ha
        obtain ⟨has,ht⟩ := mem_filter.mp hba
        obtain ⟨hne,haS⟩ := mem_erase.mp has
        exact mem_erase.mpr ⟨hne,mem_filter.mpr
          ⟨haS,b.val,mem_image.mpr ⟨b,hb,rfl⟩,ht⟩⟩
      · intro ha
        obtain ⟨hne,hTouch⟩ := mem_erase.mp ha
        obtain ⟨haS,b,hb,hba⟩ := mem_filter.mp hTouch
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
        exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr
          ⟨mem_erase.mpr ⟨hne,haS⟩,hba⟩⟩
    by_cases hV : V.Nonempty
    · have hUn : U.Nonempty := hV.image _
      have hx := h.2 U hu hUn
      rw [he,← hc]
      by_cases hm : root ∈ touches S t U
      · rw [card_erase_of_mem hm]
        omega
      · rw [erase_eq_of_notMem hm]
        omega
    · have hz : V=∅ := not_nonempty_iff_eq_empty.mp hV
      simp [hz]
  obtain ⟨g,hgi,hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective e).mp hHall
  let f (b : ℕ) := if hb : b∈G then g ⟨b,hb⟩ else root
  have hf (b : ℕ) (hb : b∈G) : f b ∈ S.erase root ∧ b∈t (f b) := by
    have hv := mem_filter.mp (hg ⟨b,hb⟩)
    simpa [f,hb] using hv
  have hi : Set.InjOn f (G : Set ℕ) := by
    intro b hb c hc he
    have hb' : b∈G := hb
    have hc' : c∈G := hc
    have hg' : g ⟨b,hb'⟩ = g ⟨c,hc'⟩ := by simpa [f,hb',hc'] using he
    exact congrArg Subtype.val (hgi hg')
  have hsub : G.image f ⊆ S.erase root := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact (hf b hb).1
  have himage : G.image f = S.erase root := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn hi,card_erase_of_mem hr,h.1]
    omega
  exact ⟨f,hi,himage,fun b hb => (hf b hb).2⟩

/-- Alternating reachability for the chosen mark-to-child matching.
Each step follows an original support from a reached parent to the
row matched to that mark. -/
inductive Reach (G : Finset ℕ) (t : ℕ → Finset ℕ)
    (child : ℕ → ℕ) (root : ℕ) : ℕ → ℕ → Prop
  | start : Reach G t child root 0 root
  | step {n p b : ℕ} : Reach G t child root n p → b∈G → b∈t p →
      Reach G t child root (n+1) (child b)

private theorem reach_mem {S G : Finset ℕ} {t : ℕ → Finset ℕ}
    {child : ℕ → ℕ} {root n r : ℕ} (hr : root∈S)
    (hc : G.image child = S.erase root) (h : Reach G t child root n r) :
    r∈S := by
  cases h with
  | start => exact hr
  | @step n p b hp hb hs =>
    have hm : child b ∈ G.image child := mem_image_of_mem child hb
    rw [hc] at hm
    exact (mem_erase.mp hm).2

private theorem reach_last {G : Finset ℕ} {t : ℕ → Finset ℕ}
    {child : ℕ → ℕ} {root n r : ℕ} (h : Reach G t child root n r)
    (hne : r≠root) :
    ∃ j p b : ℕ, n=j+1 ∧ r=child b ∧ Reach G t child root j p ∧
      b∈G ∧ b∈t p := by
  cases h with
  | start => exact False.elim (hne rfl)
  | @step j p b hp hb hs => exact ⟨j,p,b,rfl,rfl,hp,hb,hs⟩

/-- Strict dual expansion forbids any closed unreachable group of children.
This is the connectivity bridge; no additional graph theorem is assumed. -/
theorem all_reachable {S G : Finset ℕ} {t : ℕ → Finset ℕ}
    (h : StrictExpansion S G t) {child : ℕ → ℕ} {root : ℕ}
    (hc : G.image child = S.erase root) :
    ∀ r∈S, ∃ n, Reach G t child root n r := by
  classical
  intro r hr
  by_contra hn
  have hne : r≠root := fun he => hn ⟨0,he.symm ▸ Reach.start⟩
  have hm : r∈G.image child := by rw [hc]; exact mem_erase.mpr ⟨hne,hr⟩
  obtain ⟨b,hb,he⟩ := mem_image.mp hm
  let U := G.filter fun z => ¬ ∃ n, Reach G t child root n (child z)
  have hbU : b∈U := mem_filter.mpr ⟨hb,fun hreach => hn (he ▸ hreach)⟩
  have hexp := h.2 U (filter_subset _ _) ⟨b,hbU⟩
  have hsub : touches S t U ⊆ U.image child := by
    intro p hp
    obtain ⟨hpS,z,hzU,hzp⟩ := mem_filter.mp hp
    obtain ⟨hzG,hzn⟩ := mem_filter.mp hzU
    have hpn : ¬ ∃ n, Reach G t child root n p := by
      rintro ⟨n,hn'⟩
      exact hzn ⟨n+1,Reach.step hn' hzG hzp⟩
    have hpr : p≠root := fun e => hpn ⟨0,e.symm ▸ Reach.start⟩
    have hpIm : p∈G.image child := by rw [hc]; exact mem_erase.mpr ⟨hpr,hpS⟩
    obtain ⟨z',hz',he'⟩ := mem_image.mp hpIm
    exact mem_image.mpr ⟨z',mem_filter.mpr ⟨hz',fun hh => hpn (he' ▸ hh)⟩,he'⟩
  have hcap : (U.image child).card ≤ U.card := card_image_le
  have hcard := (card_le_card hsub).trans hcap
  omega

/-- Construct a rooted support tree using shortest alternating paths.
Every original mark becomes exactly one edge; no artificial pair is added. -/
theorem rooted_exists (S G : Finset ℕ) (t : ℕ → Finset ℕ)
    (h : StrictExpansion S G t) {root : ℕ} (hr : root∈S) :
    Nonempty (Rooted S G t root) := by
  classical
  obtain ⟨child,hi,hc,hcs⟩ := child_matching S G t h hr
  have reach := all_reachable h hc
  let rank (p : ℕ) := if hp : p∈S then Nat.find (reach p hp) else 0
  have hex : ∀ b∈G, ∃ p, p∈S ∧ b∈t p ∧ rank p < rank (child b) := by
    intro b hb
    have hm : child b∈S.erase root := by rw [← hc]; exact mem_image_of_mem _ hb
    obtain ⟨hne,hbs⟩ := mem_erase.mp hm
    have hpath : Reach G t child root (rank (child b)) (child b) := by
      simpa [rank,hbs] using Nat.find_spec (reach (child b) hbs)
    obtain ⟨j,p,b',hj,he,hp,hb',hbp⟩ := reach_last hpath hne
    have hbb' : b=b' := hi hb hb' he
    have hpS := reach_mem hr hc hp
    have hpRank : rank p ≤ j := by
      simpa [rank,hpS] using Nat.find_min' (reach p hpS) hp
    exact ⟨p,hpS,hbb'.symm ▸ hbp,by omega⟩
  let parent (b : ℕ) := if hb : b∈G then Classical.choose (hex b hb) else root
  have hparent (b : ℕ) (hb : b∈G) :
      parent b∈S ∧ b∈t (parent b) ∧ rank (parent b)<rank (child b) := by
    simpa [parent,hb] using Classical.choose_spec (hex b hb)
  exact ⟨⟨child,parent,rank,hr,hi,hc,hcs,
    fun b hb => (hparent b hb).1,
    fun b hb => (hparent b hb).2.1,
    fun b hb => (hparent b hb).2.2⟩⟩

/-- The converse is not a relaxation: any nonempty mark subfamily has its
distinct children PLUS a parent outside those children (take minimum rank). -/
theorem strict_of_rooted {S G : Finset ℕ} {t : ℕ → Finset ℕ} {root : ℕ}
    (c : Rooted S G t root) : StrictExpansion S G t := by
  classical
  have he := congrArg Finset.card c.child_image
  rw [card_image_of_injOn c.child_inj,card_erase_of_mem c.root_mem] at he
  refine ⟨by omega,?_⟩
  intro U hU hne
  let M := U.image (fun b => c.rank (c.child b))
  have hM : M.Nonempty := hne.image _
  obtain ⟨b,hb,heq⟩ := mem_image.mp (min'_mem M hM)
  have hbG := hU hb
  have hnot : c.parent b ∉ U.image c.child := by
    intro hp
    obtain ⟨z,hz,hzEq⟩ := mem_image.mp hp
    have hzM : c.rank (c.child z)∈M := mem_image_of_mem _ hz
    have hmin := min'_le M _ hzM
    have hstep := c.descent b hbG
    have hrank := congrArg c.rank hzEq
    omega
  have sub : insert (c.parent b) (U.image c.child) ⊆ touches S t U := by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · subst a
      exact mem_filter.mpr ⟨c.parent_mem b hbG,b,hb,c.parent_support b hbG⟩
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      have hzG := hU hz
      have hm : c.child z∈G.image c.child := mem_image_of_mem _ hzG
      rw [c.child_image] at hm
      exact mem_filter.mpr ⟨(mem_erase.mp hm).2,z,hz,c.child_support z hzG⟩
  have hcard := card_le_card sub
  have hinj : Set.InjOn c.child (U : Set ℕ) :=
    fun a ha b hb eq => c.child_inj (hU ha) (hU hb) eq
  rw [card_insert_of_notMem hnot,card_image_of_injOn hinj] at hcard
  omega

theorem strict_iff_rooted (S G : Finset ℕ) (t : ℕ → Finset ℕ)
    {root : ℕ} (hr : root∈S) :
    StrictExpansion S G t ↔ Nonempty (Rooted S G t root) :=
  ⟨fun h => rooted_exists S G t h hr,fun ⟨c⟩ => strict_of_rooted c⟩

/-- Actual open-window edge carrier. Every tree edge is an original
integer multiple of both endpoint strides. -/
def marks (k N a : ℕ) : Finset ℕ :=
  (Ioo k (k+3*N)).filter (fun m => a∣m)

theorem actual_edge {k N root : ℕ} {S G : Finset ℕ}
    (c : Rooted S G (marks k N) root) {m : ℕ} (hm : m∈G) :
    k<m ∧ m<k+3*N ∧ c.parent m∣m ∧ c.child m∣m ∧ c.parent m≠c.child m := by
  have hp := mem_filter.mp (c.parent_support m hm)
  have hc := mem_filter.mp (c.child_support m hm)
  have hi := mem_Ioo.mp hp.1
  exact ⟨hi.1,hi.2,hp.2,hc.2,fun he => (Nat.ne_of_lt (c.descent m hm)) (congrArg c.rank he)⟩

#print axioms child_matching
#print axioms all_reachable
#print axioms rooted_exists
#print axioms strict_of_rooted
#print axioms strict_iff_rooted
#print axioms actual_edge
end Erdos650.SupportTree

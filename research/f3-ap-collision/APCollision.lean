import DistinctGapTen

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650APCollision
open Finset

/-- On a FULL three-column AP grid, two different rows may share at most
one final coordinate. This is the intersection form of the existing
ten_two_hits_repeat lemma, which also handles five final coordinates. -/
theorem full_ap_row_overlap (Y : Finset ℤ) (a b : ℤ) (hY : Y.card=3)
    (hab : a≠b)
    (hgap : ∀ u∈Y,∀ v∈Y,u-b≠v-a) :
    ((Y.image (fun y => 2*y-a))∩(Y.image (fun y => 2*y-b))).card≤1 := by
  classical
  obtain ⟨y0,y1,y2,h01,h02,h12,hset⟩ := Finset.card_eq_three.mp hY
  have hy0 : y0∈Y := by rw [hset]; simp
  have hy1 : y1∈Y := by rw [hset]; simp
  have hy2 : y2∈Y := by rw [hset]; simp
  have hymem (u : ℤ) (hu : u∈Y) : u=y0 ∨ u=y1 ∨ u=y2 := by
    simpa [hset] using hu
  apply Finset.card_le_one.mpr
  intro z hz w hw
  by_contra hzw
  obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
  obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
  obtain ⟨s,hs,hes⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
  obtain ⟨t,ht,het⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).1
  have huv : u≠v := by intro h; subst v; exact hzw (heu.symm.trans hev)
  have hU : 2*u-b=2*y0-a ∨ 2*u-b=2*y1-a ∨ 2*u-b=2*y2-a := by
    rcases hymem s hs with rfl|rfl|rfl <;> omega
  have hV : 2*v-b=2*y0-a ∨ 2*v-b=2*y1-a ∨ 2*v-b=2*y2-a := by
    rcases hymem t ht with rfl|rfl|rfl <;> omega
  have h := Erdos650.ten_two_hits_repeat hab huv (hymem u hu) (hymem v hv) hU hV
  rcases h with (h|h|h)|(h|h|h)
  · exact hgap u hu y0 hy0 h
  · exact hgap u hu y1 hy1 h
  · exact hgap u hu y2 hy2 h
  · exact hgap v hv y0 hy0 h
  · exact hgap v hv y1 hy1 h
  · exact hgap v hv y2 hy2 h

/-- Actual output coordinates, with their generating rows retained. -/
def rightCoords (X Y : Finset ℤ) : Finset ℤ :=
  (X ×ˢ Y).image (fun p => 2*p.2-p.1)

def rowsAt (X Y : Finset ℤ) (z : ℤ) : Finset ℤ :=
  X.filter fun x => z ∈ Y.image (fun y => 2*y-x)

def outputFibre (X Y : Finset ℤ) (z : ℤ) : Finset (ℤ × ℤ) :=
  (X ×ˢ Y).filter fun p => 2*p.2-p.1=z

/-- Ordered edges, not merely a total scalar collision count. -/
def collisionEdges (X Y : Finset ℤ) : Finset (ℤ × ℤ) :=
  (rightCoords X Y).biUnion (fun z => (rowsAt X Y z).offDiag)

def tripleCoords (X Y : Finset ℤ) : Finset ℤ :=
  (rightCoords X Y).filter fun z => (rowsAt X Y z).card=3

theorem mem_rowsAt {X Y : Finset ℤ} {z x : ℤ} :
    x∈rowsAt X Y z ↔ x∈X ∧ ∃ y∈Y,2*y-x=z := by
  simp [rowsAt]

theorem rowsAt_cap (X Y : Finset ℤ) (z : ℤ) :
    (rowsAt X Y z).card≤Y.card := by
  have hs : rowsAt X Y z⊆Y.image (fun y => 2*y-z) := by
    intro x hx
    obtain ⟨_,y,hy,h⟩ := mem_rowsAt.mp hx
    exact Finset.mem_image.mpr ⟨y,hy,by omega⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem rowsAt_nonempty {X Y : Finset ℤ} {z : ℤ}
    (hz : z∈rightCoords X Y) : (rowsAt X Y z).Nonempty := by
  obtain ⟨p,hp,h⟩ := Finset.mem_image.mp hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  exact ⟨p.1,mem_rowsAt.mpr ⟨hx,p.2,hy,h⟩⟩

theorem outputFibre_card (X Y : Finset ℤ) (z : ℤ) :
    (outputFibre X Y z).card=(rowsAt X Y z).card := by
  have hproj : (outputFibre X Y z).image Prod.fst=rowsAt X Y z := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,hx⟩ := Finset.mem_image.mp hx
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
      subst x
      exact mem_rowsAt.mpr ⟨h1,p.2,h2,he⟩
    · intro hx
      obtain ⟨hX,y,hY,he⟩ := mem_rowsAt.mp hx
      exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hX,hY⟩,he⟩,rfl⟩
  have hi : Set.InjOn Prod.fst (outputFibre X Y z : Set (ℤ×ℤ)) := by
    intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact Prod.ext h (by omega)
  rw [← hproj,Finset.card_image_of_injOn hi]

theorem sum_rowsAt_card (X Y : Finset ℤ) :
    (∑ z∈rightCoords X Y,(rowsAt X Y z).card)=X.card*Y.card := by
  classical
  have hdis : (rightCoords X Y : Set ℤ).PairwiseDisjoint (outputFibre X Y) := by
    intro z _ w _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have heq : (rightCoords X Y).biUnion (outputFibre X Y)=X ×ˢ Y := by
    ext p
    constructor
    · intro hp
      obtain ⟨z,_,hm⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hm).1
    · intro hp
      refine Finset.mem_biUnion.mpr ⟨2*p.2-p.1,?_,?_⟩
      · exact Finset.mem_image_of_mem _ hp
      · exact Finset.mem_filter.mpr ⟨hp,rfl⟩
  have hcard := Finset.card_biUnion hdis
  rw [heq,Finset.card_product] at hcard
  rw [hcard]
  apply Finset.sum_congr rfl
  intro z _
  exact (outputFibre_card X Y z).symm

/-- A graph edge is exactly a doubled middle-coordinate displacement.
The carrier is the actual row set, not an arbitrary graph. -/
theorem collision_edge_iff {X Y : Finset ℤ} {a b : ℤ} :
    (a,b)∈collisionEdges X Y ↔
      a∈X ∧ b∈X ∧ a≠b ∧ ∃ u∈Y,∃ v∈Y,a-b=2*(u-v) := by
  constructor
  · intro h
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hz
    obtain ⟨haX,u,hu,heu⟩ := mem_rowsAt.mp ha
    obtain ⟨hbX,v,hv,hev⟩ := mem_rowsAt.mp hb
    exact ⟨haX,hbX,hne,u,hu,v,hv,by omega⟩
  · rintro ⟨ha,hb,hne,u,hu,v,hv,he⟩
    let z := 2*u-a
    have hz : z∈rightCoords X Y := Finset.mem_image.mpr
      ⟨(a,u),Finset.mem_product.mpr ⟨ha,hu⟩,rfl⟩
    have ha' : a∈rowsAt X Y z := mem_rowsAt.mpr ⟨ha,u,hu,rfl⟩
    have hb' : b∈rowsAt X Y z := mem_rowsAt.mpr ⟨hb,v,hv,by dsimp [z]; omega⟩
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_offDiag.mpr ⟨ha',hb',hne⟩⟩

/-- Full three-column, distinct-gap AP rectangles induce an edge-disjoint
union of output-labelled cliques: a row pair shares at most one output.
No graph triangle is automatically a triple output. -/
theorem collision_fibres_disjoint (X Y : Finset ℤ) (hy : Y.card=3)
    (hgap : Set.InjOn (fun p : ℤ×ℤ => p.2-p.1)
      ((X ×ˢ Y : Finset (ℤ×ℤ)) : Set (ℤ×ℤ))) :
    (rightCoords X Y : Set ℤ).PairwiseDisjoint (fun z => (rowsAt X Y z).offDiag) := by
  intro z _ w _ hzw
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hp
  obtain ⟨ha',hb',_⟩ := Finset.mem_offDiag.mp hq
  have haX := (mem_rowsAt.mp ha).1
  have hbX := (mem_rowsAt.mp hb).1
  have hrowgap : ∀ u∈Y,∀ v∈Y,u-p.2≠v-p.1 := by
    intro u hu v hv he
    have h1 : (p.2,u)∈X ×ˢ Y := Finset.mem_product.mpr ⟨hbX,hu⟩
    have h2 : (p.1,v)∈X ×ˢ Y := Finset.mem_product.mpr ⟨haX,hv⟩
    have hh := hgap h1 h2 he
    exact hne (congrArg Prod.fst hh).symm
  have hcap := full_ap_row_overlap Y p.1 p.2 hy hne hrowgap
  have hz : z∈(Y.image (fun y => 2*y-p.1))∩(Y.image (fun y => 2*y-p.2)) :=
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr (mem_rowsAt.mp ha).2,
      Finset.mem_image.mpr (mem_rowsAt.mp hb).2⟩
  have hw : w∈(Y.image (fun y => 2*y-p.1))∩(Y.image (fun y => 2*y-p.2)) :=
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr (mem_rowsAt.mp ha').2,
      Finset.mem_image.mpr (mem_rowsAt.mp hb').2⟩
  exact hzw ((Finset.card_le_one.mp hcap) z hz w hw)

/-- Exact Euler-style correction to pairwise collision counting.
For arbitrary numbers of full rows and precisely three middle values,
2|right| + |ordered overlap edges| = 6|rows| + 2|triple outputs|. -/
theorem exact_collision_identity (X Y : Finset ℤ) (hy : Y.card=3)
    (hgap : Set.InjOn (fun p : ℤ×ℤ => p.2-p.1)
      ((X ×ˢ Y : Finset (ℤ×ℤ)) : Set (ℤ×ℤ))) :
    2*(rightCoords X Y).card+(collisionEdges X Y).card=
      6*X.card+2*(tripleCoords X Y).card := by
  classical
  let R := rightCoords X Y
  have hE : (collisionEdges X Y).card=∑ z∈R,(rowsAt X Y z).offDiag.card :=
    Finset.card_biUnion (collision_fibres_disjoint X Y hy hgap)
  have hrow := sum_rowsAt_card X Y
  change (∑ z∈R,(rowsAt X Y z).card)=X.card*Y.card at hrow
  have hpoint (z : ℤ) (hz : z∈R) :
      2+(rowsAt X Y z).offDiag.card=
        2*(rowsAt X Y z).card+(if (rowsAt X Y z).card=3 then 2 else 0) := by
    have h1 := Finset.card_pos.mpr (rowsAt_nonempty hz)
    have h2 := rowsAt_cap X Y z
    rw [Finset.offDiag_card]
    have h3 : (rowsAt X Y z).card≤3 := by omega
    interval_cases (rowsAt X Y z).card <;> norm_num at *
  have he : (∑ z∈R, (2+(rowsAt X Y z).offDiag.card))=
      (∑ z∈R, (2*(rowsAt X Y z).card+(if (rowsAt X Y z).card=3 then 2 else 0))) :=
    Finset.sum_congr rfl hpoint
  simp only [Finset.sum_add_distrib] at he
  rw [← Finset.mul_sum,hrow,hy,← hE] at he
  have hc : (∑ z∈R, (2:ℕ))=2*R.card := by simp [Nat.mul_comm]
  rw [hc] at he
  have ht : (∑ z∈R, if (rowsAt X Y z).card=3 then (2:ℕ) else 0)=
      2*(tripleCoords X Y).card := by
    rw [← Finset.sum_filter]
    simp [tripleCoords,R,Nat.mul_comm]
  rw [ht] at he
  change 2*(rightCoords X Y).card+(collisionEdges X Y).card=
    2*(X.card*3)+2*(tripleCoords X Y).card at he
  omega

/-- Arbitrary prescribed output superset: the collision budget and the
triple-coordinate correction are retained exactly. -/
theorem collision_budget (X Y Z : Finset ℤ) (hy : Y.card=3)
    (hgap : Set.InjOn (fun p : ℤ×ℤ => p.2-p.1)
      ((X ×ˢ Y : Finset (ℤ×ℤ)) : Set (ℤ×ℤ)))
    (hZ : rightCoords X Y⊆Z) :
    6*X.card+2*(tripleCoords X Y).card≤2*Z.card+(collisionEdges X Y).card := by
  have h := exact_collision_identity X Y hy hgap
  have hcard := Finset.card_le_card hZ
  omega

/-- Two genuine full AP grids have the same abstract complete overlap
graph on three rows, but different numbers of output coordinates.
Pairwise edge counts alone lose the triple-output correction. -/
theorem triangle_without_triple :
    let X : Finset ℤ := {0,6,8}
    let Y : Finset ℤ := {0,1,4}
    (∀ p∈X ×ˢ Y,∀ q∈X ×ˢ Y,p.2-p.1=q.2-q.1 → p=q) ∧
      (collisionEdges X Y).card=6 ∧ (tripleCoords X Y).card=0 ∧
      (rightCoords X Y).card=6 := by decide

theorem triangle_with_triple :
    let X : Finset ℤ := {0,4,10}
    let Y : Finset ℤ := {0,2,5}
    (∀ p∈X ×ˢ Y,∀ q∈X ×ˢ Y,p.2-p.1=q.2-q.1 → p=q) ∧
      (collisionEdges X Y).card=6 ∧ (tripleCoords X Y).card=1 ∧
      (rightCoords X Y).card=7 := by decide

#print axioms full_ap_row_overlap
#print axioms mem_rowsAt
#print axioms rowsAt_cap
#print axioms rowsAt_nonempty
#print axioms outputFibre_card
#print axioms sum_rowsAt_card
#print axioms collision_edge_iff
#print axioms collision_fibres_disjoint
#print axioms exact_collision_identity
#print axioms collision_budget
#print axioms triangle_without_triple
#print axioms triangle_with_triple

/-- Exact equality structure at the first saturated full three-row
projection: all three row pairs collide, at three DIFFERENT outputs. -/
theorem six_output_rigidity (X Y Z : Finset ℤ) (hx : X.card=3) (hy : Y.card=3)
    (hgap : Set.InjOn (fun p : ℤ×ℤ => p.2-p.1)
      ((X ×ˢ Y : Finset (ℤ×ℤ)) : Set (ℤ×ℤ)))
    (hZ : rightCoords X Y⊆Z) (hz : Z.card≤6) :
    (rightCoords X Y).card=6 ∧ collisionEdges X Y=X.offDiag ∧
      tripleCoords X Y=∅ := by
  have h := exact_collision_identity X Y hy hgap
  have hR := Finset.card_le_card hZ
  have he : collisionEdges X Y⊆X.offDiag := by
    intro p hp
    rcases p with ⟨a,b⟩
    obtain ⟨ha,hb,hne,_⟩ := collision_edge_iff.mp hp
    exact Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩
  have hE := Finset.card_le_card he
  have hX : X.offDiag.card=6 := by rw [Finset.offDiag_card,hx]
  have hR6 : (rightCoords X Y).card=6 := by omega
  have hE6 : (collisionEdges X Y).card=6 := by omega
  have hT : (tripleCoords X Y).card=0 := by omega
  exact ⟨hR6,Finset.eq_of_subset_of_card_le he (by omega),Finset.card_eq_zero.mp hT⟩

#print axioms six_output_rigidity

end Erdos650APCollision

import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650FirstFailureReflection

def flip (G : Finset ℤ) (N : ℤ) := G.image (fun z => 3*N-z)
def left (G : Finset ℤ) (N : ℤ) := G.filter (fun z => z≤N)
def middle (G : Finset ℤ) (N : ℤ) := G.filter (fun z => N<z ∧ z≤2*N)
def right (G : Finset ℤ) (N : ℤ) := G.filter (fun z => 2*N<z)
def boundaryMarks (G : Finset ℤ) (c : ℤ) := G.filter (fun z => z=c)

private theorem flip_inj (N : ℤ) : Function.Injective (fun z : ℤ => 3*N-z) := by
  intro a b h
  change 3*N-a=3*N-b at h
  omega

private theorem filter_flip (G : Finset ℤ) (N : ℤ) (p : ℤ → Prop)
    [DecidablePred p] :
    (flip G N).filter p=(G.filter (fun z => p (3*N-z))).image (fun z => 3*N-z) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw,hp⟩ := Finset.mem_filter.mp hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hp⟩,rfl⟩
  · intro hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,hp⟩

theorem reflected_left (G : Finset ℤ) (N : ℤ) :
    (left (flip G N) N).card=(right G N).card+(boundaryMarks G (2*N)).card := by
  unfold left
  rw [filter_flip,Finset.card_image_of_injective _ (flip_inj N)]
  have he : G.filter (fun z => 3*N-z≤N)=right G N∪boundaryMarks G (2*N) := by
    ext z
    simp only [right,boundaryMarks,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hz,h⟩
      by_cases he : z=2*N
      · exact Or.inr ⟨hz,he⟩
      · exact Or.inl ⟨hz,by omega⟩
    · rintro (⟨hz,h⟩|⟨hz,h⟩) <;> exact ⟨hz,by omega⟩
  have hd : Disjoint (right G N) (boundaryMarks G (2*N)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [right,boundaryMarks,Finset.mem_filter] at hz hz'
    omega
  rw [he,Finset.card_union_of_disjoint hd]

theorem reflected_right (G : Finset ℤ) (N : ℤ) :
    (right (flip G N) N).card+(boundaryMarks G N).card=(left G N).card := by
  unfold right
  rw [filter_flip,Finset.card_image_of_injective _ (flip_inj N)]
  have he : (G.filter (fun z => 2*N<3*N-z))∪boundaryMarks G N=left G N := by
    ext z
    simp only [left,boundaryMarks,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro (⟨hz,h⟩|⟨hz,h⟩) <;> exact ⟨hz,by omega⟩
    · rintro ⟨hz,h⟩
      by_cases he : z=N
      · exact Or.inr ⟨hz,he⟩
      · exact Or.inl ⟨hz,by omega⟩
  have hd : Disjoint (G.filter (fun z => 2*N<3*N-z)) (boundaryMarks G N) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [boundaryMarks,Finset.mem_filter] at hz hz'
    omega
  rw [←Finset.card_union_of_disjoint hd,he]

theorem reflected_middle (G : Finset ℤ) {N : ℤ} (hN : 0<N) :
    (middle (flip G N) N).card+(boundaryMarks G (2*N)).card=
      (middle G N).card+(boundaryMarks G N).card := by
  unfold middle
  rw [filter_flip,Finset.card_image_of_injective _ (flip_inj N)]
  let I := G.filter (fun z => N<z ∧ z<2*N)
  have h₁ : G.filter (fun z => N<3*N-z ∧ 3*N-z≤2*N)=I∪boundaryMarks G N := by
    ext z
    simp only [I,boundaryMarks,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hz,h⟩
      by_cases he : z=N
      · exact Or.inr ⟨hz,he⟩
      · exact Or.inl ⟨hz,by omega⟩
    · rintro (⟨hz,h⟩|⟨hz,h⟩) <;> exact ⟨hz,by omega⟩
  have h₂ : G.filter (fun z => N<z ∧ z≤2*N)=I∪boundaryMarks G (2*N) := by
    ext z
    simp only [I,boundaryMarks,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hz,h⟩
      by_cases he : z=2*N
      · exact Or.inr ⟨hz,he⟩
      · exact Or.inl ⟨hz,by omega⟩
    · rintro (⟨hz,h⟩|⟨hz,h⟩) <;> exact ⟨hz,by omega⟩
  have hd (c : ℤ) (hc : c=N ∨ c=2*N) : Disjoint I (boundaryMarks G c) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [I,boundaryMarks,Finset.mem_filter] at hz hz'
    rcases hc with hc|hc <;> omega
  rw [h₁,h₂,Finset.card_union_of_disjoint (hd N (Or.inl rfl)),
    Finset.card_union_of_disjoint (hd (2*N) (Or.inr rfl))]
  omega

theorem boundary_at_most_one (G : Finset ℤ) (c : ℤ) : (boundaryMarks G c).card≤1 := by
  apply Finset.card_le_one.mpr
  intro z hz w hw
  have hz' := (Finset.mem_filter.mp hz).2
  have hw' := (Finset.mem_filter.mp hw).2
  omega

/-- Actual divisibility survives reflection about a common multiple.
The reflected origin is C-(k+3N); it can be made positive by choosing
a sufficiently large common multiple. -/
theorem reflected_divisibility {C k N a z : ℤ} (hC : a∣C) :
    (k<z ∧ z<k+3*N ∧ a∣z) ↔
    (C-(k+3*N)<C-z ∧ C-z<C-(k+3*N)+3*N ∧ a∣C-z) := by
  constructor
  · rintro ⟨hl,hu,hd⟩
    exact ⟨by omega,by omega,Int.dvd_sub hC hd⟩
  · rintro ⟨hl,hu,hd⟩
    have h := Int.dvd_sub hC hd
    have he : C-(C-z)=z := by omega
    rw [he] at h
    exact ⟨by omega,by omega,h⟩

#print axioms reflected_left
#print axioms reflected_middle
#print axioms reflected_right
#print axioms boundary_at_most_one
#print axioms reflected_divisibility

end Erdos650FirstFailureReflection

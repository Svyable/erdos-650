import Edges
import Aligned
namespace FirstFailure
open Finset
-- Realize the capacity estimate directly for a finite set of distinct steps.
def crossing (o N d : ℤ) := (lastHit o d N, lastHit o d N + d)

theorem aligned_steps (o N : ℤ) (S L M : Finset ℤ)
    (steps : ∀ d ∈ S, 0 < d ∧ d ≤ N)
    (hl : N ∈ L) (hm : 2*N ∈ M)
    (left : ∀ d ∈ S, ∀ x : ℤ, 0 < x → x ≤ N → (o+x)%d = 0 → x ∈ L)
    (middle : ∀ d ∈ S, ∀ x : ℤ, N < x → x ≤ 2*N → (o+x)%d = 0 → x ∈ M) :
    S.card ≤ (L.card-1)*(M.card-1) + min (L.card-1) (M.card-1) + 1 := by
  have inj : Function.Injective (crossing o N) := by
    intro d e eq
    have h := congrArg (fun p : ℤ × ℤ => p.2 - p.1) eq
    simpa [crossing] using h
  rw [← card_image_of_injective S inj]
  apply aligned_capacity N L M _ hl hm
  · intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨p,b⟩ := steps d hd
    obtain ⟨h,i,j,k,_⟩ := two_cuts o d p b
    have hs := (lattice o d p b).shift (lastHit o d N) |>.mp h.2.2.1
    exact ⟨left d hd _ h.1 i h.2.2.1, middle d hd _ j k hs, i,j,k, by
      simp only [crossing]; omega⟩
  · intro e he pos
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨p,b⟩ := steps d hd
    obtain ⟨h,i,_,_,_⟩ := two_cuts o d p b
    obtain ⟨_,_,_,hp,_⟩ := continuation _ h
    simp only [crossing] at pos ⊢
    rcases hp with hu | hu
    · omega
    · exact left d hd _ pos (by omega) hu.2.2.1
#print axioms aligned_steps
end FirstFailure

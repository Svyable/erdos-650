import LowerDirections

/-!
# Two orientations of the middle interval

The first multiple in the middle interval has a predecessor on the left.
The last has a successor on the right. In each orientation the opposite
endpoint belongs to the complement of the first endpoint's region. The sum
projection always takes its values in twice the middle set.
-/

set_option autoImplicit false
namespace Erdos650Three.Lower
open Finset

/-- The three projection sizes are bounded separately, with distinct differences. -/
def WindowBound (m a b c : ℕ) : Prop :=
  ∃ G : Finset (ℤ × ℤ), G.card = m ∧
    (G.image Prod.fst).card ≤ a ∧ (G.image Prod.snd).card ≤ b ∧
    (G.image (fun p => p.1+p.2)).card ≤ c ∧
    Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (↑G)

private theorem bound_of_rows (A U V M : Finset ℕ)
    (h : ∀ a ∈ A, ∃ p q z : ℕ, p ∈ U ∧ q ∈ V ∧ z ∈ M ∧
      p+q = 2*z ∧ (p+2*a = q ∨ q+2*a = p)) :
    WindowBound A.card U.card V.card M.card := by
  choose! p q z hp hq hz hs hd using h
  let edge (a : ℕ) : ℤ × ℤ := (p a, q a)
  let G := A.image edge
  have recover (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A)
      (he : (edge a).1 - (edge a).2 = (edge b).1 - (edge b).2) : a = b := by
    have := hd a ha
    have := hd b hb
    dsimp only [edge] at he
    omega
  have hi : Set.InjOn edge (↑A) := by
    intro a ha b hb he
    exact recover a ha b hb (by rw [he])
  refine ⟨G,card_image_of_injOn hi,?_,?_,?_,?_⟩
  · refine (card_le_card (t := U.image (fun n : ℕ => (n : ℤ))) ?_).trans card_image_le
    intro v hv
    obtain ⟨_,he,rfl⟩ := mem_image.mp hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨_,hp a ha,rfl⟩
  · refine (card_le_card (t := V.image (fun n : ℕ => (n : ℤ))) ?_).trans card_image_le
    intro v hv
    obtain ⟨_,he,rfl⟩ := mem_image.mp hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨_,hq a ha,rfl⟩
  · refine (card_le_card (t := M.image (fun n : ℕ => 2*(n : ℤ))) ?_).trans card_image_le
    intro v hv
    obtain ⟨_,he,rfl⟩ := mem_image.mp hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    refine mem_image.mpr ⟨_,hz a ha,?_⟩
    have := hs a ha
    dsimp only [edge]
    omega
  · intro u hu v hv he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (show u ∈ G from hu)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (show v ∈ G from hv)
    exact congrArg edge (recover a ha b hb he)

/-- The left region ends at x+N, the middle at x+2N. Either orientation
may be used for all labels, even when the middle contains many multiples. -/
theorem window_projection
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (A T : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a < N)
    (cover : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ)) → a ∣ b → b ∈ T)
    (hN : 0 < N) :
    ∃ l k r : ℕ, l+k+r=T.card ∧ WindowBound A.card l (k+r) k ∧
      WindowBound A.card r (k+l) k := by
  classical
  let L := T.filter (fun b : ℕ => (b : ℝ) ≤ x+N)
  let P := T.filter (fun b : ℕ => x+N < (b : ℝ))
  let M := P.filter (fun b : ℕ => (b : ℝ) ≤ x+2*N)
  let Q := T.filter (fun b : ℕ => (b : ℝ) ≤ x+2*N)
  let R := T.filter (fun b : ℕ => x+2*N < (b : ℝ))
  have hL : L.card + P.card = T.card := by
    simpa only [L,P,not_le] using
      card_filter_add_card_filter_not (s := T) (fun b : ℕ => (b : ℝ) ≤ x+N)
  have hR : Q.card + R.card = T.card := by
    simpa only [Q,R,not_le] using
      card_filter_add_card_filter_not (s := T) (fun b : ℕ => (b : ℝ) ≤ x+2*N)
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hP : M.card + R.card = P.card := by
    have hr : R = P.filter (fun b : ℕ => x+2*N < (b : ℝ)) := by
      ext b
      simp only [R,P,mem_filter]
      exact ⟨fun ⟨hb,h⟩ => ⟨⟨hb,by linarith⟩,h⟩,fun ⟨⟨hb,_⟩,h⟩ => ⟨hb,h⟩⟩
    rw [hr]
    simpa only [M,not_le] using
      card_filter_add_card_filter_not (s := P) (fun b : ℕ => (b : ℝ) ≤ x+2*N)
  have hQ : M.card + L.card = Q.card := by omega
  have neighbors (a : ℕ) (ha : a ∈ A) (z : ℕ)
      (hl : x+N < (z : ℝ)) (hr : (z : ℝ) ≤ x+2*N) (hd : a ∣ z) :
      a ≤ z ∧ z ∈ M ∧ z-a ∈ T ∧ z+a ∈ T := by
    have hn : (a : ℝ) < N := by exact_mod_cast (hA a ha).2
    have hz : a ≤ z := by exact_mod_cast (show (a : ℝ) ≤ z by linarith)
    refine ⟨hz,mem_filter.mpr ⟨mem_filter.mpr ⟨cover a ha z ⟨by linarith,by linarith⟩ hd,hl⟩,hr⟩,
      cover a ha _ ?_ (Nat.dvd_sub hd (dvd_refl a)),cover a ha _ ?_ (dvd_add hd (dvd_refl a))⟩
    · rw [Nat.cast_sub hz]
      exact ⟨by linarith,by linarith⟩
    · rw [Nat.cast_add]
      exact ⟨by linarith,by linarith⟩
  refine ⟨L.card,M.card,R.card,by omega,?_,?_⟩
  · rw [hP]
    apply bound_of_rows
    intro a ha
    let z := first (x+N) a
    obtain ⟨hl,hu⟩ := first_bounds (x := x+N) (by positivity) (hA a ha).1
    have hn : (a : ℝ) < N := by exact_mod_cast (hA a ha).2
    obtain ⟨hz,hm,h₁,h₂⟩ := neighbors a ha z hl (by dsimp [z]; linarith) (first_dvd _ _)
    refine ⟨z-a,z+a,z,mem_filter.mpr ⟨h₁,?_⟩,mem_filter.mpr ⟨h₂,?_⟩,hm,by omega,by omega⟩
    · rw [Nat.cast_sub hz]
      dsimp [z]
      linarith
    · rw [Nat.cast_add]
      dsimp [z]
      linarith
  · rw [hQ]
    apply bound_of_rows
    intro a ha
    let b := first (x+2*N) a
    obtain ⟨hl,hu⟩ := first_bounds (x := x+2*N) (by positivity) (hA a ha).1
    have hn : (a : ℝ) < N := by exact_mod_cast (hA a ha).2
    have hb : a ≤ b := by
      exact_mod_cast (show (a : ℝ) ≤ b by dsimp [b]; linarith)
    let z := b-a
    have hcast : (z : ℝ) = (first (x+2*N) a : ℝ) - a := Nat.cast_sub hb
    obtain ⟨hz,hm,h₁,h₂⟩ := neighbors a ha z (by linarith) (by linarith)
      (Nat.dvd_sub (first_dvd _ _) (dvd_refl a))
    refine ⟨z+a,z-a,z,mem_filter.mpr ⟨h₂,?_⟩,mem_filter.mpr ⟨h₁,?_⟩,hm,by omega,by omega⟩
    · rw [Nat.cast_add]
      linarith
    · rw [Nat.cast_sub hz]
      linarith

end Erdos650Three.Lower
#print axioms Erdos650Three.Lower.window_projection

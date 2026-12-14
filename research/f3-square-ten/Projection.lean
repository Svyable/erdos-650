import PathCount

/-!
Katz–Tao, Bounds on arithmetic projections, and applications to the
Kakeya conjecture, §3 (arXiv:math/9906097). Keep the three set sizes
separate so that the two asymmetric cuts can be used simultaneously.
-/
namespace ThreeCuts
open Fintype Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000

private theorem eliminate (x a b c v s : ℕ) (t : x^2 ≤ a*v)
    (p : v^4 ≤ (c*c)*(c*b)*((b*b)*s)) (u : s ≤ v*(a*b)) :
    x^6 ≤ (a*b)^4*c^3 := by
  have h : v^3 ≤ a*b^4*c^3 := by
    by_cases hz : v = 0
    · simp [hz]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
    calc
      v*v^3 = v^4 := by ring
      _ ≤ _ := p
      _ ≤ (c*c)*(c*b)*((b*b)*(v*(a*b))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)
      _ = _ := by ring
  calc
    x^6 = (x^2)^3 := by ring
    _ ≤ (a*v)^3 := Nat.pow_le_pow_left t _
    _ = a^3*v^3 := by ring
    _ ≤ a^3*(a*b^4*c^3) := Nat.mul_le_mul_left _ h
    _ = _ := by ring


private theorem count {X A B C : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype C]
    (a : X → A) (f : Twins a → C × C) (g : Twins a → B × B)
    (h : Twins a → C × B)
    (code : Paths f g h → Twins a × A × B) (inj : Function.Injective code) :
    Fintype.card X ^ 6 ≤ (Fintype.card A * Fintype.card B)^4 * Fintype.card C^3 := by
  let _ : DecidableEq (C × C) := Classical.typeDecidableEq _
  let _ : DecidableEq (B × B) := Classical.typeDecidableEq _
  let _ : DecidableEq (C × B) := Classical.typeDecidableEq _
  have u := Fintype.card_le_of_injective code inj
  have p := paths f g h
  have t := twins a
  simp only [Fintype.card_prod] at u p
  exact eliminate _ _ _ _ _ _ t p u

/-- Arithmetic progressions with distinct steps and three separate pools. -/
theorem projection {X : Type} [Fintype X] {A B C : Finset ℤ}
    (a : X → A) (b : X → B) (c : X → C)
    (ap : ∀ x, (a x).val + (b x).val = 2*(c x).val)
    (uniq : ∀ x y, (a x).val - (b x).val = (a y).val - (b y).val → x=y) :
    Fintype.card X ^ 6 ≤ (A.card * B.card)^4 * C.card^3 := by
  let V := Twins a
  let l := fun v : V => v.2.1.val
  let r := fun v : V => v.2.2.val
  let f := fun v : V => (c (l v),c (r v))
  let g := fun v : V => (b (l v),b (r v))
  let h := fun v : V => (c (l v),b (r v))
  let S := Paths f g h
  let start := fun s : S => s.2.1.2.val
  let one := fun s : S => s.2.1.1.val
  let two := fun s : S => s.2.2.1.val
  let last := fun s : S => s.2.2.2.val
  let code := fun s : S => (start s,(two s).1,b (l (last s)))
  let α := fun v : V => v.1.val
  let β := fun v : V => (b (l v)).val
  let γ := fun v : V => (b (r v)).val
  have el (v : V) : (a (l v)).val = α v := congrArg Subtype.val v.2.1.property
  have er (v : V) : (a (r v)).val = α v := congrArg Subtype.val v.2.2.property
  have pl (v : V) : α v + β v = 2*(c (l v)).val := by rw [← el]; exact ap _
  have pr (v : V) : α v + γ v = 2*(c (r v)).val := by rw [← er]; exact ap _
  have ext (v w : V) (hx : α v = α w) (hy : β v = β w) (hz : γ v = γ w) : v=w := by
    apply twins_ext
    · apply uniq
      change (a (l v)).val - β v = (a (l w)).val - β w
      rw [el,el,hx,hy]
    · apply uniq
      change (a (r v)).val - γ v = (a (r w)).val - γ w
      rw [er,er,hx,hz]
  have facts (s : S) :
      α (start s)+β (start s) = α (one s)+β (one s) ∧
      α (start s)+γ (start s) = α (one s)+γ (one s) ∧
      β (one s) = β (two s) ∧ γ (one s) = γ (two s) ∧
      α (two s)+β (two s) = α (last s)+β (last s) ∧ γ (two s) = γ (last s) := by
    have ef : f (start s) = f (one s) := s.2.1.2.property
    have eg : g (one s) = g (two s) := s.2.1.1.property.trans s.2.2.1.property.symm
    have eh : h (two s) = h (last s) := s.2.2.2.property.symm
    simp only [f,g,h,Prod.mk.injEq] at ef eg eh
    rw [pl,pl,pr,pr,pl,pl,ef.1,ef.2,eh.1]
    exact ⟨rfl,rfl,congrArg Subtype.val eg.1,congrArg Subtype.val eg.2,rfl,congrArg Subtype.val eh.2⟩
  have inj : Function.Injective code := by
    intro s t eq
    simp only [code,Prod.mk.injEq] at eq
    have s0 := eq.1
    have e2 : α (two s) = α (two t) := congrArg Subtype.val eq.2.1
    have e3 : β (last s) = β (last t) := congrArg Subtype.val eq.2.2
    have es := facts s
    have et := facts t
    rw [s0] at es
    have key : r (last s) = r (last t) := by
      apply uniq
      change (a (r (last s))).val - γ (last s) = (a (r (last t))).val - γ (last t)
      rw [er,er]
      omega
    have e4 : α (last s) = α (last t) := by rw [← er,← er,key]
    apply path_ext s0
    · exact ext (one s) (one t) (by omega) (by omega) (by omega)
    · exact ext (two s) (two t) e2 (by omega) (by omega)
    · exact ext (last s) (last t) e4 e3 (by omega)
  simpa only [Fintype.card_coe] using count a f g h code inj

end ThreeCuts
#print axioms ThreeCuts.projection

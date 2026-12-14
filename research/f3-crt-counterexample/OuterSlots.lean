import HallCircuit
/-! Two disjoint slots per label, using the last left hit or first right hit as row. -/
set_option autoImplicit false
namespace FirstFailure
open Finset

private theorem slots (B O A : Pool) (i s t : ℤ → ℤ)
    (ok : ∀ d ∈ B, i d ∈ O ∧ i d+s d ∈ A ∧ i d+t d ∈ A)
    (uq : ∀ d ∈ B, ∀ e ∈ B, (s d = s e → d=e) ∧ (t d = t e → d=e) ∧ s d ≠ t e) :
    ∃ U : Finset (ℤ × ℤ), U ⊆ O ×ˢ A ∧ U.card = B.card+B.card ∧
      ((∀ d ∈ B, s d ≠ 0 ∧ t d ≠ 0) → ∀ x, (x,x) ∉ U) := by
  let f := fun d => (i d,i d+s d)
  let g := fun d => (i d,i d+t d)
  have dis : Disjoint (B.image f) (B.image g) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    obtain ⟨e,he,eq⟩ := mem_image.mp hq
    apply (uq d hd e he).2.2
    simp only [f,g,Prod.mk.injEq] at eq
    omega
  have fi : Set.InjOn f ↑B := by
    intro d hd e he eq
    apply (uq d hd e he).1
    simp only [f,Prod.mk.injEq] at eq
    omega
  have gi : Set.InjOn g ↑B := by
    intro d hd e he eq
    apply (uq d hd e he).2.1
    simp only [g,Prod.mk.injEq] at eq
    omega
  refine ⟨B.image f ∪ B.image g,?_,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨(ok d hd).1,(ok d hd).2.1⟩
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨(ok d hd).1,(ok d hd).2.2⟩
  · rw [card_union_of_disjoint dis,card_image_of_injOn fi,card_image_of_injOn gi]
  · intro nz x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨d,hd,e⟩ := mem_image.mp h
      have := (nz d hd).1
      simp only [f,Prod.mk.injEq] at e
      omega
    · obtain ⟨d,hd,e⟩ := mem_image.mp h
      have := (nz d hd).2
      simp only [g,Prod.mk.injEq] at e
      omega

variable {o N : ℤ} {D : Pool}

theorem Circuit.left_budget (h : Circuit o N D) :
    D.card+D.card ≤ (left N (marks o N D)).card * (marks o N D).card := by
  let A := marks o N D
  let O := left N A
  let i := fun d => lastHit o d N
  let t := fun d => if d = N then 0 else if 2*d ≤ N then -d else 2*d
  have ok (d : ℤ) (hd : d ∈ D) : i d ∈ O ∧ i d+d ∈ A ∧ i d+t d ∈ A := by
    obtain ⟨p,b⟩ := h.bounds d hd
    have c : d ∣ o+i d ∧ i d ≤ N ∧ N < i d+d := cut o d N p
    obtain ⟨u,v,w⟩ := c
    have x : i d ∈ A := mark.mpr ⟨d,hd,by omega,by omega,u⟩
    refine ⟨mem_filter.mpr ⟨x,v⟩,mark.mpr ⟨d,hd,by omega,by omega,(shift u).1⟩,?_⟩
    dsimp only [t]
    split
    · simpa using x
    · split
      · rw [← Int.sub_eq_add_neg]
        exact mark.mpr ⟨d,hd,by omega,by omega,(shift u).2⟩
      · rw [show i d+2*d = i d+d+d by omega]
        exact mark.mpr ⟨d,hd,by omega,by omega,(shift (shift u).1).1⟩
  have uq (d : ℤ) (hd : d ∈ D) (e : ℤ) (he : e ∈ D) :
      (d = e → d=e) ∧ (t d = t e → d=e) ∧ d ≠ t e := by
    obtain ⟨_,_⟩ := h.bounds d hd
    obtain ⟨_,_⟩ := h.bounds e he
    unfold t
    split_ifs <;> omega
  obtain ⟨U,sub,eq,_⟩ := slots D O A i (fun d => d) t ok uq
  have cap := card_le_card sub
  rw [eq,card_product] at cap
  exact cap

theorem Circuit.right_budget (h : Circuit o N D) :
    let A := marks o N D
    let R := right N A
    (D.erase N).card + (D.erase N).card + R.card ≤ R.card * A.card := by
  let A := marks o N D
  let R := right N A
  let B := D.erase N
  let i := fun d => lastHit o d (2*N)+d
  let t := fun d => if 2*d < N then d else -(2*d)
  have bd (d : ℤ) (hd : d ∈ B) : 0 < d ∧ d < N := by
    obtain ⟨a,b⟩ := mem_erase.mp hd
    obtain ⟨_,_⟩ := h.bounds d b
    omega
  have ok (d : ℤ) (hd : d ∈ B) : i d ∈ R ∧ i d+ -d ∈ A ∧ i d+t d ∈ A := by
    obtain ⟨p,b⟩ := bd d hd
    have dd := mem_of_mem_erase hd
    obtain ⟨u,v,w⟩ := cut o d (2*N) p
    have eq : i d = lastHit o d (2*N)+d := rfl
    have m : d ∣ o+i d := (shift u).1
    have x : i d ∈ A := mark.mpr ⟨d,dd,by omega,by omega,m⟩
    refine ⟨mem_filter.mpr ⟨x,w⟩,?_,?_⟩
    · rw [← Int.sub_eq_add_neg]
      exact mark.mpr ⟨d,dd,by omega,by omega,(shift m).2⟩
    · dsimp only [t]
      split
      · exact mark.mpr ⟨d,dd,by omega,by omega,(shift m).1⟩
      · rw [show i d+ -(2*d) = i d-d-d by omega]
        exact mark.mpr ⟨d,dd,by omega,by omega,(shift (shift m).2).2⟩
  have uq (d : ℤ) (hd : d ∈ B) (e : ℤ) (he : e ∈ B) :
      (-d = -e → d=e) ∧ (t d = t e → d=e) ∧ -d ≠ t e := by
    obtain ⟨_,_⟩ := bd d hd
    obtain ⟨_,_⟩ := bd e he
    unfold t
    split_ifs <;> omega
  obtain ⟨U,sub,eq,noDiag⟩ := slots B R A i (fun d => -d) t ok uq
  have nz (d : ℤ) (hd : d ∈ B) : -d ≠ 0 ∧ t d ≠ 0 := by
    have := (bd d hd).1
    unfold t
    split <;> omega
  let diag := fun x : ℤ => (x,x)
  have dis : Disjoint U (R.image diag) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    exact noDiag nz x hp
  have sub' : U ∪ R.image diag ⊆ R ×ˢ A := by
    intro p hp
    rcases mem_union.mp hp with a|a
    · exact sub a
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    exact mem_product.mpr ⟨hx,(mem_filter.mp hx).1⟩
  have cap := card_le_card sub'
  rw [card_union_of_disjoint dis,eq,card_image_of_injective R
    (show Function.Injective diag from fun _ _ e => congrArg Prod.fst e),card_product] at cap
  exact cap

theorem Circuit.outer (h : Circuit o N D) :
    3 ≤ (left N (marks o N D)).card ∧ 3 ≤ (right N (marks o N D)).card := by
  have t := h.tight
  have l := h.left_budget
  have r := h.right_budget
  dsimp only at r
  have e := card_erase_add_one h.max_mem
  have pos : 0 < (marks o N D).card := by
    have p := (h.bounds N h.max_mem).1
    obtain ⟨u,v,w⟩ := cut o N N p
    exact card_pos.mpr ⟨lastHit o N N,mark.mpr ⟨N,h.max_mem,by omega,by omega,u⟩⟩
  constructor
  · by_contra! a
    have := Nat.mul_le_mul_right (marks o N D).card (show
      (left N (marks o N D)).card ≤ 2 by omega)
    omega
  · by_contra! a
    have := Nat.mul_le_mul_right (marks o N D).card (show
      (right N (marks o N D)).card ≤ 2 by omega)
    have z : (right N (marks o N D)).card = 0 := by omega
    rw [z,Nat.zero_mul] at r
    omega
end FirstFailure
#print axioms FirstFailure.Circuit.left_budget
#print axioms FirstFailure.Circuit.right_budget
#print axioms FirstFailure.Circuit.outer

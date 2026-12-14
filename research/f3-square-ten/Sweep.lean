import Regular

/-!
A two-cut bound for every regular open 3N window.
Remove one left row and one right column simultaneously. Each excess
common middle point must reflect to an already removed endpoint.
-/
open Finset
namespace Erdos650Twelve.Sweep
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {L M R : Finset ℤ} {E F : Finset Edge}

theorem overlap (h : Geometry L M R E F) {A B : Finset ℤ}
    (ha : A.Nonempty) (hb : B.Nonempty) (al : A ⊆ L) (br : B ⊆ R) :
    (row E (A.min' ha) M).card + (col F (B.max' hb) M).card ≤
    M.card + (L \ A).card + (R \ B).card + 1 := by
  let x := A.min' ha
  let y := B.max' hb
  let U := row E x M
  let V := col F y M
  have hx : x ∈ L := al (min'_mem _ _)
  have hy : y ∈ R := br (max'_mem _ _)
  let C := U ∩ V
  let D := C.filter (fun t => 2*t < x+y)
  let H := C.filter (fun t => x+y < 2*t)
  let J := C.filter (fun t => x+y = 2*t)
  have dl : (D.image (fun t => 2*t-y)) ⊆ L \ A := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    have e := (mem_col.mp (mem_inter.mp ht).2).2
    refine mem_sdiff.mpr ⟨?_,fun hv => ?_⟩
    · rcases mem_union.mp (h.pred t y e) with u | u
      · rcases mem_union.mp u with u | u
        · exact u
        · have := h.LM x hx _ u
          omega
      · have v := (mem_col.mp (mem_inter.mp ht).2).1
        have := h.MR t v _ u
        have := h.LM x hx t v
        omega
    · have : x ≤ 2*t-y := min'_le _ _ hv
      omega
  have hr : (H.image (fun t => 2*t-x)) ⊆ R \ B := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    have e := (mem_row.mp (mem_inter.mp ht).1).2
    refine mem_sdiff.mpr ⟨?_,fun hv => ?_⟩
    · rcases mem_union.mp (h.succ x t e) with u | u
      · rcases mem_union.mp u with u | u
        · have v := (mem_row.mp (mem_inter.mp ht).1).1
          have := h.LM _ u t v
          have := h.MR t v y hy
          omega
        · have := h.MR _ u y hy
          omega
      · exact u
    · have : 2*t-x ≤ y := le_max' _ _ hv
      omega
  have jd : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht u hu
    have := (mem_filter.mp ht).2
    have := (mem_filter.mp hu).2
    omega
  have sub : C ⊆ (D ∪ H) ∪ J := by
    intro t ht
    simp only [D,H,J,mem_union,mem_filter,ht,true_and]
    omega
  have le := (card_le_card sub).trans (card_union_le _ _)
  have dl' := card_le_card dl
  have hr' := card_le_card hr
  rw [card_image_of_injective _ (by intro a b; dsimp; omega)] at dl' hr'
  have uni : U ∪ V ⊆ M := union_subset (filter_subset _ _) (filter_subset _ _)
  have eq : (U ∪ V).card + C.card = U.card + V.card := card_union_add_card_inter U V
  change U.card + V.card ≤ _
  have := card_le_card uni
  have := card_union_le D H
  omega

private def left (E : Finset Edge) (A : Finset ℤ) := E.filter fun e => e.1 ∈ A
private def right (F : Finset Edge) (B : Finset ℤ) := F.filter fun e => e.2 ∈ B

private theorem sweep_aux (h : Geometry L M R E F) (t : ℕ) (hl : t ≤ L.card) (hr : t ≤ R.card) :
    ∃ A ⊆ L, ∃ B ⊆ R, A.card + t = L.card ∧ B.card + t = R.card ∧
      E.card + F.card ≤ (left E A).card + (right F B).card + t*M.card + t*t := by
  induction t with
  | zero =>
    have e : left E L = E := filter_true_of_mem (fun _ he => (mem_product.mp (h.left_sub he)).1)
    have f : right F R = F := filter_true_of_mem (fun _ he => (mem_product.mp (h.right_sub he)).2)
    exact ⟨L,Subset.rfl,R,Subset.rfl,rfl,rfl,by simp [e,f]⟩
  | succ t ih =>
    obtain ⟨A,al,B,br,ac,bc,le⟩ := ih (by omega) (by omega)
    have ha : A.Nonempty := card_pos.mp (by omega)
    have hb : B.Nonempty := card_pos.mp (by omega)
    let x := A.min' ha
    let y := B.max' hb
    have ax : x ∈ A := min'_mem _ _
    have by' : y ∈ B := max'_mem _ _
    have ol := overlap h ha hb al br
    rw [card_sdiff_of_subset al, card_sdiff_of_subset br] at ol
    have el : left E A ⊆ left E (A.erase x) ∪ (({x} : Finset ℤ) ×ˢ row E x M) := by
      rintro ⟨z,t⟩ he
      obtain ⟨he,hz⟩ := mem_filter.mp he
      by_cases e : z = x
      · subst z
        exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,
          mem_row.mpr ⟨(mem_product.mp (h.left_sub he)).2,he⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨he,mem_erase.mpr ⟨e,hz⟩⟩)
    have er : right F B ⊆ right F (B.erase y) ∪ (col F y M ×ˢ ({y} : Finset ℤ)) := by
      rintro ⟨t,z⟩ he
      obtain ⟨he,hz⟩ := mem_filter.mp he
      by_cases e : z = y
      · subst z
        exact mem_union_right _ (mem_product.mpr ⟨mem_col.mpr
          ⟨(mem_product.mp (h.right_sub he)).1,he⟩,mem_singleton_self _⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨he,mem_erase.mpr ⟨e,hz⟩⟩)
    have lu := (card_le_card el).trans (card_union_le _ _)
    have ru := (card_le_card er).trans (card_union_le _ _)
    simp only [card_product,card_singleton,one_mul,mul_one] at lu ru
    refine ⟨A.erase x,(erase_subset _ _).trans al,B.erase y,(erase_subset _ _).trans br,
      by rw [card_erase_of_mem ax]; omega,by rw [card_erase_of_mem by']; omega,?_⟩
    rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_succ]
    change (row E x M).card + (col F y M).card ≤ _ at ol
    omega

theorem sweep (h : Geometry L M R E F) (t : ℕ) (hl : t ≤ L.card) (hr : t ≤ R.card) :
    E.card + F.card + t*M.card ≤ (L.card + R.card)*M.card + t*t := by
  obtain ⟨A,_,B,_,ac,bc,le⟩ := sweep_aux h t hl hr
  have el : left E A ⊆ A ×ˢ M := by
    intro e he
    obtain ⟨he,ha⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨ha,(mem_product.mp (h.left_sub he)).2⟩
  have er : right F B ⊆ M ×ˢ B := by
    intro e he
    obtain ⟨he,hb⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨(mem_product.mp (h.right_sub he)).1,hb⟩
  have l := card_le_card el
  have r := card_le_card er
  rw [card_product] at l r
  rw [← ac,← bc]
  nlinarith

private theorem optimize (g m t q : ℕ) (pay : 2*q + t*m + m*m ≤ g*m + t*t)
    (ht : 2*t ≤ m) (endpt : m ≤ 2*t+1 ∨ q ≤ t*m) :
    10*q ≤ g*g + 1 := by
  have pay' : 2*(q:ℤ) + t*m + m*m ≤ g*m + t*t := by exact_mod_cast pay
  have key : 10*(q:ℤ) ≤ g*g + 1 := by
    rcases endpt with mid|side
    · have lo : (m:ℤ) = 2*t ∨ (m:ℤ) = 2*t+1 := by omega
      rcases lo with e|e <;> rw [e] at pay' <;>
        nlinarith [sq_nonneg (2*(g:ℤ)-5*(m:ℤ)),sq_nonneg ((g:ℤ)-5*(t:ℤ)),
          sq_nonneg (2*(g:ℤ)-5*(2*(t:ℤ)+1))]
    · have side' : (q:ℤ) ≤ (t:ℤ)*m := by exact_mod_cast side
      have shift : (0:ℤ) ≤ (t:ℤ) * (m-2*(t:ℤ)) :=
        mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg ((g:ℤ)-2*(m:ℤ))]
  exact_mod_cast key

/-- A uniform quadratic constraint on the two reflection cuts. -/
theorem geometry_ten (h : Geometry L M R E F) {q : ℕ} (he : q ≤ E.card) (hf : q ≤ F.card) :
    10*q ≤ (L.card+M.card+R.card)^2 + 1 := by
  let t := min (M.card/2) (min L.card R.card)
  have hl : t ≤ L.card := by unfold t; omega
  have hr : t ≤ R.card := by unfold t; omega
  have sw := sweep h t hl hr
  rw [pow_two]
  apply optimize _ M.card t q
  · nlinarith
  · unfold t; omega
  by_cases hm : M.card ≤ 2*t+1
  · exact Or.inl hm
  right
  have Lb := he.trans (card_le_card h.left_sub)
  have Rb := hf.trans (card_le_card h.right_sub)
  rw [card_product] at Lb Rb
  rcases (show t = L.card ∨ t = R.card by unfold t;omega) with hl|hr
  · rwa [hl]
  · rwa [hr,mul_comm]

theorem regular_ten {S G : Finset ℤ} {k N : ℤ} (h : Window S G k N) (hn : 0 < N)
    (reg : ∀ a∈S, a<N ∨ ¬ N∣k) : 10*S.card ≤ G.card^2 + 1 := by
  have w := geometry_ten (actual_geometry h hn reg)
    (cut_card h hn reg _ (Or.inl rfl)).symm.le (cut_card h hn reg _ (Or.inr rfl)).symm.le
  rwa [(cut_partition G k N hn).2] at w

/-- Only the largest label can lose its second edge at an open endpoint. -/
theorem window_ten {S G : Finset ℤ} {k N : ℤ} (h : Window S G k N) :
    10*S.card ≤ G.card^2 + 11 := by
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have hn : 0 < N := (h.labels a ha).1.trans_le (h.labels a ha).2
    have small : Window (S.erase N) G k N :=
      ⟨fun _ hu => h.labels _ (mem_erase.mp hu).2,h.interior,
        fun _ hu => h.multiples _ (mem_erase.mp hu).2⟩
    have le := regular_ten small hn (by
      intro u hu
      obtain ⟨ne,hm⟩ := mem_erase.mp hu
      exact Or.inl (lt_of_le_of_ne (h.labels u hm).2 ne))
    by_cases hN : N ∈ S
    · rw [card_erase_of_mem hN] at le
      omega
    rw [erase_eq_of_notMem hN] at le
    omega
  · simp [not_nonempty_iff_eq_empty.mp hs]

end Erdos650Twelve.Sweep
#print axioms Erdos650Twelve.Sweep.sweep
#print axioms Erdos650Twelve.Sweep.geometry_ten
#print axioms Erdos650Twelve.Sweep.regular_ten
#print axioms Erdos650Twelve.Sweep.window_ten

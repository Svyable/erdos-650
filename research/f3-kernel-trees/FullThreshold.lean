import FirstFailure

/-! Exact unrestricted open-3N threshold. The upper propagation uses only
the definition of Good. Dilation creates a spare label even if N = m. -/
set_option autoImplicit false

namespace KernelClosure
open Erdos650Three Finset

theorem drop_spare {m r : ℕ} (h : Good (m+1) (r+1)) : Good m r := by
  classical
  intro N A hA size x hx
  by_cases hn : N = 0
  · have ha : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp (hA hi)
      omega
    have hle := SixteenApex.good_le h
    have emptyCard : A.card = 0 := by rw [ha,card_empty]
    have hr : r = 0 := by omega
    rw [hr]
    exact SixteenApex.good_zero m N A hA size x hx
  let E := A.image (fun a => 2*a)
  have one : 1 ∉ E := by
    intro h1
    obtain ⟨v,_,hv⟩ := mem_image.mp h1
    change 2*v=1 at hv
    omega
  have bound : insert 1 E ⊆ Icc 1 (2*N) := by
    intro y hy
    rcases mem_insert.mp hy with e|he
    · exact mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hA hv)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have sz : (insert 1 E).card = m+1 := by
    have inj : Function.Injective (fun a : ℕ => 2*a) := by
      intro i j hij
      change 2*i=2*j at hij
      omega
    rw [card_insert_of_notMem one,show E.card=A.card from card_image_of_injective _ inj,size]
  obtain ⟨a,b,ia,ib,mem,win,dvd⟩ := h (2*N) _ bound sz (2*x) (by linarith)
  obtain ⟨j,hj⟩ : ∃ j : Fin (r+1), ∀ i, i ≠ j → a i ≠ 1 := by
    by_cases ex : ∃ i, a i = 1
    · obtain ⟨i,hi⟩ := ex
      exact ⟨i,fun k hk e => hk (ia (e.trans hi.symm))⟩
    exact ⟨0,fun i _ e => ex ⟨i,e⟩⟩
  let T := (univ : Finset (Fin (r+1))).erase j
  have tc : Fintype.card T = r := by
    simp [T]
  let e := (Fintype.equivFinOfCardEq tc).symm
  let u : Fin r → Fin (r+1) := fun i => (e i).val
  have iu : Function.Injective u := fun _ _ he => e.injective (Subtype.ext he)
  have fact (i : Fin r) : ∃ v∈A, ∃ w : ℕ,
      a (u i) = 2*v ∧ b (u i) = 2*w ∧ v ∣ w := by
    have he := (mem_insert.mp (mem (u i))).resolve_left
      (hj (u i) (mem_erase.mp (e i).property).1)
    obtain ⟨v,hv,ev⟩ := mem_image.mp he
    obtain ⟨q,hq⟩ := dvd (u i)
    change 2*v = a (u i) at ev
    exact ⟨v,hv,v*q,ev.symm,by rw [hq,←ev,mul_assoc],dvd_mul_right _ _⟩
  let v := fun i => Classical.choose (fact i)
  have hv (i) : v i ∈ A := (Classical.choose_spec (fact i)).1
  let w := fun i => Classical.choose (Classical.choose_spec (fact i)).2
  have hw (i) : a (u i) = 2*v i ∧ b (u i) = 2*w i ∧ v i ∣ w i :=
    Classical.choose_spec (Classical.choose_spec (fact i)).2
  refine ⟨v,w,?_,?_,hv,?_,fun i => (hw i).2.2⟩
  · intro i j hij
    exact iu (ia ((hw i).1.trans (by rw [hij,(hw j).1])))
  · intro i j hij
    exact iu (ib ((hw i).2.1.trans (by rw [hij,(hw j).2.1])))
  · intro i
    obtain ⟨hl,hr⟩ := win (u i)
    rw [(hw i).2.1] at hl hr
    push_cast at hl hr
    constructor <;> linarith

theorem attained (m : ℕ) : Good m (f3 m) :=
  Nat.sSup_mem (s:={r : ℕ | Good m r}) ⟨0,SixteenApex.good_zero m⟩
    ⟨m,fun _ hr => SixteenApex.good_le hr⟩

theorem lower_of_good {m r : ℕ} (h : Good m r) : r ≤ f3 m :=
  le_csSup (show BddAbove {s : ℕ | Good m s} from
    ⟨m,fun _ hs => SixteenApex.good_le hs⟩) h

theorem f3_mono : Monotone f3 := by
  intro m n hmn
  apply lower_of_good
  intro N A bound sz x hx
  obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq (show m≤A.card by omega)
  obtain ⟨a,b,ha,hb,mem,win,dvd⟩ := attained m N B (Subset.trans hB bound) hcard x hx
  exact ⟨a,b,ha,hb,fun i => hB (mem i),win,dvd⟩

theorem f3_step (m : ℕ) : f3 (m+1) ≤ f3 m + 1 := by
  have h := attained (m+1)
  cases e : f3 (m+1) with
  | zero => omega
  | succ r =>
    rw [e] at h
    have := lower_of_good (drop_spare h)
    omega

theorem deficit_mono : Monotone (fun m : ℕ => m - f3 m) := by
  apply monotone_nat_of_le_succ
  intro m
  change m - f3 m ≤ m+1 - f3 (m+1)
  have := f3_step m
  omega

theorem unrestricted_threshold (m : ℕ) : f3 m < m ↔ 17 ≤ m := by
  constructor
  · intro h
    exact first_failure.2 (show m ∈ {n : ℕ | f3 n < n} from h)
  · intro hm
    have h := deficit_mono hm
    have h17 : f3 17 < 17 := first_failure.1
    change 17 - f3 17 ≤ m - f3 m at h
    omega

theorem perfect_iff (m : ℕ) : Good m m ↔ m ≤ 16 := by
  have h := unrestricted_threshold m
  constructor
  · intro hg
    have := lower_of_good hg
    omega
  · intro hm
    have he : f3 m = m := by have := SixteenApex.f3_le m; omega
    have hg := attained m
    rw [he] at hg
    exact hg

theorem exact_through_seventeen {m : ℕ} (hm : m ≤ 17) : f3 m = min m 16 := by
  have h := lower_of_good ((perfect_iff (min m 16)).2 (min_le_right _ _))
  have hl := h.trans (f3_mono (min_le_left m 16))
  have hu := SixteenApex.f3_le m
  have ht := unrestricted_threshold m
  omega

end KernelClosure

#print axioms KernelClosure.drop_spare
#print axioms KernelClosure.attained
#print axioms KernelClosure.lower_of_good
#print axioms KernelClosure.f3_mono
#print axioms KernelClosure.f3_step
#print axioms KernelClosure.deficit_mono
#print axioms KernelClosure.unrestricted_threshold
#print axioms KernelClosure.perfect_iff
#print axioms KernelClosure.exact_through_seventeen

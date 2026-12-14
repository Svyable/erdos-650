import WindowBudget
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Interval

set_option autoImplicit false
namespace WindowBudget
open Finset

def pairs (U : Marks) := (U ×ˢ U).filter (fun p => p.1 < p.2)

theorem pair_count (U : Marks) : 2*(pairs U).card + U.card ≤ U.card*U.card := by
  let P := pairs U
  let Q := P.image Prod.swap
  let T := U.image (fun z => (z,z))
  have dis : Disjoint P Q := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨q,hqq,rfl⟩ := mem_image.mp hq
    have g : q.1 < q.2 := (mem_filter.mp hqq).2
    have f : q.2 < q.1 := (mem_filter.mp hp).2
    omega
  have dis' : Disjoint (P ∪ Q) T := by
    rw [disjoint_left]
    intro p hp ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    rcases mem_union.mp hp with h|h
    · exact lt_irrefl z (mem_filter.mp h).2
    · obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
      have g : u < v := (mem_filter.mp hu).2
      simp at e
      omega
  have sub : (P ∪ Q) ∪ T ⊆ U ×ˢ U := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · rcases mem_union.mp h with t|t
      · exact (mem_filter.mp t).1
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp t
        exact mem_product.mpr (mem_product.mp (mem_filter.mp hq).1).symm
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨hz,hz⟩
  have eq : Q.card = P.card := by
    unfold Q
    apply card_image_of_injective
    intro i j h
    simpa using congrArg Prod.swap h
  have et : T.card = U.card := by
    unfold T
    apply card_image_of_injective
    intro i j h
    exact congrArg Prod.fst h
  have z := card_le_card sub
  rw [card_union_of_disjoint dis',card_union_of_disjoint dis,eq,et,card_product] at z
  change 2*P.card + U.card ≤ _
  omega

def decode (a N : ℤ) (p : ℤ × ℤ) :=
  if a ∣ gap p ∨ N < gap p then gap p / 2 else gap p

variable {k N a b : ℤ} {A D : Marks}

theorem charge (pb : 0 < b) (bn : b ≤ N) (act : b=N → ¬ N ∣ k)
    (cover : ∀ y, b ∣ y → k < y → y < k+3*N → y ∈ A)
    (miss : b ∉ (pairs (A.filter (fun z => ¬ a ∣ z))).image (decode a N)) :
    a ∣ 2*b ∧ (a ∣ b ∨ 3*N ≤ 4*b) := by
  by_cases ab : a ∣ b
  · exact ⟨ab.trans (Int.dvd_mul_left 2 b),.inl ab⟩
  let x := (edge k b).2
  obtain ⟨_,l,r,_,dx⟩ := across k b pb
  change k < x at l
  change x ≤ k+b at r
  change b ∣ x at dx
  have hit (u v : ℤ) (du : b ∣ u) (dv : b ∣ v) (lo : k < u) (hi : v < k+3*N)
      (nu : ¬ a ∣ u) (nv : ¬ a ∣ v)
      (dist : v-u=b ∨ (v-u=2*b ∧ (a ∣ 2*b ∨ N < 2*b))) : False := by
    have lt : u < v := by omega
    apply miss
    refine mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨cover u du lo (by omega),nu⟩,
       mem_filter.mpr ⟨cover v dv (by omega) hi,nv⟩⟩,lt⟩,?_⟩
    change (if a ∣ v-u ∨ N < v-u then (v-u)/2 else v-u) = b
    rcases dist with e|⟨e,h⟩
    · rw [e,if_neg (not_or.mpr ⟨ab,bn.not_gt⟩)]
    · rw [e,if_pos h]; omega
  have d1 := Int.dvd_add dx (dvd_refl b)
  have d2 := Int.dvd_add d1 (dvd_refl b)
  have d3 := Int.dvd_add d2 (dvd_refl b)
  have nextOff (u : ℤ) (g : a ∣ u) : ¬ a ∣ u+b := by
    intro t
    apply ab
    simpa using Int.dvd_sub t g
  have third : x+b+b < k+3*N := by
    by_contra! t
    have e : b=N := by omega
    apply act e
    rw [← e,show k=x-b by omega]
    exact Int.dvd_sub dx (dvd_refl b)
  by_cases g : a ∣ x+b
  · have n0 : ¬ a ∣ x := fun t => nextOff _ t g
    have n2 := nextOff _ g
    have ret (h : a ∣ 2*b ∨ N < 2*b) : False :=
      hit _ _ dx d2 l third n0 n2 (.inr ⟨by omega,h⟩)
    by_cases half : a ∣ 2*b
    · exact (ret (.inl half)).elim
    have h : 2*b ≤ N := by by_contra! t; exact ret (.inr t)
    have n3 : ¬ a ∣ x+b+b+b := by
      intro t
      apply half
      rw [show 2*b=x+b+b+b-(x+b) by omega]
      exact Int.dvd_sub t g
    exact (hit _ _ d2 d3 (by omega) (by omega) n2 n3 (.inl (by omega))).elim
  by_cases h : a ∣ x
  · have anc : a ∣ x+b+b := by
      by_contra t
      exact hit _ _ d1 d2 (by omega) third g t (.inl (by omega))
    have half : a ∣ 2*b := by
      rw [show 2*b=x+b+b-x by omega]
      exact Int.dvd_sub anc h
    refine ⟨half,.inr ?_⟩
    by_contra! small
    exact hit _ _ d1 d3 (by omega) (by omega) g (nextOff _ anc) (.inr ⟨by omega,.inl half⟩)
  exact (hit _ _ dx d1 l (by omega) h g (.inl (by omega))).elim

private def indices (a N : ℤ) : Marks :=
  if N < 4*a then
    if 2*N < 7*a then {2,4,5,6} else {2,4,6,7}
  else {2,4,5,6,7,8,9,10}

private theorem idxBound (a N : ℤ) :
    (indices a N).card ≤ if N < 4*a then 4 else 8 := by
  unfold indices
  split_ifs <;> decide

set_option maxHeartbeats 1000000 in
private theorem index_mem (pa : 0 < a) (thin : 3*a < N) (cap : 3*N ≤ 16*a)
    (pb : 0 < b) (bn : b ≤ N) (e : a ∣ 2*b) (alt : a ∣ b ∨ 3*N ≤ 4*b) :
    ∃ i ∈ indices a N, a*i = 2*b := by
  obtain ⟨i,hi⟩ := e
  have pos : 0 < i := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos pa.le h
    omega
  have max : i ≤ 10 := by
    by_contra! t
    have := mul_le_mul_of_nonneg_left (show 11 ≤ i by omega) pa.le
    omega
  have parity : (∃ j : ℤ, i=2*j) ∨ 3*N ≤ 4*b := by
    rcases alt with ⟨j,hj⟩|h
    · left
      refine ⟨j,mul_left_cancel₀ pa.ne' ?_⟩
      rw [← hi,hj]; ring
    · exact .inr h
  refine ⟨i,?_,hi.symm⟩
  unfold indices
  split_ifs <;> simp only [mem_insert,mem_singleton] <;>
    interval_cases i <;> rcases parity with ⟨j,hj⟩|h <;> omega

theorem Data.countOff (d : Data k N D A) (pa : 0 < a)
    (thin : 3*a < N) (cap : 3*N ≤ 16*a) :
    D.card ≤ (pairs (A.filter (fun z => ¬ a ∣ z))).card +
      (if N < 4*a then 4 else 8) := by
  let P := pairs (A.filter (fun z => ¬ a ∣ z))
  let F := fun p => 2 * decode a N p
  let G := fun i => a*i
  have sub : D.image (fun b => 2*b) ⊆ P.image F ∪ (indices a N).image G := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨pb,bn⟩ := d.bounds _ hb
    by_cases t : b ∈ P.image (decode a N)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp t
      exact mem_union_left _ (mem_image_of_mem F hp)
    obtain ⟨e,u⟩ := charge pb bn (fun eq => d.active (eq ▸ hb)) (d.covers b hb) t
    exact mem_union_right _ (mem_image.mpr (index_mem pa thin cap pb bn e u))
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ (by intro i j hij; dsimp at hij; omega)] at h
  exact h.trans (Nat.add_le_add card_image_le (card_image_le.trans (idxBound a N)))

private theorem run (d : Data k N D A) (ha : a ∈ D)
    (x : ℤ) (hx : a ∣ x) (lo : k < x) (m : ℕ)
    (hi : x + (m-1 : ℤ)*a < k+3*N) : m ≤ (part a A).card := by
  have pa := (d.bounds a ha).1
  let f := fun i : ℕ => x+(i : ℤ)*a
  have inj : Function.Injective f := by
    intro i j t
    exact Int.ofNat_inj.mp (mul_right_cancel₀ pa.ne' (add_left_cancel t))
  have sub : (range m).image f ⊆ part a A := by
    intro y hy
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
    have lt := mem_range.mp hi'
    have low := mul_nonneg (Int.natCast_nonneg i) pa.le
    have top := mul_le_mul_of_nonneg_right (show (i : ℤ) ≤ (m : ℤ)-1 by omega) pa.le
    have div : a ∣ f i := Int.dvd_add hx (Int.dvd_mul_left _ _)
    exact mem_filter.mpr ⟨d.covers a ha _ div (by unfold f; omega) (by unfold f; omega),div⟩
  simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub

theorem Data.noFour (d : Data k N D A) (ha : a ∈ D)
    (marks : A.card ≤ 15) (many : A.card ≤ D.card)
    (u : ℤ) (du : a ∣ u) (lo : k+N < u) : k+2*N < u+3*a := by
  by_contra! hi
  have pa := (d.bounds a ha).1
  obtain ⟨_,l,r,_,dx⟩ := across k a pa
  have total : (part a A).card + (A.filter (fun z => ¬ a ∣ z)).card = A.card :=
    card_filter_add_card_filter_not (fun z => a ∣ z)
  have cap : 3*N ≤ 16*a := by
    by_contra! t
    have := run d ha _ dx l 16 (by norm_num; omega)
    omega
  have ten := run d ha (u-3*a) (Int.dvd_sub du (Int.dvd_mul_left 3 a))
    (by omega) 10 (by norm_num; omega)
  let U := A.filter (fun z => ¬ a ∣ z)
  have pc := pair_count U
  have count := d.countOff pa (by omega) cap
  change D.card ≤ (pairs U).card + _ at count
  change (part a A).card + U.card = _ at total
  by_cases s : N < 4*a
  · rw [if_pos s] at count
    have small : U.card ≤ 5 := by omega
    generalize U.card = t at pc total small
    interval_cases t <;> omega
  · rw [if_neg s] at count
    have := run d ha _ dx l 11 (by norm_num; omega)
    have small : U.card ≤ 4 := by omega
    generalize U.card = t at pc total small
    interval_cases t <;> omega

end WindowBudget
#print axioms WindowBudget.Data.noFour

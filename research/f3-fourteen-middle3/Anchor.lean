import WindowBudget

namespace WindowBudget
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {k N a : ℤ} {D A : Marks}

private def pairs (T : Marks) := (T ×ˢ T).filter fun e => e.1 < e.2
private def decode (a N : ℤ) (e : ℤ × ℤ) :=
  if a ∣ e.2-e.1 ∨ N < e.2-e.1 then (e.2-e.1)/2 else e.2-e.1

private lemma price (T : Marks) : 2*(pairs T).card + T.card ≤ T.card*T.card := by
  let R := (pairs T).image Prod.swap
  have sub : pairs T ∪ R ⊆ T.offDiag := by
    intro e he
    rcases mem_union.mp he with h|h
    · obtain ⟨p,l⟩ := mem_filter.mp h
      exact mem_offDiag.mpr ⟨(mem_product.mp p).1,(mem_product.mp p).2,l.ne⟩
    obtain ⟨⟨x,y⟩,hpair,rfl⟩ := mem_image.mp h
    obtain ⟨p,l⟩ := mem_filter.mp hpair
    exact mem_offDiag.mpr ⟨(mem_product.mp p).2,(mem_product.mp p).1,l.ne.symm⟩
  have dis : Disjoint (pairs T) R := by
    rw [disjoint_left]
    intro e h g
    obtain ⟨⟨x,y⟩,p,rfl⟩ := mem_image.mp g
    exact (mem_filter.mp p).2.not_gt (mem_filter.mp h).2
  have u := card_le_card sub
  unfold R at u dis
  rw [card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective,offDiag_card] at u
  have : T.card ≤ T.card*T.card := by
    cases T.card with
    | zero => decide
    | succ n => exact Nat.le_mul_of_pos_left _ (by omega)
  omega

private lemma charge (h : Data k N D A) {b : ℤ} (hb : b ∈ D) (off : ¬ a ∣ b)
    (ok : a ∣ 2*b → 4*b < 3*N) :
    b ∈ (pairs (A \ part a A)).image (decode a N) := by
  obtain ⟨p,q⟩ := h.bounds b hb
  let x := (edge k b).2
  obtain ⟨_,lo,hi,_,dv⟩ := across k b p
  change k < x at lo
  change x ≤ k+b at hi
  change b ∣ x at dv
  have strict : x+2*b < k+3*N := by
    by_contra! bad
    have e : N=b := by omega
    subst N
    apply h.active hb
    rw [show k=x-b by omega]
    exact Int.dvd_sub dv (dvd_refl _)
  have mem (y : ℤ) (d : b ∣ y) (l : k < y) (r : y < k+3*N) (n : ¬ a ∣ y) :
      y ∈ A \ part a A := mem_sdiff.mpr ⟨h.covers b hb y d l r,fun g => n (mem_filter.mp g).2⟩
  have f (y : ℤ) (d : b ∣ y) (l : k < y) (r : y+b < k+3*N)
      (n : ¬ a ∣ y) (m : ¬ a ∣ y+b) :
      b ∈ (pairs (A \ part a A)).image (decode a N) := by
    refine mem_image.mpr ⟨(y,y+b),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem y d l (by omega) n,mem _ (Int.dvd_add d (dvd_refl b)) (by omega) r m⟩,
      show y < y+b by omega⟩,?_⟩
    simp [decode,off,not_lt.mpr q]
  have nextOff (y : ℤ) (d : a ∣ y) : ¬ a ∣ y+b := by
    intro e
    exact off (by simpa using Int.dvd_sub e d)
  have twice (y : ℤ) (d : b ∣ y) (l : k < y) (r : y+2*b < k+3*N)
      (n : ¬ a ∣ y) (m : ¬ a ∣ y+2*b) (e : a ∣ 2*b ∨ N < 2*b) :
      b ∈ (pairs (A \ part a A)).image (decode a N) := by
    refine mem_image.mpr ⟨(y,y+2*b),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem y d l (by omega) n,mem _ (Int.dvd_add d (Int.dvd_mul_left _ _)) (by omega) r m⟩,
      show y < y+2*b by omega⟩,?_⟩
    simp [decode,e]
  by_cases u : a ∣ x
  · have v := nextOff x u
    by_cases w : a ∣ x+2*b
    · have e : a ∣ 2*b := by simpa using Int.dvd_sub w u
      have := ok e
      exact twice _ (Int.dvd_add dv (dvd_refl b)) (by omega) (by omega) v (fun g => v (by simpa using Int.dvd_sub g e)) (.inl e)
    exact f _ (Int.dvd_add dv (dvd_refl b)) (by omega) (by omega) v
      (by rw [show x+b+b=x+2*b by omega];exact w)
  by_cases v : a ∣ x+b
  · have w := nextOff _ v
    have w' : ¬ a ∣ x+2*b := by rwa [show x+2*b=x+b+b by omega]
    by_cases e : a ∣ 2*b ∨ N < 2*b
    · exact twice x dv lo strict u w' e
    have g : ¬ a ∣ x+b+b+b := by
      intro z
      apply e
      left
      rw [show 2*b=x+b+b+b-(x+b) by omega]
      exact Int.dvd_sub z v
    exact f _ (Int.dvd_add (Int.dvd_add dv (dvd_refl b)) (dvd_refl b)) (by omega) (by omega) w g
  exact f x dv lo (by omega) u v

private lemma mass (h : Data k N D A) (ha : a ∈ D) (m : ℕ) (fit : (m:ℤ)*a < 3*N) :
    m ≤ (part a A).card := by
  have p := (h.bounds a ha).1
  let x := (edge k a).2
  obtain ⟨_,lo,hi,_,dv⟩ := across k a p
  change k < x at lo
  change x ≤ k+a at hi
  let f := fun i : ℕ => x+(i:ℤ)*a
  have sub : (range m).image f ⊆ part a A := by
    intro z hz
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    have u := mem_range.mp hi'
    have b := Int.mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ (m:ℤ) by omega) p.le
    rw [Int.add_mul,Int.one_mul] at b
    have c := Int.mul_nonneg (show (0:ℤ) ≤ i by omega) p.le
    have d : a ∣ f i := Int.dvd_add dv (Int.dvd_mul_left _ _)
    exact mem_filter.mpr ⟨h.covers _ ha _ d (by unfold f;omega) (by unfold f;omega),d⟩
  have inj : Function.Injective f := by
    intro i j e
    have t : (i:ℤ)*a=(j:ℤ)*a := Int.add_left_cancel e
    rcases lt_trichotomy (i:ℤ) (j:ℤ) with l|l|l
    · have := Int.mul_lt_mul_of_pos_right l p;omega
    · omega
    · have := Int.mul_lt_mul_of_pos_right l p;omega
  have b := card_le_card sub
  rwa [card_image_of_injective _ inj,card_range] at b

private def top (a N : ℤ) (D : Marks) :=
  D.filter fun b => ¬ a ∣ b ∧ a ∣ 2*b ∧ 3*N ≤ 4*b

private lemma topBound (h : Data k N D A) (p : 0 < a) (q : N < 6*a) :
    (top a N D).card ≤ 2 ∧ (N < 4*a → (top a N D).card ≤ 1) := by
  let T := top a N D
  by_cases e : T.Nonempty
  · let x := T.min' e
    have hx : x ∈ T := min'_mem T e
    obtain ⟨_,nx,dx,lx⟩ := mem_filter.mp hx
    have dif (b : ℤ) (hb : b ∈ T) : b=x ∨ (b=x+a ∧ 4*a ≤ N) := by
      obtain ⟨m,nb,db,_⟩ := mem_filter.mp hb
      have := (h.bounds b m).2
      have le : x ≤ b := min'_le T b hb
      obtain ⟨i,ei⟩ := dx
      obtain ⟨j,ej⟩ := db
      have odd (z r : ℤ) (n : ¬ a ∣ z) (d : 2*z=a*r) : r%2=1 := by
        by_contra bad
        apply n
        refine ⟨r/2,?_⟩
        have g := congrArg (fun s : ℤ => a*s) (show r=r/2+r/2 by omega)
        change a*r=a*(r/2+r/2) at g
        rw [Int.mul_add] at g
        omega
      have oi := odd x i nx ei
      have oj := odd b j nb ej
      by_cases r : i=j
      · subst j;omega
      have lt : i < j := by
        by_contra! u
        have v := Int.mul_lt_mul_of_pos_left (show j<i by omega) p
        omega
      have g := Int.mul_le_mul_of_nonneg_left (show i+2≤j by omega) p.le
      rw [Int.mul_add] at g
      have f : j=i+2 := by
        by_contra bad
        have v := Int.mul_le_mul_of_nonneg_left (show i+3≤j by omega) p.le
        rw [Int.mul_add] at v
        omega
      rw [f,Int.mul_add] at ej
      omega
    constructor
    · have sub : T ⊆ {x,x+a} := by
        intro b hb
        rcases dif b hb with r|⟨r,_⟩ <;> simp [r]
      exact (card_le_card sub).trans (by simp [show x ≠ x+a by omega])
    · intro sm
      have sub : T ⊆ {x} := fun b hb => mem_singleton.mpr ((dif b hb).resolve_right (by omega))
      exact (card_le_card sub).trans (by simp)
  have z : T.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp e)
  change T.card ≤ 2 ∧ (N < 4*a → T.card ≤ 1)
  omega

/-- No label accounts for ten marks anywhere in the full window. -/
theorem Data.markCap (h : Data k N D A) (ha : a ∈ D) (marks : A.card ≤ 15)
    (labels : A.card ≤ D.card) : (part a A).card ≤ 9 := by
  by_contra! total
  have p := (h.bounds a ha).1
  let T := A \ part a A
  have size : T.card + (part a A).card = A.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have q : N < 6*a := by
    by_contra! u
    have := mass h ha 16 (by change 16*a < 3*N;omega)
    omega
  obtain ⟨large,small⟩ := topBound h p q
  have count (m : ℕ) (cap : N < ((m:ℤ)+1)*a) :
      D.card ≤ m + (top a N D).card + (pairs T).card := by
    let R := (range m).image fun i : ℕ => ((i:ℤ)+1)*a
    let V := (pairs T).image (decode a N)
    have sub : D ⊆ R ∪ top a N D ∪ V := by
      intro b hb
      by_cases e : a ∣ b
      · obtain ⟨z,rfl⟩ := e
        obtain ⟨lo,hi⟩ := h.bounds _ hb
        have pos : 0 < z := by
          by_contra! hz
          have v := Int.mul_le_mul_of_nonneg_left hz p.le
          rw [Int.mul_zero] at v
          omega
        have le : z ≤ (m:ℤ) := by
          by_contra! hz
          have v := Int.mul_le_mul_of_nonneg_right (show (m:ℤ)+1≤z by omega) p.le
          rw [Int.mul_comm z] at v
          omega
        refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨z.toNat-1,mem_range.mpr (by omega),?_⟩))
        rw [show ((z.toNat-1:ℕ):ℤ)+1=z by omega,Int.mul_comm]
      by_cases g : a ∣ 2*b ∧ 3*N ≤ 4*b
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb,e,g⟩))
      exact mem_union_right _ (charge h hb e (by omega))
    have a1 := card_le_card sub
    have a2 := card_union_le (R ∪ top a N D) V
    have a3 := card_union_le R (top a N D)
    have a4 : R.card ≤ m := card_image_le.trans (card_range m).le
    have a5 : V.card ≤ (pairs T).card := card_image_le
    omega
  have t := price T
  by_cases lo : N < 4*a
  · have u := count 3 (by change N < 4*a;omega)
    have v := small lo
    have f := Nat.mul_le_mul_left T.card (show T.card ≤ 5 by omega)
    omega
  have u := count 5 (by change N < 6*a;omega)
  have v := mass h ha 11 (by change 11*a < 3*N;omega)
  have f := Nat.mul_le_mul_left T.card (show T.card ≤ 4 by omega)
  omega

theorem Data.stride (h : Data k N D A) (ha : a ∈ D) (marks : A.card ≤ 15)
    (labels : A.card ≤ D.card) : 3*N ≤ 10*a := by
  by_contra! sm
  have := mass h ha 10 sm
  have := h.markCap ha marks labels
  omega

theorem Data.sixteen (h : Data k N D A) (ha : a ∈ D) (marks : A.card ≤ 15)
    (labels : A.card ≤ D.card) : (part a (bandM k N A)).card ≤ 3 := by
  by_contra! bad
  obtain ⟨⟨c,_⟩,d,_⟩ := h.cuts
  obtain ⟨l,r,_⟩ := budgets (h.window ha) c d (card_pos.mp (by omega))
  have total : 10 ≤ (part a A).card := by
    have bc := band_count k N (part a A)
    have left : bandL k N (part a A) = part a (bandL k N A) := by
      ext x; simp [bandL,part,and_assoc,and_comm,and_left_comm]
    have mid : bandM k N (part a A) = part a (bandM k N A) := by
      ext x; simp [bandM,part,and_assoc,and_comm,and_left_comm]
    have right : bandR k N (part a A) = part a (bandR k N A) := by
      ext x; simp [bandR,part,and_assoc,and_comm]
    rw [left,mid,right] at bc
    omega
  exact (h.markCap ha marks labels).not_gt total

end WindowBudget
#print axioms WindowBudget.Data.markCap
#print axioms WindowBudget.Data.stride
#print axioms WindowBudget.Data.sixteen

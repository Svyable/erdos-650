import Profiles

namespace Erdos650PureThree.Profile

private def tot {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum
private theorem add {α : Type} (l : List α) (f g : α → Nat) :
    tot l (fun a => f a + g a) = tot l f + tot l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tot at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem zero {α : Type} (l : List α) : tot l (fun _ => 0) = 0 := by
  induction l <;> simp_all [tot]

private theorem swap {α β : Type} (l : List α) (r : List β) (f : α → β → Nat) :
    tot l (fun x => tot r (f x)) = tot r (fun y => tot l (fun x => f x y)) := by
  induction l with
  | nil => exact (zero r).symm
  | cons a l ih =>
    change tot r (f a) + tot l (fun x => tot r (f x)) =
      tot r (fun y => f a y + tot l (fun x => f x y))
    rw [ih,add]

private theorem mono {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) : tot l f ≤ tot l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a (by simp)) (ih (by
      intro b hb; exact h b (by simp [hb])))

private theorem card {α : Type} (l : List α) (p : α → Bool) :
    tot l (fun x => if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tot at *
    cases h : p a <;> simp [h,ih,Nat.add_comm]

private theorem cover {α : Type} [DecidableEq α] {L : List α} (nd : L.Nodup)
    (R : List α) (sub : ∀ a ∈ L, a ∈ R) : L.length ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have h := ih ht (R.erase a) (by
      intro p hp
      have ne : p ≠ a := fun e => ha (e ▸ hp)
      exact (List.mem_erase_of_ne ne).mpr (sub p (by simp [hp])))
    rw [List.length_erase_of_mem mem] at h
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

private theorem image {α β : Type} [DecidableEq β] {L : List α} (nd : L.Nodup)
    (f : α → β) (R : List β) (inj : ∀ a b, f a = f b → a = b)
    (sub : ∀ a ∈ L, f a ∈ R) : L.length ≤ R.length := by
  have n : (L.map f).Nodup :=
    List.pairwise_map.mpr (nd.imp (by intro a b ne e; exact ne (inj a b e)))
  have z := cover n R (by
    intro b h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact sub a ha)
  rwa [List.length_map] at z

private theorem restrict (L : List Int) (p : Int → Bool) (f : Int → Nat)
    (h : ∀ x ∈ L, p x = false → f x = 0) : tot L f = tot (L.filter p) f := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    have t := ih (by intro b hb; exact h b (by simp [hb]))
    unfold tot at *
    cases e : p a
    · simp [e,h a (by simp) e,t]
    · simp [e,t]

private theorem square (L : List Int) (p : Int → Bool) (f : Int → Int → Nat)
    (h : ∀ x ∈ L, ∀ y ∈ L, f x y ≠ 0 → p x = true ∧ p y = true) :
    tot L (fun x => tot L (f x)) =
    tot (L.filter p) (fun x => tot (L.filter p) (f x)) := by
  rw [restrict L p (fun x => tot L (f x)) (by
    intro x hx e
    apply Nat.eq_zero_of_le_zero
    rw [← zero L]
    apply mono
    intro y hy
    by_cases z : f x y = 0
    · exact Nat.le_of_eq z
    · have := (h x hx y hy z).1; simp_all)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  apply restrict
  intro y hy e
  by_cases z : f x y = 0
  · exact z
  · have := (h x (List.mem_filter.mp hx).1 y hy z).2; simp_all

private def W (E : List Cell) (t x y : Int) : Nat :=
  if x ≠ y ∧ (x,y+t) ∈ E ∧ (y,x+t) ∈ E then 1 else 0

private theorem directed (E : List Cell) (t : Int) (A : List Int) :
    tot A (fun x => tot A (W E t x)) = 2 * edges (W E) t A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change W E t a a + tot A (W E t a) +
      tot A (fun x => W E t x a + tot A (W E t x)) = 2 * (tot A (W E t a) + edges (W E) t A)
    have sym : (fun x => W E t x a) = W E t a := by
      funext x
      unfold W
      simp [ne_comm,and_comm]
    rw [add,sym,ih,show W E t a a = 0 by simp [W]]
    omega

private theorem constSum {α : Type} (l : List α) (n : Nat) :
    tot l (fun _ => n) = l.length * n := by
  induction l <;> simp_all [tot,Nat.succ_mul,Nat.add_comm]

private theorem group (E : List Cell) (T : List Int) (f : Cell → Int)
    (nd : T.Nodup) (sub : ∀ p ∈ E, f p ∈ T) :
    tot T (fun t => (E.filter fun p => f p == t).length) = E.length := by
  have h (p) (hp : p ∈ E) : tot T (fun t => if f p == t then 1 else 0) = 1 := by
    rw [card]
    have n := List.Pairwise.filter (fun t => f p == t) nd
    have eq : (T.filter fun t => f p == t).Perm [f p] := by
      apply (List.perm_ext_iff_of_nodup n (by simp)).mpr
      intro x
      simp only [List.mem_filter,beq_iff_eq,List.mem_singleton]
      constructor
      · exact fun z => z.2.symm
      · intro e; subst x; exact ⟨sub p hp,rfl⟩
    exact eq.length_eq
  have a := swap T E (fun t p => if f p == t then 1 else 0)
  simp only [card] at a
  rw [a]
  change tot E (fun p => (T.filter fun t => f p == t).length) = _
  have e : E.map (fun p => (T.filter fun t => f p == t).length) = E.map (fun _ => 1) := by
    apply List.map_congr_left
    intro p hp
    rw [← card]
    exact h p hp
  unfold tot
  rw [e]
  exact (constSum E 1).trans (Nat.mul_one _)

private def U (E : List Cell) (L : List Int) (s : Int) :=
  L.filter fun x => E.contains (x,s-x)

private def A (L R : List Int) (t : Int) :=
  L.filter fun x => R.contains (x+t)

private def V (E : List Cell) (s x y : Int) : Nat :=
  if x ≠ y ∧ (x,s-x) ∈ E ∧ (y,s-y) ∈ E then 1 else 0

private theorem off (l : List Int) (nd : l.Nodup) :
    tot l (fun x => tot l (fun y => if x ≠ y then 1 else 0)) = l.length * (l.length-1) := by
  rw [← constSum]
  unfold tot
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have e : (l.filter fun y => decide (x ≠ y)).Perm (l.erase x) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ nd) (nd.erase x)).mpr
    intro y
    by_cases h : y = x
    · subst y; simp [nd.not_mem_erase]
    · simp [List.mem_erase_of_ne h,Ne.symm h]
  have k := card l (fun y => decide (x ≠ y))
  simp only [decide_eq_true_eq,e.length_eq,List.length_erase_of_mem hx] at k
  exact k

private theorem sumSquare (E : List Cell) (L : List Int) (nd : L.Nodup) (s : Int) :
    tot L (fun x => tot L (V E s x)) = (U E L s).length * ((U E L s).length-1) := by
  rw [square L (fun x => E.contains (x,s-x)) (V E s) (by
    intro x _ y _ h; simp [V] at h; simp [h.2.1,h.2.2])]
  have n : (U E L s).Nodup := List.Pairwise.filter _ nd
  rw [← off _ n]
  unfold tot U
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  simp at hx hy
  simp [V,hx.2,hy.2]

private theorem transport (E : List Cell) (L R S T : List Int) (sn : S.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (allT : ∀ x ∈ L, ∀ y ∈ R, y-x ∈ T) (x : Int) (hx : x ∈ L) (y : Int) :
    tot S (fun s => V E s x y) ≤ tot T (fun t => W E t x y) := by
  let p := fun s => decide (x ≠ y ∧ (x,s-x) ∈ E ∧ (y,s-y) ∈ E)
  let q := fun t => decide (x ≠ y ∧ (x,y+t) ∈ E ∧ (y,x+t) ∈ E)
  have h := image (List.Pairwise.filter p sn) (fun s => s-y-x) (T.filter q)
    (by intro a b e; omega) (by
      intro s hs
      simp [p] at hs
      have m := allT x hx (s-y) (inside (y,s-y) hs.2.2.2).2
      simp [q,m,hs.2.1,show y+(s-y-x) = s-x by omega,
        show x+(s-y-x) = s-y by omega,hs.2.2.1,hs.2.2.2])
  rw [← card,← card] at h
  simpa [V,W,p,q] using h

private theorem twice (T : List Int) (f : Int → Nat) :
    tot T (fun t => 2*f t) = 2 * tot T f := by
  induction T <;> simp_all [tot,Nat.mul_add]

private theorem cross (E : List Cell) (L R S T : List Int) (ln : L.Nodup) (sn : S.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (allT : ∀ x ∈ L, ∀ y ∈ R, y-x ∈ T) :
    twiceCollisions (S.map fun s => (U E L s).length) ≤
      2 * pairs (W E) (T.map fun t => (t,A L R t)) := by
  have eq (t) : tot L (fun x => tot L (W E t x)) = 2 * edges (W E) t (A L R t) := by
    rw [square L (fun x => R.contains (x+t)) (W E t) (by
      intro x _ y _ h
      simp [W] at h
      exact ⟨by simpa using (inside (y,x+t) h.2.2).2,
        by simpa using (inside (x,y+t) h.2.1).2⟩)]
    exact directed E t _
  unfold twiceCollisions pairs
  rw [List.map_map,List.map_map]
  change tot S (fun s => (U E L s).length * ((U E L s).length-1)) ≤
    2 * tot T (fun t => edges (W E) t (A L R t))
  rw [← twice]
  simp only [← sumSquare E L ln,← eq]
  rw [swap S L,swap T L]
  apply mono
  intro x hx
  rw [swap S L,swap T L]
  exact mono _ _ _ (fun y _ => transport E L R S T sn inside allT x hx y)
private theorem perm_sum {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k


private theorem row_cap (E : List Cell) (L : List Int) (ln : L.Nodup)
    (allL : ∀ p ∈ E, p.1 ∈ L) (t : Int) (B : List Int)
    (bn : B.Nodup) (sub : ∀ x ∈ B, x ∈ L) :
    2 * edges (W E) t B ≤ E.length := by
  rw [← directed,← group E L Prod.fst ln allL]
  let f := fun x => (E.filter fun p => p.1 == x).length
  have s : tot B f ≤ tot L f := by
    let p := fun x => B.contains x
    have perm : B.Perm (L.filter p) := by
      apply (List.perm_ext_iff_of_nodup bn (List.Pairwise.filter _ ln)).mpr
      intro x
      simp [p]
      exact fun hx => sub x hx
    unfold tot
    rw [perm_sum (perm.map f)]
    have h : tot L (fun x => if p x then f x else 0) = tot (L.filter p) f := by
      rw [restrict L p _ (by intro x _ e; simp [e])]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      simp [(List.mem_filter.mp hx).2]
    change tot (L.filter p) f ≤ tot L f
    rw [← h]
    apply mono
    intro x _
    split <;> omega
  apply Nat.le_trans _ s
  apply mono
  intro x _
  let k := fun y => decide (x ≠ y ∧ (x,y+t) ∈ E ∧ (y,x+t) ∈ E)
  have h := image (List.Pairwise.filter k bn) (fun y => (x,y+t))
    (E.filter fun p => p.1 == x) (by intro a b e; simp at e; omega)
    (by intro y hy; simp [k] at hy; simp [hy.2.2.1])
  rw [← card] at h
  simp only [k,decide_eq_true_eq] at h
  exact h

private theorem budget_grid (E : List Cell) (L R T : List Int)
    (tn : T.Nodup) (en : E.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (inj : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (allT : ∀ x ∈ L, ∀ y ∈ R, y-x ∈ T) :
    cost (T.map fun t => (t,A L R t)) + E.length ≤ L.length * R.length := by
  have allE (p) (hp : p ∈ E) := allT _ (inside p hp).1 _ (inside p hp).2
  rw [← group E T step tn allE]
  unfold cost
  rw [List.map_map]
  change tot T (fun t => (A L R t).length - 1) + _ ≤ _
  rw [← add]
  refine Nat.le_trans (show _ ≤ tot T (fun t => (A L R t).length) from ?_) ?_
  · apply mono
    intro t _
    let F := E.filter fun p => step p == t
    have n : F.Nodup := List.Pairwise.filter _ en
    have one : F.length ≤ 1 := by
      cases e : F with
      | nil => simp
      | cons p ps =>
        have m : p ∈ F := by rw [e]; simp
        have h := cover n [p] (by
          intro q hq
          simp [F] at hq m
          exact List.mem_singleton.mpr (inj q hq.1 p m.1 (by omega)))
        rw [e] at h
        exact h
    change (A L R t).length - 1 + F.length ≤ _
    by_cases e : F = []
    · simp [e]
    · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ e
      simp [F] at hp
      have a : p.1 ∈ A L R t := by
        obtain ⟨x,y⟩ := inside p hp.1
        simp [A,x,show p.1+t = p.2 by unfold step at hp; omega,y]
      have := List.length_pos_of_mem a
      omega
  · unfold A
    simp only [← card]
    rw [swap,← constSum L R.length]
    apply mono
    intro x _
    rw [card]
    exact image (List.Pairwise.filter _ tn) (fun t => x+t) R
      (by intro a b h; omega) (by intro t h; simpa using (List.mem_filter.mp h).2)

private theorem sum_count (E : List Cell) (L S : List Int) (en : E.Nodup)
    (ln : L.Nodup) (sn : S.Nodup)
    (allL : ∀ p ∈ E, p.1 ∈ L) (mid : ∀ p ∈ E, p.1+p.2 ∈ S) :
    (S.map fun s => (U E L s).length).sum = E.length := by
  rw [← group E S (fun p => p.1+p.2) sn mid]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  let F := E.filter fun p => p.1+p.2 == s
  have n : F.Nodup := List.Pairwise.filter _ en
  have h : ((U E L s).map fun x => (x,s-x)).Perm F := by
    have d : (U E L s).Nodup := List.Pairwise.filter _ ln
    apply (List.perm_ext_iff_of_nodup (List.pairwise_map.mpr
      (d.imp (by intro a b ne eq; exact ne (congrArg Prod.fst eq)))) n).mpr
    rintro ⟨x,y⟩
    simp [U,F]
    constructor
    · rintro ⟨z,⟨_,he⟩,rfl,e⟩
      subst y
      exact ⟨he,by omega⟩
    · rintro ⟨he,e⟩
      have a := allL (x,y) he
      exact ⟨x,⟨a,by rwa [show s-x = y by omega]⟩,rfl,by omega⟩
  have := h.length_eq
  rwa [List.length_map] at this

/-- All seven cases, directly on finite grids. T is any duplicate-free list
covering the differences of the rectangle, including missing cells. -/
theorem grid_with_steps (E : List Cell) (L R S T : List Int)
    (en : E.Nodup) (inc : L.Pairwise (· < ·)) (sn : S.Nodup) (tn : T.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (mid : ∀ p ∈ E, p.1+p.2 ∈ S)
    (inj : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (allT : ∀ x ∈ L, ∀ y ∈ R, y-x ∈ T) :
    E.length ≤ 16 → E.length ≤ L.length + S.length + R.length := by
  intro q
  have ln : L.Nodup := inc.imp (by intro a b h e; omega)
  have allL := fun x hx => (inside x hx).1
  have g : Model (W E) S := by
    constructor
    · intro t x y; unfold W; split <;> omega
    · intro t x y h
      simp [W] at h
      have z := mid (x,y+t) h.2.1
      change x+(y+t) ∈ S at z
      rwa [Int.add_assoc]
    · intro t x y u v h k eq
      simp [W] at h k
      have e := inj (x,y+t) h.2.1 (u,v+t) k.2.1 (by simp only [step]; omega)
      exact congrArg Prod.fst e
  have sz := sum_count E L S en ln sn allL mid
  rw [← sz]
  refine all_counts g (T.map fun t => (t,A L R t)) (S.map fun s => (U E L s).length)
    L.length R.length (by rwa [sz]) ?_ (by rw [sz]; exact budget_grid E L R T tn en inside inj allT)
    (List.length_map _) (cross E L R S T ln sn inside allT)
  intro b hb
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
  refine ⟨List.Pairwise.filter _ inc,?_⟩
  have := row_cap E L ln allL t (A L R t) (List.Pairwise.filter _ ln)
    (fun _ h => (List.mem_filter.mp h).1)
  change edges (W E) t (A L R t) ≤ 8
  omega

private theorem distinct_list {α : Type} [DecidableEq α] (l : List α) :
    ∃ u : List α, u.Nodup ∧ ∀ a, a ∈ u ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨u,nd,spec⟩ := ih
    by_cases h : a ∈ u
    · refine ⟨u,nd,?_⟩
      intro b
      rw [List.mem_cons,← spec]
      exact ⟨Or.inr,fun t => t.elim (fun e => e.symm ▸ h) id⟩
    · exact ⟨a :: u,List.nodup_cons.mpr ⟨h,nd⟩,by simp [spec]⟩


/-- Every occupied integer grid through sixteen cells has sufficient
combined left, sum and right inventory. There are no magnitude bounds. -/
theorem grid (E : List Cell) (L R S : List Int)
    (en : E.Nodup) (inc : L.Pairwise (· < ·)) (sn : S.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (mid : ∀ p ∈ E, p.1+p.2 ∈ S)
    (inj : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (q : E.length ≤ 16) : E.length ≤ L.length + S.length + R.length := by
  obtain ⟨T,tn,spec⟩ := distinct_list (L.flatMap fun x => R.map fun y => y-x)
  apply grid_with_steps E L R S T en inc sn tn inside mid inj _ q
  intro x hx y hy
  exact (spec _).mpr (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)

#print axioms grid

private theorem by_step (P : List Cell) (nd : (P.map Prod.snd).Nodup)
    (p q : Cell) (hp : p ∈ P) (hq : q ∈ P) (e : p.2 = q.2) : p = q := by
  induction P with
  | nil => simp at hp
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hp with rfl|i <;> rcases List.mem_cons.mp hq with rfl|j
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨q,j,e.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨p,i,e⟩))
    · exact ih nd.2 i j

private theorem bands (N : Int) (M : List Int) (pos : 0 < N) :
    (M.filter fun x => decide (x < N)).length +
      (M.filter fun x => decide (N < x ∧ x < 2*N)).length +
      (M.filter fun x => decide (2*N < x)).length ≤ M.length := by
  induction M with
  | nil => simp
  | cons x xs ih =>
    by_cases a : x < N <;> by_cases b : N < x ∧ x < 2*N <;>
      by_cases c : 2*N < x <;> simp [a,b,c] at ih ⊢ <;> omega

/-- Rows (first offset, positive step) satisfying the exact-three window
inequalities cannot witness a Hall deficit through sixteen labels. -/
theorem pure_three (N : Int) (P : List Cell) (M : List Int)
    (pos : 0 < N) (inc : M.Pairwise (· < ·))
    (labels : (P.map Prod.snd).Nodup)
    (exactly : ∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ N ∧
      p.1+2*p.2 < 3*N ∧ 3*N ≤ p.1+3*p.2)
    (marks : ∀ p ∈ P, p.1 ∈ M ∧ p.1+p.2 ∈ M ∧ p.1+2*p.2 ∈ M)
    (small : P.length ≤ 16) : P.length ≤ M.length := by
  let f := fun p : Cell => (p.1,p.1+2*p.2)
  let L := M.filter fun x => decide (x < N)
  let B := M.filter fun x => decide (N < x ∧ x < 2*N)
  let R := M.filter fun x => decide (2*N < x)
  let S := B.map fun x => 2*x
  have en : (P.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp labels).imp
    intro p q ne e
    simp only [f,Prod.mk.injEq] at e
    exact ne (by omega)
  have sn : S.Nodup := by
    have bi : B.Pairwise (· < ·) := List.Pairwise.filter _ inc
    apply List.pairwise_map.mpr
    exact bi.imp (by intro a b h e; omega)
  have z := grid (P.map f) L R S en (List.Pairwise.filter _ inc) sn (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨m,_,r⟩ := marks p hp
    have := exactly p hp
    simp [L,R,f,m,r]; omega) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have := exactly p hp
    refine List.mem_map.mpr ⟨p.1+p.2,?_,?_⟩
    · exact List.mem_filter.mpr ⟨(marks p hp).2.1,decide_eq_true (by omega)⟩
    · simp only [f]; omega) (by
    intro x hx y hy eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    simp only [step,f] at eq
    rw [by_step P labels p q hp hq (by omega)]) (by rw [List.length_map]; exact small)
  unfold S at z
  rw [List.length_map,List.length_map] at z
  exact Nat.le_trans z (bands N M pos)

#print axioms pure_three

/- The 17-label data from #45, expressed as first offsets and steps.
The remainder condition checks a single integer origin for every row. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem seventeen :
    ∃ (X N : Int) (P : List Cell) (M : List Int),
      1 ≤ X ∧ 0 < N ∧ P.length = 17 ∧ M.length = 16 ∧
      M.Pairwise (· < ·) ∧ (P.map Prod.snd).Nodup ∧
      (∀ p ∈ P, p.1 = p.2 - X % p.2) ∧
      (∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ N ∧
        p.1+2*p.2 < 3*N ∧ 3*N ≤ p.1+3*p.2) ∧
      (∀ p ∈ P, p.1 ∈ M ∧ p.1+p.2 ∈ M ∧ p.1+2*p.2 ∈ M) := by
  refine ⟨10560216278952803440879138996347219778358565593624,1811,
    [(1350,1361),(1320,1376),(1350,1451),(1350,1466),(1320,1481),
     (1320,1496),(1140,1556),(1140,1571),(1110,1586),(1110,1601),
     (1080,1616),(1140,1676),(1110,1691),(1110,1706),(1080,1721),
     (900,1796),(900,1811)],
    [900,1080,1110,1140,1320,1350,2696,2711,2801,2816,4072,4252,4282,4312,4492,4522],?_,?_,rfl,rfl,?_,?_,?_,?_,?_⟩ <;> decide

#print axioms seventeen

/-- If the exceptional two-hit label N occurs, both cuts are available
in addition to the inventory needed for the exact-three labels. -/
theorem aligned_cuts (N : Int) (P : List Cell) (M : List Int)
    (pos : 0 < N) (inc : M.Pairwise (· < ·))
    (labels : (P.map Prod.snd).Nodup)
    (exactly : ∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ N ∧
      p.1+2*p.2 < 3*N ∧ 3*N ≤ p.1+3*p.2)
    (marks : ∀ p ∈ P, p.1 ∈ M ∧ p.1+p.2 ∈ M ∧ p.1+2*p.2 ∈ M)
    (small : P.length ≤ 16) (first : N ∈ M) (second : 2*N ∈ M) :
    P.length + 2 ≤ M.length := by
  let K := M.filter fun x => decide (x ≠ N ∧ x ≠ 2*N)
  have k : K.Pairwise (· < ·) := List.Pairwise.filter _ inc
  have bound := pure_three N P K pos k labels exactly (by
    intro p hp
    obtain ⟨a,b,c⟩ := marks p hp
    have := exactly p hp
    simp [K,a,b,c]; omega) small
  have m : 2*N ∈ M.erase N := (List.mem_erase_of_ne (by omega : 2*N ≠ N)).mpr second
  have size := cover (show K.Nodup from k.imp (by intro x y lt e; omega))
    ((M.erase N).erase (2*N)) (by
      intro x hx
      simp [K] at hx
      exact (List.mem_erase_of_ne hx.2.2).mpr ((List.mem_erase_of_ne hx.2.1).mpr hx.1))
  have := List.length_pos_of_mem m
  rw [List.length_erase_of_mem m,List.length_erase_of_mem first] at size
  rw [List.length_erase_of_mem first] at this
  omega

#print axioms aligned_cuts


private theorem exact_area (L R T : List Int) (tn : T.Nodup)
    (realized : ∀ t ∈ T, ∃ x ∈ L, x+t ∈ R) :
    cost (T.map fun t => (t,A L R t)) + T.length ≤ L.length * R.length := by
  unfold cost
  rw [List.map_map]
  change tot T (fun t => (A L R t).length - 1) + _ ≤ _
  have z : T.length = tot T (fun _ => 1) := by rw [constSum,Nat.mul_one]
  rw [z,← add]
  refine Nat.le_trans (show _ ≤ tot T (fun t => (A L R t).length) from ?_) ?_
  · apply mono
    intro t ht
    obtain ⟨x,hx,hy⟩ := realized t ht
    have := List.length_pos_of_mem (show x ∈ A L R t by simp [A,hx,hy])
    omega
  · unfold A
    simp only [← card]
    rw [swap,← constSum L R.length]
    apply mono
    intro x _
    rw [card]
    exact image (List.Pairwise.filter _ tn) (fun t => x+t) R
      (by intro a b h; omega) (by intro t h; simpa using (List.mem_filter.mp h).2)


private theorem tight_data (E : List Cell) (L R S : List Int)
    (en : E.Nodup) (inc : L.Pairwise (· < ·)) (sn : S.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (mid : ∀ p ∈ E, p.1+p.2 ∈ S)
    (inj : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (q : E.length ≤ 15) (pos : 1 ≤ E.length)
    (tight : L.length + S.length + R.length ≤ E.length) :
    E.length = 15 ∧ ∃ T : List Int, T.Nodup ∧
      (∀ x ∈ L, ∀ y ∈ R, y-x ∈ T) ∧ T.length ≤ E.length + 2 ∧
      ∀ a b bs, S = a :: b :: bs →
        (T.length < E.length + (U E L a).length ∨
        T.length < E.length + (U E L b).length) ∧
        (E.length < T.length →
          2*((U E L a).length+(U E L b).length)+2 ≤ L.length+R.length →
          T.length = E.length+1 ∧
          2*((U E L a).length+(U E L b).length)+2 = L.length+R.length) := by
  obtain ⟨T,tn,spec⟩ := distinct_list (L.flatMap fun x => R.map fun y => y-x)
  have allT (x) (hx : x ∈ L) (y) (hy : y ∈ R) : y-x ∈ T :=
    (spec _).mpr (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)
  have real (t) (ht : t ∈ T) : ∃ x ∈ L, x+t ∈ R := by
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ((spec _).mp ht)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact ⟨x,hx,by rwa [show x+(y-x) = y by omega]⟩
  have nd : (E.map step).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ en
    intro p q hp hq ne eq
    exact ne (inj p hp q hq eq)
  have le := cover nd T (by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact allT _ (inside p hp).1 _ (inside p hp).2)
  rw [List.length_map] at le
  have ln : L.Nodup := inc.imp (by intro a b h e; omega)
  have allL := fun x hx => (inside x hx).1
  have g : Model (W E) S := by
    constructor
    · intro t x y; unfold W; split <;> omega
    · intro t x y h
      simp [W] at h
      have z := mid (x,y+t) h.2.1
      change x+(y+t) ∈ S at z
      rwa [Int.add_assoc]
    · intro t x y u v h k eq
      simp [W] at h k
      have e := inj (x,y+t) h.2.1 (u,v+t) k.2.1 (by simp only [step]; omega)
      exact congrArg Prod.fst e
  have sz := sum_count E L S en ln sn allL mid

  have rows : ∀ b ∈ T.map (fun t => (t,A L R t)),
      b.2.Pairwise (· < ·) ∧ edges (W E) b.1 b.2 ≤ 8 := by
    intro b hb
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    refine ⟨List.Pairwise.filter _ inc,?_⟩
    have := row_cap E L ln allL t (A L R t) (List.Pairwise.filter _ ln)
      (fun _ h => (List.mem_filter.mp h).1)
    change edges (W E) t (A L R t) ≤ 8
    omega
  obtain ⟨a,b,c⟩ := tight_counts g (T.map fun t => (t,A L R t)) (S.map fun s => (U E L s).length)
    L.length R.length (T.length-E.length) (by rwa [sz]) (by rwa [sz]) rows
    (by rw [sz,Nat.add_assoc,Nat.add_sub_of_le le]; exact exact_area L R T tn real)
    (List.length_map _) (cross E L R S T ln sn inside allT) (by rwa [sz])
  rw [sz] at a
  refine ⟨a,T,tn,allT,by omega,?_⟩
  intro x y ys eq
  have := c (U E L x).length (U E L y).length (ys.map fun s => (U E L s).length)
    (by rw [eq]; rfl)
  omega


private theorem outside (E : List Cell) (L R T : List Int) (en : E.Nodup)
    (ln : L.Nodup) (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (inj : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (allT : ∀ x ∈ L, ∀ y ∈ R, y-x ∈ T)
    (lo hi a b : Int) (range : ∀ p ∈ E, lo ≤ step p ∧ step p ≤ hi)
    (gap : hi-lo < b-a ∨ hi-lo < a-b)
    (other : ∃ p ∈ E, p.1+p.2 = b) :
    E.length + (U E L a).length ≤ T.length := by
  obtain ⟨p,hp,eq⟩ := other
  let f := fun x : Int => if hi < max a b - p.1 - x then max a b - p.1 - x else min a b - p.1 - x
  have out (x) : hi < f x ∨ f x < lo := by unfold f; split <;> omega
  have injf (x y) (e : f x = f y) : x = y := by
    unfold f at e
    split at e <;> split at e <;> omega
  have dn : (E.map step).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ en
    intro x y hx hy ne e
    exact ne (inj x hx y hy e)
  have un : (U E L a).Nodup := List.Pairwise.filter _ ln
  have fn : ((U E L a).map f).Nodup :=
    List.pairwise_map.mpr (un.imp (by intro x y ne e; exact ne (injf x y e)))
  have nd := List.nodup_append.mpr (show (E.map step).Nodup ∧
      ((U E L a).map f).Nodup ∧ ∀ x ∈ E.map step, ∀ y ∈ (U E L a).map f, x ≠ y from by
    refine ⟨dn,fn,?_⟩
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    have := range u hu
    have := out v
    omega)
  have z := cover nd T (by
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact allT _ (inside u hu).1 _ (inside u hu).2
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    simp [U] at hx
    have h1 := allT x hx.1 p.2 (inside p hp).2
    have h2 := allT p.1 (inside p hp).1 (a-x) (inside (x,a-x) hx.2).2
    have e : f x = p.2-x ∨ f x = a-x-p.1 := by unfold f; split <;> omega
    rcases e with e|e <;> rw [e] <;> assumption)
  rwa [List.length_append,List.length_map,List.length_map] at z

/-- Equality below sixteen forces every pair of sums into an interval
no wider than the occupied differences. -/
theorem tight_span (E : List Cell) (L R S : List Int)
    (en : E.Nodup) (inc : L.Pairwise (· < ·)) (sn : S.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (mid : ∀ p ∈ E, p.1+p.2 ∈ S)
    (inj : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (q : E.length ≤ 15) (pos : 1 ≤ E.length)
    (tight : L.length + S.length + R.length ≤ E.length)
    (lo hi : Int) (range : ∀ p ∈ E, lo ≤ step p ∧ step p ≤ hi) :
    E.length = 15 ∧ ∀ a ∈ S, ∀ b ∈ S, b-a ≤ hi-lo := by
  refine ⟨(tight_data E L R S en inc sn inside mid inj q pos tight).1,?_⟩
  intro a ha b hb
  by_cases gap : hi-lo < b-a
  · have ne : a ≠ b := by
      have h : E ≠ [] := by intro h; simp [h] at pos
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ h
      have := range p hp
      omega
    have used (s) (hs : s ∈ S) : ∃ p ∈ E, p.1+p.2 = s := by
      apply Classical.byContradiction
      intro h
      have z := grid E L R (S.erase s) en inc (sn.erase s) inside (by
        intro p hp
        exact (List.mem_erase_of_ne (fun e => h ⟨p,hp,e⟩)).mpr (mid p hp)) inj (by omega)
      rw [List.length_erase_of_mem hs] at z
      have := List.length_pos_of_mem hs
      omega
    let B := (S.erase a).erase b
    have ba := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
    have dn : (a :: b :: B).Nodup := by
      have na : a ∉ S.erase a := sn.not_mem_erase
      have nb : b ∉ B := (sn.erase a).not_mem_erase
      exact List.nodup_cons.mpr ⟨by simp [ne,B,List.mem_erase_of_ne ne,na],
        List.nodup_cons.mpr ⟨nb,(sn.erase a).erase b⟩⟩
    have sz : (a :: b :: B).length = S.length := by
      have z := List.length_pos_of_mem ba
      rw [List.length_erase_of_mem ha] at z
      unfold B
      rw [List.length_cons,List.length_cons,List.length_erase_of_mem ba,List.length_erase_of_mem ha]
      omega
    obtain ⟨_,T,_,allT,_,bound⟩ := tight_data E L R (a :: b :: B) en inc dn inside (by
      intro p hp
      by_cases x : p.1+p.2 = a
      · simp [x]
      by_cases y : p.1+p.2 = b
      · simp [y]
      exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
        ((List.mem_erase_of_ne y).mpr ((List.mem_erase_of_ne x).mpr (mid p hp))))))) inj q pos
      (by rwa [sz])
    have ln : L.Nodup := inc.imp (by intro x y lt e; omega)
    have x := outside E L R T en ln inside inj allT lo hi a b range (.inl gap) (used b hb)
    have y := outside E L R T en ln inside inj allT lo hi b a range (.inr gap) (used a ha)
    have := (bound a b B rfl).1
    omega
  · omega

#print axioms tight_span


/-- One triple traversing the open bands per step suffices. Other hits,
including extra outer hits of long rows, are unrestricted. -/
def Through (N : Int) (P : List Cell) (M : List Int) : Prop :=
  ∀ p ∈ P, p.1 < N ∧ N < p.1+p.2 ∧ p.1+p.2 < 2*N ∧ 2*N < p.1+2*p.2 ∧
    p.1 ∈ M ∧ p.1+p.2 ∈ M ∧ p.1+2*p.2 ∈ M

private theorem inventory (N : Int) (P : List Cell) (M : List Int)
    (pos : 0 < N) (inc : M.Pairwise (· < ·))
    (labels : (P.map Prod.snd).Nodup)
    (tr : Through N P M) (small : P.length ≤ 16) :
    P.length ≤ M.length ∧
    (P.length ≤ 15 → 0 < P.length → M.length ≤ P.length →
      ∀ lo hi : Int, (∀ p ∈ P, lo ≤ p.2 ∧ p.2 ≤ hi) →
      P.length = 15 ∧ ∀ b ∈ M, ∀ c ∈ M, N < b → c < 2*N → c-b ≤ hi-lo) := by
  let f := fun p : Cell => (p.1,p.1+2*p.2)
  let L := M.filter fun x => decide (x < N)
  let B := M.filter fun x => decide (N < x ∧ x < 2*N)
  let R := M.filter fun x => decide (2*N < x)
  let S := B.map fun x => 2*x
  have en : (P.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp labels).imp
    intro p q ne e
    simp only [f,Prod.mk.injEq] at e
    exact ne (by omega)
  have sn : S.Nodup := by
    have bi : B.Pairwise (· < ·) := List.Pairwise.filter _ inc
    apply List.pairwise_map.mpr
    exact bi.imp (by intro a b h e; omega)

  have inside : ∀ x ∈ P.map f, x.1 ∈ L ∧ x.2 ∈ R := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,_,_,b,m,_,r⟩ := tr p hp
    simp [L,R,f,m,r,a,b]
  have mid : ∀ x ∈ P.map f, x.1+x.2 ∈ S := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,a,b,_,_,m,_⟩ := tr p hp
    refine List.mem_map.mpr ⟨p.1+p.2,?_,?_⟩
    · exact List.mem_filter.mpr ⟨m,decide_eq_true (And.intro a b)⟩
    · simp only [f]; omega
  have inj : ∀ x ∈ P.map f, ∀ y ∈ P.map f, step x = step y → x = y := by
    intro x hx y hy eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    simp only [step,f] at eq
    rw [by_step P labels p q hp hq (by omega)]
  have band : L.length + S.length + R.length ≤ M.length := by
    unfold S
    rw [List.length_map]
    exact bands N M pos
  constructor
  · have z := grid (P.map f) L R S en (List.Pairwise.filter _ inc) sn inside mid inj
      (by rw [List.length_map]; exact small)
    rw [List.length_map] at z
    omega
  intro size nonempty tight lo hi range
  obtain ⟨q,w⟩ := tight_span (P.map f) L R S en (List.Pairwise.filter _ inc) sn inside mid inj
    (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
    (by rw [List.length_map f]; omega) (2*lo) (2*hi) (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      have := range p hp
      simp only [step,f]; omega)
  rw [List.length_map] at q
  refine ⟨q,?_⟩
  intro b hb c hc lb uc
  by_cases h : b ≤ c
  · have := w (2*b) (List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true (by omega)⟩,rfl⟩)
      (2*c) (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true (by omega)⟩,rfl⟩)
    omega
  · have ne : P ≠ [] := by intro e; simp [e] at nonempty
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ ne
    have := range p hp
    omega

theorem through_bound (N : Int) (P : List Cell) (M : List Int)
    (pos : 0 < N) (inc : M.Pairwise (· < ·))
    (labels : (P.map Prod.snd).Nodup)
    (tr : Through N P M) (small : P.length ≤ 16) :
    P.length ≤ M.length := (inventory N P M pos inc labels tr small).1

#print axioms through_bound


/-- A further step in a deficient family must have two middle hits.
Their span is limited by the range of the other steps. -/
theorem extra_obstruction (X N a : Int) (P : List Cell) (M : List Int)
    (inc : M.Pairwise (· < ·)) (labels : (P.map Prod.snd).Nodup)
    (tr : Through N P M) (steps : ∀ p ∈ P, 0 < p.2 ∧ p.2 ≤ N) (small : P.length ≤ 15)
    (pa : 0 < a) (an : a ≤ N) (fresh : a ∉ P.map Prod.snd)
    (hits : ∀ i : Int, 0 < i*a-X → i*a-X < 3*N → i*a-X ∈ M)
    (deficit : M.length < P.length + 1) :
    P.length = 15 ∧ ∃ b ∈ M, ∃ c ∈ M, N < b ∧ c < 2*N ∧
      a ≤ c-b ∧ N < c-b+2*a ∧ b-a < N ∧ 2*N < c+a ∧ (∃ i j : Int, i*a-X = b ∧ j*a-X = c) ∧
      ∀ lo hi : Int, (∀ p ∈ P, lo ≤ p.2 ∧ p.2 ≤ hi) → c-b ≤ hi-lo := by
  have pos : 0 < N := by omega
  have noCut (z : Int) (cut : z = N ∨ z = 2*N) : z ∉ M := by
    intro hz
    let K := M.filter fun x => decide (x ≠ z)
    have k : K.Pairwise (· < ·) := List.Pairwise.filter _ inc
    have bound := through_bound N P K pos k labels (by
      intro p hp
      obtain ⟨l,i,j,r,u,v,w⟩ := tr p hp
      refine ⟨l,i,j,r,?_,?_,?_⟩ <;> simp [K,u,v,w] <;> omega) (by omega)
    have size := cover (show K.Nodup from k.imp (by intro x y lt e; omega))
      (M.erase z) (by
        intro x hx
        simp [K] at hx
        exact (List.mem_erase_of_ne hx.2).mpr hx.1)
    rw [List.length_erase_of_mem hz] at size
    have := List.length_pos_of_mem hz
    omega
  let i := (X+N)/a+1
  let j := (X+2*N)/a
  let b := i*a-X
  let c := j*a-X
  have div (z : Int) : (z/a)*a ≤ z ∧ z < (z/a)*a+a := by
    have h := Int.emod_add_mul_ediv z a
    rw [Int.mul_comm a] at h
    have := Int.emod_nonneg z (by omega : a ≠ 0)
    have := Int.emod_lt_of_pos z pa
    omega
  have bi : N < b ∧ b-a ≤ N := by
    have := div (X+N)
    unfold b i
    rw [Int.add_mul,Int.one_mul]
    omega
  have cj : c ≤ 2*N ∧ 2*N < c+a := by
    have := div (X+2*N)
    unfold c j
    omega
  have hb : b ∈ M := hits i (by change 0 < b; omega) (by change b < 3*N; omega)
  have hc : c ∈ M := hits j (by change 0 < c; omega) (by change c < 3*N; omega)
  have ub : b < 2*N := by
    have h : b ≠ 2*N := fun e => noCut b (.inr e) hb
    omega
  have uc : c < 2*N := by
    have h : c ≠ 2*N := fun e => noCut c (.inr e) hc
    omega
  have gap : a ≤ c-b := by
    by_cases lt : i < j
    · have h := Int.mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) (show 0 ≤ a by omega)
      rw [Int.add_mul,Int.one_mul] at h
      unfold b c
      omega
    have h := Int.mul_le_mul_of_nonneg_right (show j ≤ i by omega) (show 0 ≤ a by omega)
    have le : c ≤ b := by unfold b c; omega
    have left : b-a ∈ M := by
      have e : (i-1)*a-X = b-a := by unfold b; rw [Int.sub_mul,Int.one_mul]; omega
      rw [← e]
      exact hits _ (by omega) (by omega)
    have right : b+a ∈ M := by
      have e : (i+1)*a-X = b+a := by unfold b; rw [Int.add_mul,Int.one_mul]; omega
      rw [← e]
      exact hits _ (by omega) (by omega)
    have strict : b-a ≠ N := fun e => noCut (b-a) (.inl e) left
    have z := through_bound N ((b-a,a) :: P) M pos inc
      (List.nodup_cons.mpr ⟨fresh,labels⟩) (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · simp only [show b-a+a = b by omega,show b-a+2*a = b+a by omega]
          exact ⟨by omega,bi.1,ub,by omega,left,hb,right⟩
        · exact tr p hp) (by rw [List.length_cons]; omega)
    rw [List.length_cons] at z
    omega
  have live := List.length_pos_of_mem hb
  have t := (inventory N P M pos inc labels tr (by omega)).2 small (by omega) (by omega)
  obtain ⟨q,_⟩ := t 0 N (by intro p hp; have := steps p hp; omega)
  have ha : b-a ∈ M := by
    have e : (i-1)*a-X = b-a := by unfold b; rw [Int.sub_mul,Int.one_mul]; omega
    rw [← e]
    exact hits _ (by omega) (by omega)
  have strict : b-a ≠ N := fun e => noCut (b-a) (.inl e) ha
  exact ⟨q,b,hb,c,hc,bi.1,uc,gap,by omega,by omega,cj.2,⟨i,j,rfl,rfl⟩,
    fun lo hi h => (t lo hi h).2 b hb c hc bi.1 uc⟩

/-- One unrestricted label above a family whose chosen triples have
steps at least two thirds of N. This includes every exact-three core. -/
theorem one_extra (X N a : Int) (P : List Cell) (M : List Int)
    (inc : M.Pairwise (· < ·)) (labels : (P.map Prod.snd).Nodup)
    (tr : Through N P M) (steps : ∀ p ∈ P, 2*N ≤ 3*p.2 ∧ p.2 ≤ N)
    (small : P.length ≤ 15) (pa : 0 < a) (an : a ≤ N) (fresh : a ∉ P.map Prod.snd)
    (hits : ∀ i : Int, 0 < i*a-X → i*a-X < 3*N → i*a-X ∈ M) :
    P.length + 1 ≤ M.length := by
  by_cases h : M.length < P.length+1
  · obtain ⟨_,b,_,c,_,_,_,gap,span,_,_,_,cap⟩ := extra_obstruction X N a P M inc labels tr
      (by intro p hp; have := steps p hp; omega) small pa an fresh hits h
    have := cap ((2*N+2)/3) N (by intro p hp; have := steps p hp; omega)
    omega
  · omega

#print axioms extra_obstruction
#print axioms one_extra

/-- The least strictly positive offset of a multiple after X. -/
def firstHit (X a : Int) : Int := a - X % a

/-- The entire open integer-offset menu is covered by M. -/
def Covers (X N : Int) (A M : List Int) : Prop :=
  ∀ a ∈ A, ∀ i : Int, 0 < i*a-X → i*a-X < 3*N → i*a-X ∈ M

private theorem offset_hits {X N a : Int} {M : List Int}
    (hits : ∀ i : Int, 0 < i*a-X → i*a-X < 3*N → i*a-X ∈ M)
    (pa : 0 < a) (j : Int) (pj : 0 ≤ j) (upper : firstHit X a+j*a < 3*N) :
    firstHit X a+j*a ∈ M := by
  have div := Int.emod_add_mul_ediv X a
  rw [Int.mul_comm a] at div
  have e : (X/a+1+j)*a-X = firstHit X a+j*a := by
    rw [Int.add_mul,Int.add_mul,Int.one_mul]
    unfold firstHit
    omega
  have p : 0 < firstHit X a := by
    have := Int.emod_lt_of_pos X pa
    unfold firstHit; omega
  have := Int.mul_nonneg pj (show 0 ≤ a by omega)
  rw [← e]
  exact hits _ (by omega) (by omega)

private theorem core_data (X N : Int) (A M : List Int) (nd : A.Nodup)
    (good : ∀ a ∈ A, 0 < a ∧ a ≤ N) (covering : Covers X N A M)
    (short : ∀ a ∈ A, 3*N ≤ firstHit X a+3*a)
    (reg : ∀ a ∈ A, firstHit X a+2*a < 3*N) :
    let P := A.map fun a => (firstHit X a,a)
    (P.map Prod.snd).Nodup ∧ Through N P M ∧
    (∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ N ∧
      p.1+2*p.2 < 3*N ∧ 3*N ≤ p.1+3*p.2) ∧
    (∀ p ∈ P, p.1 ∈ M ∧ p.1+p.2 ∈ M ∧ p.1+2*p.2 ∈ M) := by
  let P := A.map fun a => (firstHit X a,a)
  have ex (p : Cell) (hp : p ∈ P) : 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ N ∧
      p.1+2*p.2 < 3*N ∧ 3*N ≤ p.1+3*p.2 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨pa,an⟩ := good a ha
    have := short a ha
    have := reg a ha
    have := Int.emod_nonneg X (by omega : a ≠ 0)
    have := Int.emod_lt_of_pos X pa
    simp only [firstHit] at *
    omega
  have marks (p : Cell) (hp : p ∈ P) :
      p.1 ∈ M ∧ p.1+p.2 ∈ M ∧ p.1+2*p.2 ∈ M := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    have hit := offset_hits (covering a ha) (good a ha).1
    have := reg a ha
    have := good a ha
    refine ⟨?_,?_,hit 2 (by omega) (reg a ha)⟩
    · simpa using hit 0 (by omega) (by simp; omega)
    · simpa using hit 1 (by omega) (by simp; omega)
  refine ⟨?_,?_,ex,marks⟩
  · simpa [List.map_map,Function.comp_def] using nd
  · intro p hp
    have := ex p hp
    exact ⟨by omega,by omega,by omega,by omega,marks p hp⟩

/-- A deficient cover through sixteen must have two distinct labels with
four hits. The two-hit boundary label is allowed alongside a long label. -/
theorem two_long (X N : Int) (A M : List Int) (pos : 0 < N)
    (nd : A.Nodup) (inc : M.Pairwise (· < ·))
    (good : ∀ a ∈ A, 0 < a ∧ a ≤ N) (covering : Covers X N A M)
    (small : A.length ≤ 16) (deficit : M.length < A.length) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ firstHit X a+3*a < 3*N ∧ firstHit X b+3*b < 3*N := by
  apply Classical.byContradiction
  intro no
  have nonempty : A ≠ [] := by intro h; simp [h] at deficit
  have choose : ∃ a ∈ A, ∀ b ∈ A.erase a, 3*N ≤ firstHit X b+3*b := by
    by_cases h : ∃ a ∈ A, firstHit X a+3*a < 3*N
    · obtain ⟨a,ha,t⟩ := h
      refine ⟨a,ha,?_⟩
      intro b hb
      have ne : a ≠ b := by intro e; subst b; exact nd.not_mem_erase hb
      have mem := (List.mem_erase_of_ne (Ne.symm ne)).mp hb
      exact Int.le_of_not_gt (fun u => no ⟨a,ha,b,mem,ne,t,u⟩)
    · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ nonempty
      refine ⟨a,ha,?_⟩
      intro b hb
      have ne : b ≠ a := by intro e; subst b; exact nd.not_mem_erase hb
      exact Int.le_of_not_gt (fun u => h ⟨b,(List.mem_erase_of_ne ne).mp hb,u⟩)
  obtain ⟨a,ha,short⟩ := choose
  let B := A.erase a
  have sub (b) (hb : b ∈ B) : b ∈ A := by
    have ne : b ≠ a := by intro e; subst b; exact nd.not_mem_erase hb
    exact (List.mem_erase_of_ne ne).mp hb
  have bn : B.Nodup := nd.erase a
  have size : B.length = A.length-1 := List.length_erase_of_mem ha
  have reg (b) (hb : b ∈ B) (ne : b ≠ N ∨ firstHit X N ≠ N) :
      firstHit X b+2*b < 3*N := by
    obtain ⟨pb,ub⟩ := good b (sub b hb)
    have rem := Int.emod_nonneg X (by omega : b ≠ 0)
    have ub' : firstHit X b ≤ b := by unfold firstHit; omega
    by_cases e : b = N
    · subst b; omega
    · omega
  by_cases aligned : N ∈ B ∧ firstHit X N = N
  · let C := B.erase N
    have s (b) (hb : b ∈ C) : b ∈ B ∧ b ≠ N := by
      have ne : b ≠ N := by intro e; subst b; exact bn.not_mem_erase hb
      exact ⟨(List.mem_erase_of_ne ne).mp hb,ne⟩
    obtain ⟨d,_,ex,m⟩ := core_data X N C M (bn.erase N)
      (fun b hb => good b (sub b (s b hb).1))
      (fun b hb => covering b (sub b (s b hb).1))
      (fun b hb => short b (s b hb).1)
      (fun b hb => reg b (s b hb).1 (.inl (s b hb).2))
    have hit := offset_hits (covering N (sub N aligned.1)) pos
    have first : N ∈ M := by simpa [aligned.2] using hit 0 (by omega) (by simp [aligned.2]; omega)
    have second : 2*N ∈ M := by
      have hh := hit 1 (by omega) (by simp [aligned.2]; omega)
      rwa [show firstHit X N+1*N = 2*N by omega] at hh
    have cs : C.length = B.length-1 := List.length_erase_of_mem aligned.1
    have z := aligned_cuts N _ M pos inc d ex m (by rw [List.length_map]; omega) first second
    rw [List.length_map] at z
    omega
  · obtain ⟨d,tr,ex,_⟩ := core_data X N B M bn
      (fun b hb => good b (sub b hb)) (fun b hb => covering b (sub b hb)) short (by
        intro b hb
        apply reg b hb
        by_cases e : b = N
        · subst b; exact .inr (fun f => aligned ⟨hb,f⟩)
        · exact .inl e)
    have z := one_extra X N a _ M inc d tr (by intro p hp; have := ex p hp; omega)
      (by rw [List.length_map]; omega) (good a ha).1 (good a ha).2
      (by simpa [List.map_map,Function.comp_def,B] using (show a ∉ A.erase a from nd.not_mem_erase))
      (covering a ha)
    rw [List.length_map] at z
    omega

#print axioms two_long


/-- A mixed row above fifteen through-rows can survive the diameter test
only with six hits. Its doubled step must already occur in the core. -/
theorem six_hit_trap (X N a : Int) (P : List Cell) (M : List Int)
    (inc : M.Pairwise (· < ·)) (labels : (P.map Prod.snd).Nodup)
    (tr : Through N P M) (steps : ∀ p ∈ P, 0 < p.2 ∧ p.2 ≤ N)
    (small : P.length ≤ 15) (pa : 0 < a) (an : a ≤ N)
    (fresh : a ∉ P.map Prod.snd)
    (hits : ∀ i : Int, 0 < i*a-X → i*a-X < 3*N → i*a-X ∈ M)
    (deficit : M.length < P.length + 1) :
    P.length = 15 ∧ 3*N ≤ 7*a ∧ 2*a < N ∧ 2*a ∈ P.map Prod.snd ∧
    (∃ p ∈ P, N < 2*p.2 ∧ p.2+a ≤ N) ∧
    ∃ i : Int, N < i*a-X ∧ (i+1)*a-X < 2*N ∧ (i-1)*a-X < N ∧ 2*N < (i+2)*a-X ∧
      0 < (i-2)*a-X ∧ (i+3)*a-X < 3*N ∧
      (i-3)*a-X ≤ 0 ∧ 3*N ≤ (i+4)*a-X := by
  obtain ⟨size,b,hb,c,hc,lb,uc,gap,span,pre,post,indices,cap⟩ :=
    extra_obstruction X N a P M inc labels tr steps small pa an fresh hits deficit
  have half (p) (hp : p ∈ P) : N < 2*p.2 := by have := tr p hp; omega
  have width := cap (N/2+1) N (by intro p hp; have := half p hp; have := steps p hp; omega)
  obtain ⟨i,j,ei,ej⟩ := indices
  have one : j = i+1 := by
    by_cases le : j ≤ i
    · have := Int.mul_le_mul_of_nonneg_right le (show 0 ≤ a by omega)
      omega
    by_cases ge : i+2 ≤ j
    · have h := Int.mul_le_mul_of_nonneg_right ge (show 0 ≤ a by omega)
      rw [Int.add_mul,Int.two_mul] at h
      omega
    omega
  rw [one,Int.add_mul,Int.one_mul] at ej
  have close : c = b+a := by omega
  have hit (u : Int) (h : 0 < b+u*a) (k : b+u*a < 3*N) : b+u*a ∈ M := by
    have e : (i+u)*a-X = b+u*a := by rw [Int.add_mul]; omega
    rw [← e]
    exact hits _ (by omega) (by omega)
  have forbid (z d : Int) (hz : z ∈ M) (h : N < z) (k : z < 2*N)
      (l : z-d < N) (r : 2*N < z+d)
      (left : z-d ∈ M) (right : z+d ∈ M) : d ∈ P.map Prod.snd := by
    by_cases hd : d ∈ P.map Prod.snd
    · exact hd
    have t := through_bound N ((z-d,d) :: P) M (by omega) inc
      (List.nodup_cons.mpr ⟨hd,labels⟩) (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · simp only [show z-d+d = z by omega,show z-d+2*d = z+d by omega]
          exact ⟨l,h,k,r,left,hz,right⟩
        · exact tr p hp) (by rw [List.length_cons]; omega)
    rw [List.length_cons] at t
    omega
  have no3 : 3*a ∉ P.map Prod.snd := by
    intro e
    obtain ⟨p,hp,t⟩ := List.mem_map.mp e
    have := steps p hp
    omega
  have left : b-2*a ∈ M := by
    rw [show b-2*a = b+(-2)*a by omega]
    exact hit _ (by omega) (by omega)
  have right : c+2*a ∈ M := by
    rw [show c+2*a = b+3*a by omega]
    exact hit _ (by omega) (by omega)
  have double := forbid b (2*a) hb lb (by omega) (by omega) (by omega)
    left (hit 2 (by omega) (by omega))
  have low : b ≤ 3*a := by
    by_cases e : 3*a < b
    · apply False.elim
      apply no3
      apply forbid b (3*a) hb lb (by omega) (by omega) (by omega)
      · rw [show b-3*a = b+(-3)*a by omega]
        exact hit _ (by omega) (by omega)
      · rwa [show b+3*a = c+2*a by omega]
    · omega
  have high : 3*N ≤ c+3*a := by
    by_cases e : c+3*a < 3*N
    · apply False.elim
      apply no3
      apply forbid c (3*a) hc (by omega) uc (by omega) (by omega)
      · rwa [show c-3*a = b-2*a by omega]
      · rw [show c+3*a = b+4*a by omega]
        exact hit _ (by omega) (by omega)
    · omega
  refine ⟨size,by omega,by omega,double,?_,i,?_⟩
  · apply Classical.byContradiction
    intro none
    have := cap (N-a+1) N (by
      intro p hp
      have h : ¬ p.2+a ≤ N := fun e => none ⟨p,hp,half p hp,e⟩
      have := steps p hp
      omega)
    omega
  · simp only [Int.sub_mul,Int.add_mul]
    omega

#print axioms six_hit_trap

private theorem two_fibers (E : List Cell) (L J D : List Int) (s t : Int)
    (ln : L.Nodup) (dn : D.Nodup) (sub : ∀ z ∈ D, z ∈ J)
    (f : Int → Int → Int)
    (within : ∀ a ∈ [s,t], ∀ x ∈ U E L a, f a x ∈ J ∧ f a x ∉ D)
    (inj : ∀ a x y, f a x = f a y → x = y)
    (sep : ∀ x ∈ U E L s, ∀ y ∈ U E L t, f s x ≠ f t y) :
    (U E L s).length + (U E L t).length + D.length ≤ J.length := by
  have nd (a) : ((U E L a).map (f a)).Nodup := by
    have u : (U E L a).Nodup := List.Pairwise.filter _ ln
    exact List.pairwise_map.mpr (u.imp (by intro x y ne e; exact ne (inj a x y e)))
  let K := (U E L s).map (f s) ++ (U E L t).map (f t)
  have kn : K.Nodup := by
    refine List.nodup_append.mpr ⟨nd s,nd t,?_⟩
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact sep u hu v hv
  have ok (x) (hx : x ∈ K) : x ∈ J ∧ x ∉ D := by
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact within s (by simp) y hy
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact within t (by simp) y hy
  have n : (K ++ D).Nodup := List.nodup_append.mpr ⟨kn,dn,
    fun x hx y hy e => (ok x hx).2 (e.symm ▸ hy)⟩
  have z := cover n J (by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => (ok x h).1) (sub x))
  unfold K at z
  rwa [List.length_append,List.length_append,List.length_map,List.length_map] at z

private theorem far_pair (E : List Cell) (L R T : List Int)
    (en : E.Nodup) (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (inj : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (allT : ∀ x ∈ L, ∀ y ∈ R, y-x ∈ T)
    (N u v : Int) (cap : ∀ p ∈ E, step p ≤ 2*N)
    (hu : u ∈ L) (hv : v ∈ R) (big : 2*N < v-u) :
    E.length < T.length ∧ (T.length = E.length+1 →
      ∀ x ∈ L, ∀ y ∈ R, 2*N < y-x → x = u ∧ y = v) := by
  have dn : (E.map step).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ en
    intro p q hp hq ne eq
    exact ne (inj p hp q hq eq)
  have absent (d) (h : 2*N < d) : d ∉ E.map step := by
    intro e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
    have := cap p hp
    omega
  have sub (d) (hd : d ∈ (v-u) :: E.map step) : d ∈ T := by
    rcases List.mem_cons.mp hd with rfl|h
    · exact allT _ hu _ hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact allT _ (inside p hp).1 _ (inside p hp).2
  have n := List.nodup_cons.mpr ⟨absent _ big,dn⟩
  have le := cover n T sub
  rw [List.length_cons,List.length_map] at le
  refine ⟨by omega,?_⟩
  intro eq x hx y hy h
  have unique (a) (ha : a ∈ L) (b) (hb : b ∈ R) (z : 2*N < b-a) : b-a = v-u := by
    by_cases e : b-a = v-u
    · exact e
    have nd := List.nodup_cons.mpr (show b-a ∉ (v-u) :: E.map step ∧ ((v-u) :: E.map step).Nodup from
      ⟨by simp [e,absent _ z],n⟩)
    have len := cover nd T (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|w
      · exact allT _ ha _ hb
      exact sub t w)
    rw [List.length_cons,List.length_cons,List.length_map] at len
    omega
  have := unique x hx y hy h
  by_cases lt : x < u
  · have := unique x hx v hv (by omega)
    omega
  · have := unique u hu y hy (by omega)
    omega

set_option maxHeartbeats 2000000 in
private theorem pinch (N a b : Int) (E : List Cell) (L R S : List Int)
    (en : E.Nodup) (inc : L.Pairwise (· < ·)) (sn : S.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (mid : ∀ p ∈ E, p.1+p.2 ∈ S)
    (inj : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (q : E.length = 15) (tight : L.length + S.length + R.length ≤ E.length)
    (bounds : ∀ p ∈ E, p.1 < N ∧ 2*N < p.2 ∧ N < step p ∧ step p ≤ 2*N)
    (wide : 3*N ≤ 7*a) (narrow : 2*a < N) (bl : b-a < N) (br : 2*N < b+2*a)
    (l₀ : b-2*a ∈ L) (l₁ : b-a ∈ L) (r₀ : b+2*a ∈ R) (r₁ : b+3*a ∈ R)
    (s₀ : 2*b ∈ S) (s₁ : 2*(b+a) ∈ S)
    (x f : Int) (large : N < 2*f)
    (xl : x ∈ L) (xr : x+2*f ∈ R) (ul : x-f ∈ L) (ur : x+3*f ∈ R) : False := by
  let s := 2*b
  let t := 2*(b+a)
  have ne : s ≠ t := by unfold s t; omega
  let B := (S.erase s).erase t
  have ba := (List.mem_erase_of_ne (Ne.symm ne)).mpr s₁
  have dn : (s :: t :: B).Nodup := by
    have na : s ∉ S.erase s := sn.not_mem_erase
    have nb : t ∉ B := (sn.erase s).not_mem_erase
    exact List.nodup_cons.mpr ⟨by simp [ne,B,List.mem_erase_of_ne ne,na],
      List.nodup_cons.mpr ⟨nb,(sn.erase s).erase t⟩⟩
  have sz : (s :: t :: B).length = S.length := by
    have z := List.length_pos_of_mem ba
    rw [List.length_erase_of_mem s₀] at z
    unfold B
    rw [List.length_cons,List.length_cons,List.length_erase_of_mem ba,List.length_erase_of_mem s₀]
    omega
  obtain ⟨_,T,_,allT,_,bound⟩ := tight_data E L R (s :: t :: B) en inc dn inside (by
    intro p hp
    by_cases i : p.1+p.2 = s
    · simp [i]
    by_cases j : p.1+p.2 = t
    · simp [j]
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
      ((List.mem_erase_of_ne j).mpr ((List.mem_erase_of_ne i).mpr (mid p hp)))))))
    inj (by omega) (by omega) (by rwa [sz])
  obtain ⟨one,unique⟩ := far_pair E L R T en inside inj allT N _ _
    (fun p hp => (bounds p hp).2.2.2) l₀ r₁ (by omega)
  have ln : L.Nodup := inc.imp (by intro u v lt e; omega)
  let F := fun (z u : Int) => u ∈ U E L z
  have data (z u) (h : F z u) :
      u ∈ L ∧ z-u ∈ R ∧ u < N ∧ 2*N < z-u ∧ N < z-2*u ∧ z-2*u ≤ 2*N := by
    simp [F,U] at h
    have d := bounds (u,z-u) h.2
    simp only [step] at d
    exact ⟨h.1,(inside _ h.2).2,d.1,d.2.1,by omega,by omega⟩
  let k := (U E L s).length + (U E L t).length
  let freeL := fun w => ∀ z ∈ [s,t], ∀ u, F z u → u ≠ w
  let freeR := fun w => ∀ z ∈ [s,t], ∀ u, F z u → z-u ≠ w
  have lc (D : List Int) (nd : D.Nodup) (good : ∀ w ∈ D, w ∈ L ∧ freeL w) :
      k + D.length ≤ L.length := by
    apply two_fibers E L L D s t ln nd (fun w hw => (good w hw).1) (fun _ u => u)
    · intro z hz u hu
      exact ⟨(data z u hu).1,fun h => (good u h).2 z hz u hu rfl⟩
    · intro _ _ _ e; exact e
    · intro u hu v hv
      have i := data s u hu
      have j := data t v hv
      unfold s t at *
      omega
  have rc (D : List Int) (nd : D.Nodup) (good : ∀ w ∈ D, w ∈ R ∧ freeR w) :
      k + D.length ≤ R.length := by
    apply two_fibers E L R D s t ln nd (fun w hw => (good w hw).1) (fun z u => z-u)
    · intro z hz u hu
      exact ⟨(data z u hu).2.1,fun h => (good _ h).2 z hz u hu rfl⟩
    · intro _ _ _ e; omega
    · intro u hu v hv
      have i := data s u hu
      have j := data t v hv
      unfold s t at *
      omega
  have repeated (z u w v : Int) (h : F z u) (i : F w v) (eq : z-2*u = w-2*v) : u = v := by
    simp [F,U] at h i
    have e := inj (u,z-u) h.2 (v,w-v) i.2 (by simp only [step]; omega)
    exact congrArg Prod.fst e
  have getL (w) (h : ¬ freeL w) : ∃ z, (z = 2*b ∨ z = 2*(b+a)) ∧ F z w := by
    unfold freeL at h
    apply Classical.byContradiction
    intro e
    apply h
    intro z hz u hu eq
    subst u
    exact e ⟨z,by simpa [s,t] using hz,hu⟩
  have getR (w) (h : ¬ freeR w) : ∃ z, (z = 2*b ∨ z = 2*(b+a)) ∧ F z (z-w) := by
    unfold freeR at h
    apply Classical.byContradiction
    intro e
    apply h
    intro z hz u hu eq
    exact e ⟨z,by simpa [s,t] using hz,by rwa [show z-w = u by omega]⟩
  have left : freeL (b-2*a) ∨ freeL (b-a) := by
    by_cases h : freeL (b-2*a)
    · exact .inl h
    right
    apply Classical.byContradiction
    intro j
    obtain ⟨z,hz,i⟩ := getL _ h
    obtain ⟨w,hw,o⟩ := getL _ j
    have di := data _ _ i
    have := data _ _ o
    have := repeated _ _ _ _ i o (by omega)
    omega
  have right : freeR (b+2*a) ∨ freeR (b+3*a) := by
    by_cases h : freeR (b+2*a)
    · exact .inl h
    right
    apply Classical.byContradiction
    intro j
    obtain ⟨z,hz,i⟩ := getR _ h
    obtain ⟨w,hw,o⟩ := getR _ j
    have di := data _ _ i
    have := data _ _ o
    have := repeated _ _ _ _ i o (by omega)
    omega
  obtain ⟨u,hu,lu,fu⟩ : ∃ u, (u = b-2*a ∨ u = b-a) ∧ u ∈ L ∧ freeL u := by
    rcases left with h|h
    · exact ⟨_,.inl rfl,l₀,h⟩
    · exact ⟨_,.inr rfl,l₁,h⟩
  obtain ⟨v,hv,rv,fv⟩ : ∃ v, (v = b+2*a ∨ v = b+3*a) ∧ v ∈ R ∧ freeR v := by
    rcases right with h|h
    · exact ⟨_,.inl rfl,r₀,h⟩
    · exact ⟨_,.inr rfl,r₁,h⟩
  have le := lc [u] (by simp) (by simpa using And.intro lu fu)
  have re := rc [v] (by simp) (by simpa using And.intro rv fv)
  simp only [List.length_cons,List.length_nil] at le re
  obtain ⟨eq,both⟩ := (bound s t B rfl).2 one (by change 2*k+2 ≤ _; omega)
  change 2*k+2 = _ at both
  have fixed := unique eq _ ul _ ur (by omega)
  have leftUsed : ¬ freeL x := by
    intro h
    have e : x ≠ u := by omega
    have := lc [x,u] (by simp [e]) (by simp [xl,h,lu,fu])
    simp only [List.length_cons,List.length_nil] at this
    omega
  have rightUsed : ¬ freeR (x+2*f) := by
    intro h
    have e : x+2*f ≠ v := by omega
    have := rc [x+2*f,v] (by simp [e]) (by simp [xr,h,rv,fv])
    simp only [List.length_cons,List.length_nil] at this
    omega
  obtain ⟨z,hz,i⟩ := getL _ leftUsed
  obtain ⟨w,hw,o⟩ := getR _ rightUsed
  have := data _ _ i
  have := data _ _ o
  have := repeated _ _ _ _ i o (by omega)
  omega

set_option maxHeartbeats 1200000 in
/-- One arbitrary row in addition to through-rows of any length. The
neighbor premise records actual hits on either side of a chosen triple. -/
theorem one_mixed (X N a : Int) (P : List Cell) (M : List Int)
    (inc : M.Pairwise (· < ·)) (labels : (P.map Prod.snd).Nodup)
    (tr : Through N P M) (steps : ∀ p ∈ P, 0 < p.2 ∧ p.2 ≤ N)
    (neighbors : ∀ p ∈ P, (0 < p.1-p.2 → p.1-p.2 ∈ M) ∧
      (p.1+3*p.2 < 3*N → p.1+3*p.2 ∈ M))
    (small : P.length ≤ 15) (pa : 0 < a) (an : a ≤ N)
    (fresh : a ∉ P.map Prod.snd)
    (hits : ∀ i : Int, 0 < i*a-X → i*a-X < 3*N → i*a-X ∈ M) :
    P.length + 1 ≤ M.length := by
  by_cases deficit : M.length < P.length+1
  · exfalso
    obtain ⟨size,wide,narrow,_,⟨p,hp,large,short⟩,i,lo,hi,bl,br,left,right,_,_⟩ :=
      six_hit_trap X N a P M inc labels tr steps small pa an fresh hits deficit
    let b := i*a-X
    change N < b at lo
    simp only [Int.add_mul,Int.sub_mul,Int.one_mul] at hi bl br left right
    have pos : 0 < N := by omega
    have hit (j : Int) (low : 0 < b+j*a) (high : b+j*a < 3*N) : b+j*a ∈ M := by
      have e : (i+j)*a-X = b+j*a := by unfold b; rw [Int.add_mul]; omega
      rw [← e]
      exact hits _ (by omega) (by omega)
    let f := fun p : Cell => (p.1,p.1+2*p.2)
    let L := M.filter fun x => decide (x < N)
    let B := M.filter fun x => decide (N < x ∧ x < 2*N)
    let R := M.filter fun x => decide (2*N < x)
    let S := B.map fun x => 2*x
    have en : (P.map f).Nodup := by
      apply List.pairwise_map.mpr
      apply (List.pairwise_map.mp labels).imp
      intro p q ne e
      simp only [f,Prod.mk.injEq] at e
      exact ne (by omega)
    have sn : S.Nodup := by
      have bi : B.Pairwise (· < ·) := List.Pairwise.filter _ inc
      apply List.pairwise_map.mpr
      exact bi.imp (by intro a b h e; omega)
  
    have inside : ∀ x ∈ P.map f, x.1 ∈ L ∧ x.2 ∈ R := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      obtain ⟨a,_,_,b,m,_,r⟩ := tr v hv
      simp [L,R,f,m,r,a,b]
    have mid : ∀ x ∈ P.map f, x.1+x.2 ∈ S := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,a,b,_,_,m,_⟩ := tr v hv
      refine List.mem_map.mpr ⟨v.1+v.2,?_,?_⟩
      · exact List.mem_filter.mpr ⟨m,decide_eq_true (And.intro a b)⟩
      · simp only [f]; omega
    have inj : ∀ x ∈ P.map f, ∀ y ∈ P.map f, step x = step y → x = y := by
      intro x hx y hy eq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      simp only [step,f] at eq
      rw [by_step P labels v q hv hq (by omega)]
  
    have band : L.length + S.length + R.length ≤ M.length := by
      unfold S
      rw [List.length_map]
      exact bands N M pos
    have bound (z) (hz : z ∈ P.map f) :
        z.1 < N ∧ 2*N < z.2 ∧ N < step z ∧ step z ≤ 2*N := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      have := tr v hv
      have := steps v hv
      simp only [f,step]; omega
    have tp := tr p hp
    have np := neighbors p hp
    have lm (x) (hx : x < N) (h : x ∈ M) : x ∈ L := by simp [L,h,hx]
    have rm (x) (hx : 2*N < x) (h : x ∈ M) : x ∈ R := by simp [R,h,hx]
    have sm (x) (hx : N < x ∧ x < 2*N) (h : x ∈ M) : 2*x ∈ S :=
      List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨h,decide_eq_true hx⟩,rfl⟩
    refine pinch N a b (P.map f) L R S en (List.Pairwise.filter _ inc) sn inside mid inj
      (by rw [List.length_map]; omega) (by rw [List.length_map f]; omega)
      bound wide narrow (by omega) (by omega)
      (lm _ (by omega) ?_) (lm _ (by omega) ?_) (rm _ (by omega) ?_) (rm _ (by omega) ?_)
      (sm _ (by omega) ?_) (sm _ (by omega) ?_) p.1 p.2 large
      (lm _ (by omega) tp.2.2.2.2.1) (rm _ (by omega) tp.2.2.2.2.2.2)
      (lm _ (by omega) (np.1 (by omega))) (rm _ (by omega) (np.2 (by omega)))
    · rw [show b-2*a = b+(-2)*a by omega]; exact hit _ (by omega) (by omega)
    · rw [show b-a = b+(-1)*a by omega]; exact hit _ (by omega) (by omega)
    · exact hit _ (by omega) (by omega)
    · exact hit _ (by omega) (by omega)
    · exact hits i (by omega) (by omega)
    · simpa using hit 1 (by omega) (by omega)
  · omega

#print axioms one_mixed

/-- Two consecutive multiples in the closed middle band, in offset
coordinates. In a regular window both inequalities are strict. -/
def Mixed (X N a : Int) : Prop :=
  ∃ i : Int, N ≤ i*a-X ∧ (i+1)*a-X ≤ 2*N

private def turn (X N a : Int) := ((X+N)/a)*a-X

private theorem regular_turn (X N a : Int) (pa : 0 < a) (an : a ≤ N)
    (pure : ¬ Mixed X N a) :
    0 < turn X N a ∧ turn X N a < N ∧ N < turn X N a+a ∧
    turn X N a+a < 2*N ∧ 2*N < turn X N a+2*a ∧ turn X N a+2*a < 3*N := by
  let i := (X+N)/a
  have h := Int.emod_add_mul_ediv (X+N) a
  rw [Int.mul_comm a] at h
  have := Int.emod_nonneg (X+N) (by omega : a ≠ 0)
  have := Int.emod_lt_of_pos (X+N) pa
  have p : ¬ (N ≤ i*a-X ∧ (i+1)*a-X ≤ 2*N) := fun t => pure ⟨i,t⟩
  have q : ¬ (N ≤ (i+1)*a-X ∧ (i+1+1)*a-X ≤ 2*N) := fun t => pure ⟨i+1,t⟩
  simp only [Int.add_mul,Int.one_mul] at p q
  unfold turn
  unfold i at p q
  omega

/-- In a deficient integer-window cover at least two labels have
consecutive multiples in the middle band, including possible cut marks. -/
theorem two_mixed (X N : Int) (A M : List Int)
    (nd : A.Nodup) (inc : M.Pairwise (· < ·))
    (good : ∀ a ∈ A, 0 < a ∧ a ≤ N) (covering : Covers X N A M)
    (small : A.length ≤ 16) (deficit : M.length < A.length) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ Mixed X N a ∧ Mixed X N b := by
  apply Classical.byContradiction
  intro no
  have nonempty : A ≠ [] := by intro h; simp [h] at deficit
  have choose : ∃ a ∈ A, ∀ b ∈ A.erase a, ¬ Mixed X N b := by
    by_cases h : ∃ a ∈ A, Mixed X N a
    · obtain ⟨a,ha,t⟩ := h
      refine ⟨a,ha,?_⟩
      intro b hb mixed
      have ne : a ≠ b := by intro e; subst b; exact nd.not_mem_erase hb
      have mem := (List.mem_erase_of_ne (Ne.symm ne)).mp hb
      exact no ⟨a,ha,b,mem,ne,t,mixed⟩
    · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ nonempty
      refine ⟨a,ha,?_⟩
      intro b hb mixed
      have ne : b ≠ a := by intro e; subst b; exact nd.not_mem_erase hb
      exact h ⟨b,(List.mem_erase_of_ne ne).mp hb,mixed⟩
  obtain ⟨a,ha,pure⟩ := choose
  let B := A.erase a
  let P := B.map fun b => (turn X N b,b)
  have sub (b) (hb : b ∈ B) : b ∈ A := by
    have ne : b ≠ a := by intro e; subst b; exact nd.not_mem_erase hb
    exact (List.mem_erase_of_ne ne).mp hb
  have sz : P.length = A.length-1 := by unfold P; rw [List.length_map]; exact List.length_erase_of_mem ha
  have map : P.map Prod.snd = B := by simp [P,Function.comp_def]
  have steps (p : Cell) (hp : p ∈ P) : 0 < p.2 ∧ p.2 ≤ N := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    exact good b (sub b hb)
  have hit (p : Cell) (hp : p ∈ P) (j : Int) (l : 0 < p.1+j*p.2)
      (r : p.1+j*p.2 < 3*N) : p.1+j*p.2 ∈ M := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    have e : ((X+N)/b+j)*b-X = turn X N b+j*b := by
      rw [Int.add_mul]; unfold turn; omega
    change turn X N b+j*b ∈ M
    change 0 < turn X N b+j*b at l
    change turn X N b+j*b < 3*N at r
    rw [← e]
    exact covering b (sub b hb) _ (by omega) (by omega)
  have tr : Through N P M := by
    intro p hp
    have info : 0 < p.1 ∧ p.1 < N ∧ N < p.1+p.2 ∧ p.1+p.2 < 2*N ∧
        2*N < p.1+2*p.2 ∧ p.1+2*p.2 < 3*N := by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      obtain ⟨pb,bn⟩ := good b (sub b hb)
      exact regular_turn X N b pb bn (pure b hb)
    have := steps p hp
    refine ⟨by omega,by omega,by omega,by omega,?_,?_,hit p hp 2 (by omega) (by omega)⟩
    · simpa using hit p hp 0 (by simp; omega) (by simp; omega)
    · simpa using hit p hp 1 (by simp; omega) (by simp; omega)
  have z := one_mixed X N a P M inc (by rw [map]; exact nd.erase a) tr steps (by
    intro p hp
    have := steps p hp
    have := tr p hp
    constructor
    · intro h
      rw [show p.1-p.2 = p.1+(-1)*p.2 by omega]
      exact hit p hp _ (by omega) (by omega)
    · intro h; exact hit p hp 3 (by omega) h)
    (by omega) (good a ha).1 (good a ha).2 (by rw [map]; exact nd.not_mem_erase) (covering a ha)
  omega

#print axioms two_mixed

/- Arithmetic reduction for the two-mixed-row argument. Here u counts
the through-rows, m the middle marks, k the total multiplicity of two
selected centers, n unused differences, h the cost and c the edge total.
The geometric hypotheses are explicit. -/
set_option maxHeartbeats 5000000 in
theorem pair_arithmetic (u m k n h c s : Nat)
    (size : u ≤ 14) (middle : 2 ≤ m) (sum : m+s = u+1) (live : 2 ≤ k)
    (sub : k ≤ u) (area : 4*(h+u+n) ≤ s*s)
    (coarse : c ≤ 2*h) (fine : m ≤ 4 → 5*c ≤ 8*h)
    (all : ∀ t : Nat, t*u ≤ c+m*(t*(t+1)/2))
    (apart : ∀ t j : Nat, t*u+j*k+2*(t*(t+1)/2) ≤
      c+t*k+m*(t*(t+1)/2)+j*(j+1)) :
    ¬ (k ≤ n+1 ∧ (m ≤ 5 → 5*c ≤ 8*h)) ∧
    (1 ≤ n → 2*k+2 ≤ s → 4 ≤ m → 2*k+(m-4)*(s/2) < u) ∧
    (2 ≤ n → 2*k+2 ≤ s →
      u = 14 ∧ (m = 4 ∨ m = 5) ∧ k ≤ 4 ∧ (m = 5 → c ≤ 18)) := by
  have a1 := all 1
  have b1 := apart 1 1
  have d1 := apart 1 2
  have a2 := all 2
  have b2 := apart 2 1
  have d2 := apart 2 2
  have a3 := all 3
  have b3 := apart 3 1
  have d3 := apart 3 2
  have a4 := all 4
  have b4 := apart 4 1
  have d4 := apart 4 2
  have a5 := all 5
  have b5 := apart 5 1
  have d5 := apart 5 2
  have possibilities : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
  rcases possibilities with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

#print axioms pair_arithmetic

end Erdos650PureThree.Profile

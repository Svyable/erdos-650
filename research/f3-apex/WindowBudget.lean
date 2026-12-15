import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max

/-! Missing cells forced by a single label in an open 3N window. -/
set_option autoImplicit false
namespace WindowBudget
open Finset

abbrev Marks := Finset ℤ
abbrev Edges := Finset (ℤ × ℤ)
def gap (e : ℤ × ℤ) := e.2 - e.1
def part (a : ℤ) (M : Marks) := M.filter (fun x => a ∣ x)

structure Cut (N : ℤ) (L M : Marks) (E : Edges) : Prop where
  inside : E ⊆ L ×ˢ M
  size : ∀ e ∈ E, 0 < gap e ∧ gap e ≤ N
  unique : ∀ e ∈ E, ∀ f ∈ E, gap e = gap f → e = f

/-- The ambient bands may include marks belonging to other labels. -/
structure Window (k N a : ℤ) (L M R : Marks) : Prop where
  pos : 0 < a
  left : ∀ x, a ∣ x → k < x → x ≤ k+N → x ∈ L
  middle : ∀ x, a ∣ x → (x ∈ M ↔ k+N < x ∧ x ≤ k+2*N)
  right : ∀ x, a ∣ x → k+2*N < x → x < k+3*N → x ∈ R

variable {k N a : ℤ} {L M R : Marks} {E F : Edges}

lemma missing (c : Cut N L M E) (a : ℤ) (S : Marks) (g : ℤ → ℤ)
    (maps : ∀ d : ℤ, a ∣ d → 0 < d → d ≤ N → g d ∈ S)
    (inj : Function.Injective g) :
    (part a L).card * (part a M).card + E.card ≤ L.card*M.card + S.card := by
  let P := part a L ×ˢ part a M
  have p : P ⊆ L ×ˢ M := product_subset_product (filter_subset _ _) (filter_subset _ _)
  have used : (P ∩ E).card ≤ S.card := by
    apply card_le_card_of_injOn (fun e => g (gap e))
    · intro e he
      obtain ⟨u,v⟩ := mem_inter.mp he
      obtain ⟨x,y⟩ := mem_product.mp u
      exact maps _ (Int.dvd_sub (mem_filter.mp y).2 (mem_filter.mp x).2) (c.size e v).1 (c.size e v).2
    · intro e he f hf eq
      exact c.unique _ (mem_inter.mp he).2 _ (mem_inter.mp hf).2 (inj eq)
  have h := card_le_card (sdiff_subset_sdiff p (Subset.refl E))
  have t := card_sdiff_add_card_inter P E
  have r := card_sdiff_add_card_eq_card c.inside
  rw [card_product] at r
  rw [show P.card = _ from card_product (part a L) (part a M)] at t
  omega

/-- Simultaneous budgets. The extra endpoint is charged only on the right. -/
theorem budgets (w : Window k N a L M R) (c : Cut N L M E) (d : Cut N M R F)
    (hne : (part a M).Nonempty) :
    let x := (part a L).card
    let y := (part a M).card
    let z := (part a R).card
    y ≤ x+1 ∧ y ≤ z+1 ∧
      x*y + E.card ≤ L.card*M.card + x ∧
      y*z + F.card ≤ M.card*R.card + z + 1 ∧
      y*z + F.card ≤ M.card*R.card + x := by
  let Y := part a M
  let u := Y.min' hne
  let v := Y.max' hne
  have hu : u ∈ Y := min'_mem Y hne
  have hv : v ∈ Y := max'_mem Y hne
  obtain ⟨um,du⟩ := mem_filter.mp hu
  obtain ⟨vm,dv⟩ := mem_filter.mp hv
  have ur := (w.middle u du).mp um
  have vr := (w.middle v dv).mp vm
  have pos := w.pos
  have lo : u-a ≤ k+N := by
    by_contra! h
    have e := Int.dvd_sub du (dvd_refl a)
    have m : u-a ∈ Y := mem_filter.mpr ⟨(w.middle _ e).mpr ⟨h,by omega⟩,e⟩
    have t : u ≤ u-a := min'_le Y _ m
    omega
  have hi : k+2*N < v+a := by
    by_contra! h
    have e := Int.dvd_add dv (dvd_refl a)
    have m : v+a ∈ Y := mem_filter.mpr ⟨(w.middle _ e).mpr ⟨by omega,h⟩,e⟩
    have t : v+a ≤ v := le_max' Y _ m
    omega
  have left (b : ℤ) (db : a ∣ b) (bp : 0 < b) (bn : b ≤ N) : u-b ∈ part a L := by
    have ba := Int.le_of_dvd bp db
    exact mem_filter.mpr ⟨w.left _ (Int.dvd_sub du db) (by omega) (by omega),Int.dvd_sub du db⟩
  have right (b : ℤ) (db : a ∣ b) (bp : 0 < b) (bn : b ≤ N) :
      v+b ∈ insert (k+3*N) (part a R) := by
    have ba := Int.le_of_dvd bp db
    by_cases eq : v+b = k+3*N
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert.mpr (.inr (mem_filter.mpr
      ⟨w.right _ (Int.dvd_add dv db) (by omega) (by omega),Int.dvd_add dv db⟩))
  have x : (Y.erase v).card ≤ (part a L).card := by
    apply card_le_card_of_injOn (fun t => u-(v-t))
    · intro t ht
      obtain ⟨ne,m⟩ := mem_erase.mp ht
      have r : t ≤ v := le_max' Y _ m
      obtain ⟨tm,dt⟩ := mem_filter.mp m
      have tr := (w.middle t dt).mp tm
      exact left _ (Int.dvd_sub dv dt) (by omega) (by omega)
    · intro t _ s _ e
      dsimp only at e
      omega
  have z : (Y.erase u).card ≤ (part a R).card := by
    apply card_le_card_of_injOn (fun t => v+(t-u))
    · intro t ht
      obtain ⟨ne,m⟩ := mem_erase.mp ht
      have r : u ≤ t := min'_le Y _ m
      obtain ⟨tm,dt⟩ := mem_filter.mp m
      have tr := (w.middle t dt).mp tm
      exact (mem_insert.mp (right _ (Int.dvd_sub dt du) (by omega) (by omega))).resolve_left (by omega)
    · intro t _ s _ e
      dsimp only at e
      omega
  have ix : Function.Injective (fun b : ℤ => u-b) := by intro i j e; exact sub_right_injective e
  have iz : Function.Injective (fun b : ℤ => v+b) := by intro i j e; exact add_left_cancel e
  have dl := missing c a _ _ left ix
  have dr := missing d a _ _ right iz
  have both := missing d a _ _ left ix
  have ex := card_erase_add_one hv
  have ez := card_erase_add_one hu
  have e := card_insert_le (k+3*N) (part a R)
  dsimp only
  change (Y.erase v).card ≤ _ at x
  change (Y.erase u).card ≤ _ at z
  unfold Y at *
  omega

/-- Charge both cuts to the same left band. For s middle multiples this
forces at least 2(s-1)^2 missing cells across the two cuts. -/
theorem combined (w : Window k N a L M R) (c : Cut N L M E) (d : Cut N M R F)
    (m : ℕ) (hy : m+1 ≤ (part a M).card) :
    2*m*m + E.card + F.card ≤ L.card*M.card + M.card*R.card := by
  have hne : (part a M).Nonempty := card_pos.mp (by omega)
  obtain ⟨hx,hz,h1,_,h2⟩ := budgets w c d hne
  let x := (part a L).card
  let z := (part a R).card
  change _ ≤ x+1 at hx
  change _ ≤ z+1 at hz
  have a1 := Nat.mul_le_mul_left x hy
  have a2 := Nat.mul_le_mul_right z hy
  have u := Nat.mul_le_mul_left (m-1) (show m ≤ x by omega)
  have v := Nat.mul_le_mul_left (m+1) (show m ≤ z by omega)
  by_cases h : m = 0
  · subst m
    have e := card_le_card c.inside
    have f := card_le_card d.inside
    rw [card_product] at e
    rw [card_product] at f
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  simp only [Nat.succ_sub_one] at u
  change x*_ + _ ≤ _ + x at h1
  change _*z + _ ≤ _ + x at h2
  grind

theorem at_most_three (w : Window k N a L M R) (c : Cut N L M E) (d : Cut N M R F)
    (cap : L.card*M.card + M.card*R.card < E.card + F.card + 18) :
    (part a M).card ≤ 3 := by
  by_contra! h
  have t := combined w c d 3 (by omega)
  omega

def edge (t b : ℤ) : ℤ × ℤ := (b*(t/b), b*(t/b)+b)

lemma gap_edge (t b : ℤ) : gap (edge t b) = b := by
  simp [gap,edge]

lemma across (t b : ℤ) (hb : 0 < b) :
    (edge t b).1 ≤ t ∧ t < (edge t b).2 ∧ (edge t b).2 ≤ t+b ∧
    b ∣ (edge t b).1 ∧ b ∣ (edge t b).2 := by
  have h := Int.emod_add_mul_ediv t b
  have m := Int.emod_nonneg t hb.ne'
  have n := Int.emod_lt_of_pos t hb
  unfold edge
  exact ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,
    Int.dvd_mul_right _ _,Int.dvd_add (Int.dvd_mul_right _ _) (dvd_refl b)⟩

lemma realize (t : ℤ) (D : Marks) (bounds : ∀ b ∈ D, 0 < b ∧ b ≤ N)
    (inside : ∀ b ∈ D, edge t b ∈ L ×ˢ M) :
    Cut N L M (D.image (edge t)) ∧ (D.image (edge t)).card = D.card := by
  have inj : Function.Injective (edge t) := by
    intro i j e
    simpa only [gap_edge] using congrArg gap e
  refine ⟨⟨?_,?_,?_⟩,card_image_of_injOn inj.injOn⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact inside b hb
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    rw [gap_edge]
    exact bounds b hb
  · intro x hx y hy eq
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    obtain ⟨c,_,rfl⟩ := mem_image.mp hy
    rw [gap_edge,gap_edge] at eq
    rw [eq]

/-- D contains the active labels, with N removed if N divides k.
The mark set A can still include the two aligned anchors. -/
structure Data (k N : ℤ) (D A : Marks) : Prop where
  bounds : ∀ b ∈ D, 0 < b ∧ b ≤ N
  active : N ∈ D → ¬ N ∣ k
  covers : ∀ b ∈ D, ∀ x, b ∣ x → k < x → x < k+3*N → x ∈ A

def bandL (k N : ℤ) (A : Marks) := A.filter (fun x => k < x ∧ x ≤ k+N)
def bandM (k N : ℤ) (A : Marks) := A.filter (fun x => k+N < x ∧ x ≤ k+2*N)
def bandR (k N : ℤ) (A : Marks) := A.filter (fun x => k+2*N < x ∧ x < k+3*N)

variable {D A : Marks}

lemma Data.window (h : Data k N D A) (ha : a ∈ D) :
    Window k N a (bandL k N A) (bandM k N A) (bandR k N A) := by
  obtain ⟨p,q⟩ := h.bounds a ha
  refine ⟨p,?_,?_,?_⟩
  · intro x dx l r
    exact mem_filter.mpr ⟨h.covers a ha x dx l (by omega),l,r⟩
  · intro x dx
    refine ⟨fun e => (mem_filter.mp e).2,?_⟩
    rintro ⟨l,r⟩
    exact mem_filter.mpr ⟨h.covers a ha x dx (by omega) (by omega),l,r⟩
  · intro x dx l r
    exact mem_filter.mpr ⟨h.covers a ha x dx (by omega) r,l,r⟩

theorem Data.cuts (h : Data k N D A) :
    (Cut N (bandL k N A) (bandM k N A) (D.image (edge (k+N))) ∧
     (D.image (edge (k+N))).card = D.card) ∧
    (Cut N (bandM k N A) (bandR k N A) (D.image (edge (k+2*N))) ∧
     (D.image (edge (k+2*N))).card = D.card) := by
  constructor
  · apply realize _ _ h.bounds
    intro b hb
    obtain ⟨p,q⟩ := h.bounds b hb
    have w := h.window hb
    obtain ⟨l,r,t,x,y⟩ := across (k+N) b p
    have g := gap_edge (k+N) b
    unfold gap at g
    exact mem_product.mpr ⟨w.left _ x (by omega) l,(w.middle _ y).mpr ⟨r,by omega⟩⟩
  · apply realize _ _ h.bounds
    intro b hb
    obtain ⟨p,q⟩ := h.bounds b hb
    have w := h.window hb
    obtain ⟨l,r,t,x,y⟩ := across (k+2*N) b p
    have g := gap_edge (k+2*N) b
    unfold gap at g
    have top : (edge (k+2*N) b).2 < k+3*N := by
      by_contra! e
      have eq : b=N := by omega
      subst b
      apply h.active hb
      rw [show (edge (k+2*N) N).2 = k+3*N by omega] at y
      have z := Int.dvd_sub y (Int.dvd_mul_left 3 N)
      simpa using z
    exact mem_product.mpr ⟨(w.middle _ x).mpr ⟨by omega,l⟩,w.right _ y r top⟩

/-- Uniform budget expressed only in label and mark counts. -/
theorem Data.budget (h : Data k N D A) (ha : a ∈ D) (m : ℕ)
    (hy : m+1 ≤ (part a (bandM k N A)).card) :
    2*m*m + 2*D.card ≤ (bandM k N A).card * ((bandL k N A).card + (bandR k N A).card) := by
  obtain ⟨⟨c,hc⟩,d,hd⟩ := h.cuts
  have t := combined (h.window ha) c d m hy
  rw [hc,hd,Nat.mul_comm (bandL k N A).card] at t
  rw [Nat.mul_add]
  omega

theorem Data.thirteen (h : Data k N D A) (ha : a ∈ D)
    (marks : (bandL k N A).card + (bandM k N A).card + (bandR k N A).card ≤ 13)
    (labels : 13 ≤ D.card) : (part a (bandM k N A)).card ≤ 3 := by
  by_contra! t
  have w := h.budget ha 3 (by omega)
  have cap : ∀ l m r : ℕ, l+m+r ≤ 13 → m*(l+r) ≤ 42 := by
    intro l m r hm
    have u := Nat.mul_le_mul_left m (show l+r ≤ 13-m by omega)
    have a' : m ≤ 13 := by omega
    have all : ∀ j : Fin 14, j.val*(13-j.val) ≤ 42 := by decide
    exact u.trans (all ⟨m,by omega⟩)
  have := cap _ _ _ marks
  omega


/-- The first and last middle multiples are the two inner cut endpoints.
Their distance gives exactly the three possible adjacency patterns.
In the third case there is an extra mark on each outer side. -/
theorem Data.adjacencyOfSmall (h : Data k N D A) (ha : a ∈ D)
    (small : (part a (bandM k N A)).card ≤ 3) :
    let u := (edge (k+N) a).2
    let v := (edge (k+2*N) a).1
    let Y := part a (bandM k N A)
    (u=v ∧ Y={u}) ∨
    (v=u+a ∧ Y={u,v}) ∨
    (v=u+2*a ∧ Y={u,u+a,v} ∧ u-2*a ∈ bandL k N A ∧ v+2*a ∈ bandR k N A) := by
  let u := (edge (k+N) a).2
  let v := (edge (k+2*N) a).1
  let Y := part a (bandM k N A)
  have w := h.window ha
  obtain ⟨p,q⟩ := h.bounds a ha
  obtain ⟨_,l,l',_,du⟩ := across (k+N) a p
  obtain ⟨r,_,_,dv,_⟩ := across (k+2*N) a p
  have left : k+N < u ∧ u ≤ k+N+a := ⟨l,l'⟩
  have right : v ≤ k+2*N ∧ k+2*N < v+a := by
    have t := (across (k+2*N) a p).2.1
    exact ⟨r,t⟩
  change a ∣ u at du
  change a ∣ v at dv
  have mem (t : ℤ) : t ∈ Y ↔ a ∣ t ∧ k+N < t ∧ t ≤ k+2*N := by
    unfold Y part
    rw [mem_filter]
    exact ⟨fun e => ⟨e.2,(w.middle t e.2).mp e.1⟩,fun e => ⟨(w.middle t e.1).mpr e.2,e.1⟩⟩
  have bounds (t : ℤ) (ht : t ∈ Y) : u ≤ t ∧ t ≤ v := by
    obtain ⟨dt,_,_⟩ := (mem t).mp ht
    constructor
    · by_contra! e
      have := Int.le_of_dvd (by omega : 0 < u-t) (Int.dvd_sub du dt)
      omega
    · by_contra! e
      have := Int.le_of_dvd (by omega : 0 < t-v) (Int.dvd_sub dt dv)
      omega
  have hu : u ∈ Y := (mem _).mpr ⟨du,by omega,by omega⟩
  have hv : v ∈ Y := (mem _).mpr ⟨dv,by omega,by omega⟩
  have cap : Y.card ≤ 3 := small
  by_cases same : u=v
  · left
    refine ⟨same,?_⟩
    change Y = {u}
    ext t
    rw [mem_singleton]
    exact ⟨fun e => by have := bounds t e; omega,fun e => e.symm ▸ hu⟩
  have sep := Int.le_of_dvd (by have := bounds u hu; omega : 0 < v-u) (Int.dvd_sub dv du)
  by_cases two : v=u+a
  · right; left
    refine ⟨two,?_⟩
    change Y = {u,v}
    ext t
    simp only [mem_insert,mem_singleton]
    constructor
    · intro e
      obtain ⟨dt,_,_⟩ := (mem t).mp e
      have b := bounds t e
      by_cases htu : t=u
      · exact Or.inl htu
      have := Int.le_of_dvd (by omega : 0 < t-u) (Int.dvd_sub dt du)
      omega
    · rintro (rfl|rfl) <;> assumption
  have mid : u+a ∈ Y := (mem _).mpr ⟨Int.dvd_add du (dvd_refl a),by omega,by omega⟩
  have e : Y = {u,u+a,v} := by
    have sub : ({u,u+a,v} : Marks) ⊆ Y := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    have size : ({u,u+a,v} : Marks).card = 3 := by
      rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;> simp <;> omega
    exact (eq_of_subset_of_card_le sub (by omega)).symm
  have dm := Int.dvd_add du (dvd_refl a)
  have := Int.le_of_dvd (by omega : 0 < v-(u+a)) (Int.dvd_sub dv dm)
  have last : u+2*a ∈ Y := (mem _).mpr
    ⟨by rw [show u+2*a=u+a+a by omega]; exact Int.dvd_add dm (dvd_refl a),by omega,by omega⟩
  rw [e,mem_insert,mem_insert,mem_singleton] at last
  have dv2 := Int.dvd_mul_left 2 a
  exact Or.inr (Or.inr ⟨by change v=u+2*a; omega,e,
    w.left _ (Int.dvd_sub du dv2) (by omega) (by omega),
    w.right _ (Int.dvd_add dv dv2) (by omega) (by omega)⟩)

theorem Data.adjacency (h : Data k N D A) (ha : a ∈ D)
    (marks : (bandL k N A).card + (bandM k N A).card + (bandR k N A).card ≤ 13)
    (labels : 13 ≤ D.card) :
    let u := (edge (k+N) a).2
    let v := (edge (k+2*N) a).1
    let Y := part a (bandM k N A)
    (u=v ∧ Y={u}) ∨
    (v=u+a ∧ Y={u,v}) ∨
    (v=u+2*a ∧ Y={u,u+a,v} ∧ u-2*a ∈ bandL k N A ∧ v+2*a ∈ bandR k N A) :=
  h.adjacencyOfSmall ha (h.thirteen ha marks labels)

#print axioms WindowBudget.Data.adjacency

lemma band_count (k N : ℤ) (A : Marks) :
    (bandL k N A).card + (bandM k N A).card + (bandR k N A).card ≤ A.card := by
  have d : Disjoint (bandL k N A) (bandM k N A) := by
    rw [disjoint_left]
    intro i hi hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  have e : Disjoint (bandL k N A ∪ bandM k N A) (bandR k N A) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨l,r⟩ := (mem_filter.mp hj).2
    rcases mem_union.mp hi with g|g <;> obtain ⟨u,v⟩ := (mem_filter.mp g).2 <;> omega
  rw [← card_union_of_disjoint d,← card_union_of_disjoint e]
  apply card_le_card
  exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)

/-- A Hall failure with at most thirteen marks has at least as many
active labels as marks, even after deleting the exceptional label. -/
theorem Data.deficient (h : Data k N D A) (ha : a ∈ D) (marks : A.card ≤ 13)
    (labels : A.card ≤ D.card) : (part a (bandM k N A)).card ≤ 3 := by
  by_contra! bad
  have z := h.budget ha 3 (by omega)
  have cap : ∀ m t : Fin 14, m.val+t.val ≤ 13 → m.val*t.val < 18+2*(m.val+t.val) := by
    decide
  have := band_count k N A
  have := cap ⟨(bandM k N A).card,by omega⟩
    ⟨(bandL k N A).card+(bandR k N A).card,by omega⟩ (by dsimp; omega)
  dsimp at this
  omega

#print axioms WindowBudget.Data.deficient

/-- Direct size test requiring no profile data. -/
theorem Data.small (h : Data k N D A) (ha : a ∈ D) (marks : A.card ≤ 13)
    (labels : 13 ≤ D.card) : (part a (bandM k N A)).card ≤ 3 :=
  h.thirteen ha ((band_count k N A).trans marks) labels

#print axioms WindowBudget.Data.small
end WindowBudget
#print axioms WindowBudget.budgets
#print axioms WindowBudget.combined
#print axioms WindowBudget.Data.cuts
#print axioms WindowBudget.Data.budget
#print axioms WindowBudget.Data.thirteen

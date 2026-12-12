import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Lean

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650Twelve

abbrev Edge := ℤ × ℤ

def row (E : Finset Edge) (x : ℤ) (M : Finset ℤ) : Finset ℤ :=
  M.filter (fun t => (x,t) ∈ E)

def col (E : Finset Edge) (y : ℤ) (L : Finset ℤ) : Finset ℤ :=
  L.filter (fun t => (t,y) ∈ E)

theorem mem_row {E : Finset Edge} {x t : ℤ} {M : Finset ℤ} :
    t ∈ row E x M ↔ t ∈ M ∧ (x,t) ∈ E := Finset.mem_filter

theorem mem_col {E : Finset Edge} {y t : ℤ} {L : Finset ℤ} :
    t ∈ col E y L ↔ t ∈ L ∧ (t,y) ∈ E := Finset.mem_filter

/-- The two distinguished strips can be counted without counting their corner twice.
Equality forces the off-strip rectangle to be complete and the corner to be absent. -/
theorem strip_capacity (E : Finset Edge) (L M : Finset ℤ) (x y : ℤ)
    (hx : x ∈ L) (hy : y ∈ M) (hsub : E ⊆ L ×ˢ M) :
    E.card ≤ (L.card-1)*(M.card-1)+(row E x M).card+(col E y L).card ∧
    (E.card = (L.card-1)*(M.card-1)+(row E x M).card+(col E y L).card →
      L.erase x ×ˢ M.erase y ⊆ E ∧ (x,y) ∉ E) := by
  classical
  let P := L.erase x ×ˢ M.erase y
  let U := ({x} : Finset ℤ) ×ˢ row E x M
  let V := (col E y L).erase x ×ˢ ({y} : Finset ℤ)
  let C := P ∪ U ∪ V
  have hEC : E ⊆ C := by
    rintro ⟨w,t⟩ he
    obtain ⟨hw,ht⟩ := Finset.mem_product.mp (hsub he)
    by_cases hwx : w=x
    · subst w
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨by simp,mem_row.mpr ⟨ht,he⟩⟩))
    · by_cases hty : t=y
      · subst t
        exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hwx,mem_col.mpr ⟨hw,he⟩⟩,by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hwx,hw⟩,
            Finset.mem_erase.mpr ⟨hty,ht⟩⟩))
  have hP : P.card = (L.card-1)*(M.card-1) := by
    simp [P,Finset.card_erase_of_mem hx,Finset.card_erase_of_mem hy]
  have hU : U.card = (row E x M).card := by simp [U]
  have hV : V.card = ((col E y L).erase x).card := by simp only [V, Finset.card_product, Finset.card_singleton, Nat.mul_one]
  have hsubcard : ((col E y L).erase x).card ≤ (col E y L).card :=
    Finset.card_le_card (Finset.erase_subset _ _)
  have hC : C.card ≤ P.card+U.card+V.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have heC := Finset.card_le_card hEC
  rw [hP,hU,hV] at hC
  refine ⟨by omega,?_⟩
  intro heq
  have hcardEq : E.card=C.card := by omega
  have hCV : C = E := (Finset.eq_of_subset_of_card_le hEC (by omega)).symm
  constructor
  · intro e he
    rw [← hCV]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  · intro hcorner
    have hxcol : x ∈ col E y L := mem_col.mpr ⟨hx,hcorner⟩
    have hErase := Finset.card_erase_add_one hxcol
    omega

/-- Ordered cut geometry, with closure and the actual cross-cut transport
of consecutive multiples. Gap uniqueness is included explicitly. -/
structure Geometry (L M R : Finset ℤ) (E F : Finset Edge) : Prop where
  LM : ∀ w ∈ L, ∀ t ∈ M, w < t
  MR : ∀ t ∈ M, ∀ z ∈ R, t < z
  left_sub : E ⊆ L ×ˢ M
  right_sub : F ⊆ M ×ˢ R
  succ : ∀ w t : ℤ, (w,t) ∈ E → 2*t-w ∈ L ∪ M ∪ R
  pred : ∀ t z : ℤ, (t,z) ∈ F → 2*t-z ∈ L ∪ M ∪ R
  forward : ∀ w t : ℤ, (w,t) ∈ E → 2*t-w ∈ R → (t,2*t-w) ∈ F
  backward : ∀ t z : ℤ, (t,z) ∈ F → 2*t-z ∈ L → (2*t-z,t) ∈ E
  gap_left : ∀ e ∈ E, ∀ f ∈ E, e.2-e.1=f.2-f.1 → e=f
  gap_right : ∀ e ∈ F, ∀ f ∈ F, e.2-e.1=f.2-f.1 → e=f

/-- An edge from the first middle point reflects into the left third. -/
theorem low_predecessor {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (t₀ : ℤ) (ht₀ : ∀ t ∈ M, t₀ ≤ t)
    {z : ℤ} (he : (t₀,z) ∈ F) :
    2*t₀-z ∈ L ∧ (2*t₀-z,t₀) ∈ E := by
  obtain ⟨ht,hz⟩ := Finset.mem_product.mp (h.right_sub he)
  have htz := h.MR t₀ ht z hz
  have hp := h.pred t₀ z he
  have hpL : 2*t₀-z ∈ L := by
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact hp
      · have := ht₀ _ hp
        omega
    · have := h.MR t₀ ht _ hp
      omega
  exact ⟨hpL,h.backward t₀ z he hpL⟩

/-- The dual statement at the last middle point. -/
theorem high_successor {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (t₁ : ℤ) (ht₁ : ∀ t ∈ M, t ≤ t₁)
    {w : ℤ} (he : (w,t₁) ∈ E) :
    2*t₁-w ∈ R ∧ (t₁,2*t₁-w) ∈ F := by
  obtain ⟨hw,ht⟩ := Finset.mem_product.mp (h.left_sub he)
  have hwt := h.LM w hw t₁ ht
  have hs := h.succ w t₁ he
  have hsR : 2*t₁-w ∈ R := by
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_union.mp hs with hs | hs
      · have := h.LM _ hs t₁ ht
        omega
      · have := ht₁ _ hs
        omega
    · exact hs
  exact ⟨hsR,h.forward w t₁ he hsR⟩

/-- All first-cut edges in a reflected predecessor row have successors
in R, with no possibility of escaping to another middle point. -/
theorem low_row_image {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (t₀ z : ℤ) (ht₀ : ∀ t ∈ M, t₀ ≤ t)
    (he : (t₀,z) ∈ F) :
    (row E (2*t₀-z) M).image (fun t => 2*t-(2*t₀-z)) ⊆ R := by
  intro v hv
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨ht,he'⟩ := mem_row.mp ht
  obtain ⟨_,hz⟩ := Finset.mem_product.mp (h.right_sub he)
  have htz := ht₀ t ht
  have hsucc := h.succ _ t he'
  rcases Finset.mem_union.mp hsucc with hs | hs
  · rcases Finset.mem_union.mp hs with hs | hs
    · have h₁ := h.LM _ hs t ht
      have h₂ := h.MR t ht z hz
      omega
    · have h₁ := h.MR _ hs z hz
      omega
  · exact hs

theorem low_row_card {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (t₀ z : ℤ) (ht₀ : ∀ t ∈ M, t₀ ≤ t)
    (he : (t₀,z) ∈ F) :
    (row E (2*t₀-z) M).card ≤ R.card := by
  have hc := Finset.card_le_card (low_row_image h t₀ z ht₀ he)
  have hinj : Function.Injective (fun t : ℤ => 2*t-(2*t₀-z)) := by
    intro a b hab
    change 2*a-(2*t₀-z)=2*b-(2*t₀-z) at hab
    omega
  rw [Finset.card_image_of_injective _ hinj] at hc
  exact hc

/-- Dual of low_row_image, with predecessor images now lying in L. -/
theorem high_col_image {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (t₁ w : ℤ) (ht₁ : ∀ t ∈ M, t ≤ t₁)
    (he : (w,t₁) ∈ E) :
    (col F (2*t₁-w) M).image (fun t => 2*t-(2*t₁-w)) ⊆ L := by
  intro v hv
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨ht,he'⟩ := mem_col.mp ht
  obtain ⟨hw,_⟩ := Finset.mem_product.mp (h.left_sub he)
  have htz := ht₁ t ht
  have hpred := h.pred t _ he'
  rcases Finset.mem_union.mp hpred with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact hp
    · have h₁ := h.LM w hw _ hp
      omega
  · have h₁ := h.MR t ht _ hp
    have h₂ := h.LM w hw t ht
    omega

theorem high_col_card {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (t₁ w : ℤ) (ht₁ : ∀ t ∈ M, t ≤ t₁)
    (he : (w,t₁) ∈ E) :
    (col F (2*t₁-w) M).card ≤ L.card := by
  have hc := Finset.card_le_card (high_col_image h t₁ w ht₁ he)
  have hinj : Function.Injective (fun t : ℤ => 2*t-(2*t₁-w)) := by
    intro a b hab
    change 2*a-(2*t₁-w)=2*b-(2*t₁-w) at hab
    omega
  rw [Finset.card_image_of_injective _ hinj] at hc
  exact hc

/-- The first/last rows at the true outer extrema share at most one midpoint. -/
theorem midpoint_strips {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (ell rho : ℤ) (hell : ell ∈ L) (hrho : rho ∈ R)
    (hl : ∀ w ∈ L, ell ≤ w) (hr : ∀ z ∈ R, z ≤ rho) :
    (row E ell M).card+(col F rho M).card ≤ M.card+1 := by
  classical
  let A := row E ell M
  let B := col F rho M
  have low : ∀ t ∈ A, 2*t ≤ ell+rho := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_row.mp ht
    have hs := h.succ ell t he
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_union.mp hs with hs | hs
      · have hlt := h.LM _ hs t ht
        have hlr := h.LM ell hell t ht
        omega
      · have := h.MR _ hs rho hrho
        omega
    · have := hr _ hs
      omega
  have high : ∀ t ∈ B, ell+rho ≤ 2*t := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_col.mp ht
    have hp := h.pred t rho he
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · have := hl _ hp
        omega
      · have := h.LM ell hell _ hp
        omega
    · have hlt := h.MR t ht _ hp
      have htr := h.MR t ht rho hrho
      omega
  have hu : A ∪ B ⊆ M := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (mem_row.mp ht).1
    · exact (mem_col.mp ht).1
  have hi : (A ∩ B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_inter.mp ha
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_inter.mp hb
    have := low a ha₁
    have := high a ha₂
    have := low b hb₁
    have := high b hb₂
    omega
  have hc := Finset.card_union_add_card_inter A B
  have huc := Finset.card_le_card hu
  change A.card+B.card ≤ M.card+1
  omega

#print axioms strip_capacity
#print axioms low_predecessor
#print axioms high_successor
#print axioms low_row_image
#print axioms low_row_card
#print axioms high_col_image
#print axioms high_col_card
#print axioms midpoint_strips





/-- If a complete first rectangle contains a reflected predecessor row,
the middle cannot outnumber the right third. At equality its originating
second-cut edge must end at the minimum right point. -/
theorem saturated_left_minimum {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hfull : E = L ×ˢ M)
    (t₀ z : ℤ) (ht₀ : ∀ t ∈ M, t₀ ≤ t)
    (he : (t₀,z) ∈ F) :
    M.card ≤ R.card ∧ (M.card = R.card → ∀ y ∈ R, z ≤ y) := by
  obtain ⟨hw,_⟩ := low_predecessor h t₀ ht₀ he
  have hr : row E (2*t₀-z) M = M := by
    ext t
    rw [mem_row,hfull,Finset.mem_product]
    simp only [hw,true_and,and_self]
  have hsub := low_row_image h t₀ z ht₀ he
  rw [hr] at hsub
  have hi : Function.Injective (fun t : ℤ => 2*t-(2*t₀-z)) := by
    intro a b hab
    change 2*a-(2*t₀-z)=2*b-(2*t₀-z) at hab
    omega
  have hc := Finset.card_image_of_injective M hi
  have hle := Finset.card_le_card hsub
  refine ⟨by omega,?_⟩
  intro heq y hy
  have heq' : M.image (fun t => 2*t-(2*t₀-z)) = R :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq'] at hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  have := ht₀ t ht
  omega

theorem saturated_right_maximum {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hfull : F = M ×ˢ R)
    (t₁ w : ℤ) (ht₁ : ∀ t ∈ M, t ≤ t₁)
    (he : (w,t₁) ∈ E) :
    M.card ≤ L.card ∧ (M.card = L.card → ∀ y ∈ L, y ≤ w) := by
  obtain ⟨hz,_⟩ := high_successor h t₁ ht₁ he
  have hr : col F (2*t₁-w) M = M := by
    ext t
    rw [mem_col,hfull,Finset.mem_product]
    simp only [hz,and_true,and_self]
  have hsub := high_col_image h t₁ w ht₁ he
  rw [hr] at hsub
  have hi : Function.Injective (fun t : ℤ => 2*t-(2*t₁-w)) := by
    intro a b hab
    change 2*a-(2*t₁-w)=2*b-(2*t₁-w) at hab
    omega
  have hc := Finset.card_image_of_injective M hi
  have hle := Finset.card_le_card hsub
  refine ⟨by omega,?_⟩
  intro heq y hy
  have heq' : M.image (fun t => 2*t-(2*t₁-w)) = L :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq'] at hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  have := ht₁ t ht
  omega

/-- Reflection of two edges into the middle creates a repeated gap if
both crossed edges are present. Works at any scale and cardinality. -/
theorem crossed_reflections (E : Finset Edge) (a v w : ℤ)
    (hvw : v ≠ w)
    (hgap : ∀ e ∈ E, ∀ f ∈ E, e.2-e.1=f.2-f.1 → e=f)
    (hv : (v,2*a-w) ∈ E) (hw : (w,2*a-v) ∈ E) : False := by
  have he := hgap (v,2*a-w) hv (w,2*a-v) hw (by dsimp; omega)
  exact hvw (congrArg Prod.fst he)

/-- A finite Hall-defect profile with full first rectangle is impossible
if the middle third has at least as many points as the right third. -/
theorem saturated_left_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hfull : E = L ×ˢ M)
    (ell rho t₀ : ℤ) (hell : ell ∈ L) (hrho : rho ∈ R) (ht : t₀ ∈ M)
    (hl : ∀ w ∈ L, ell ≤ w) (hr : ∀ z ∈ R, z ≤ rho)
    (ht₀ : ∀ t ∈ M, t₀ ≤ t) (hmr : R.card ≤ M.card) :
    F.card ≤ (M.card-1)*(R.card-1)+1+(if M.card=R.card then 1 else 0) := by
  have hrow : row E ell M = M := by
    ext t
    rw [mem_row,hfull,Finset.mem_product]
    simp only [hell,true_and,and_self]
  have hmid := midpoint_strips h ell rho hell hrho hl hr
  rw [hrow] at hmid
  have hd : (row F t₀ R).card ≤ if M.card=R.card then 1 else 0 := by
    split
    · rename_i heq
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,hea⟩ := mem_row.mp ha
      obtain ⟨hb,heb⟩ := mem_row.mp hb
      have h₁ := (saturated_left_minimum h hfull t₀ a ht₀ hea).2 heq b hb
      have h₂ := (saturated_left_minimum h hfull t₀ b ht₀ heb).2 heq a ha
      omega
    · rename_i hne
      have hzero : row F t₀ R = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have := (saturated_left_minimum h hfull t₀ a ht₀ (mem_row.mp ha).2).1
        omega
      simp [hzero]
  have hc := (strip_capacity F M R t₀ rho ht hrho h.right_sub).1
  omega

theorem saturated_right_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hfull : F = M ×ˢ R)
    (ell rho t₁ : ℤ) (hell : ell ∈ L) (hrho : rho ∈ R) (ht : t₁ ∈ M)
    (hl : ∀ w ∈ L, ell ≤ w) (hr : ∀ z ∈ R, z ≤ rho)
    (ht₁ : ∀ t ∈ M, t ≤ t₁) (hml : L.card ≤ M.card) :
    E.card ≤ (L.card-1)*(M.card-1)+1+(if M.card=L.card then 1 else 0) := by
  have hcol : col F rho M = M := by
    ext t
    rw [mem_col,hfull,Finset.mem_product]
    simp only [hrho,and_true,and_self]
  have hmid := midpoint_strips h ell rho hell hrho hl hr
  rw [hcol] at hmid
  have hd : (col E t₁ L).card ≤ if M.card=L.card then 1 else 0 := by
    split
    · rename_i heq
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,hea⟩ := mem_col.mp ha
      obtain ⟨hb,heb⟩ := mem_col.mp hb
      have h₁ := (saturated_right_maximum h hfull t₁ a ht₁ hea).2 heq b hb
      have h₂ := (saturated_right_maximum h hfull t₁ b ht₁ heb).2 heq a ha
      omega
    · rename_i hne
      have hzero : col E t₁ L = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have := (saturated_right_maximum h hfull t₁ a ht₁ (mem_col.mp ha).2).1
        omega
      simp [hzero]
  have hc := (strip_capacity E L M ell t₁ hell ht h.left_sub).1
  omega

/-- Four asymmetric regular profiles fail by the general saturation bound. -/
theorem asymmetric_twelve_impossible {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F)
    (hE : E.card=12) (hF : F.card=12)
    (hprof : (L.card=2 ∧ M.card=6 ∧ R.card=3) ∨
      (L.card=3 ∧ M.card=4 ∧ R.card=4) ∨
      (L.card=3 ∧ M.card=6 ∧ R.card=2) ∨
      (L.card=4 ∧ M.card=4 ∧ R.card=3)) : False := by
  classical
  have hL : L.Nonempty := Finset.card_pos.mp (by rcases hprof with h|h|h|h <;> omega)
  have hM : M.Nonempty := Finset.card_pos.mp (by rcases hprof with h|h|h|h <;> omega)
  have hR : R.Nonempty := Finset.card_pos.mp (by rcases hprof with h|h|h|h <;> omega)
  let ell := L.min' hL
  let rho := R.max' hR
  let t₀ := M.min' hM
  let t₁ := M.max' hM
  have hell : ell ∈ L := Finset.min'_mem _ _
  have hrho : rho ∈ R := Finset.max'_mem _ _
  have ht₀ : t₀ ∈ M := Finset.min'_mem _ _
  have ht₁ : t₁ ∈ M := Finset.max'_mem _ _
  have hl : ∀ w ∈ L, ell ≤ w := fun w hw => Finset.min'_le _ _ hw
  have hr : ∀ z ∈ R, z ≤ rho := fun z hz => Finset.le_max' _ _ hz
  have hmin : ∀ t ∈ M, t₀ ≤ t := fun t ht => Finset.min'_le _ _ ht
  have hmax : ∀ t ∈ M, t ≤ t₁ := fun t ht => Finset.le_max' _ _ ht
  rcases hprof with hpr|hpr|hpr|hpr
  · have hfull : E = L ×ˢ M := Finset.eq_of_subset_of_card_le h.left_sub (by
      rw [Finset.card_product,hpr.1,hpr.2.1,hE])
    have hc := saturated_left_capacity h hfull ell rho t₀ hell hrho ht₀ hl hr hmin (by omega)
    rw [hF,hpr.2.1,hpr.2.2] at hc
    norm_num at hc
  · have hfull : E = L ×ˢ M := Finset.eq_of_subset_of_card_le h.left_sub (by
      rw [Finset.card_product,hpr.1,hpr.2.1,hE])
    have hc := saturated_left_capacity h hfull ell rho t₀ hell hrho ht₀ hl hr hmin (by omega)
    rw [hF,hpr.2.1,hpr.2.2] at hc
    norm_num at hc
  · have hfull : F = M ×ˢ R := Finset.eq_of_subset_of_card_le h.right_sub (by
      rw [Finset.card_product,hpr.2.1,hpr.2.2,hF])
    have hc := saturated_right_capacity h hfull ell rho t₁ hell hrho ht₁ hl hr hmax (by omega)
    rw [hE,hpr.1,hpr.2.1] at hc
    norm_num at hc
  · have hfull : F = M ×ˢ R := Finset.eq_of_subset_of_card_le h.right_sub (by
      rw [Finset.card_product,hpr.2.1,hpr.2.2,hF])
    have hc := saturated_right_capacity h hfull ell rho t₁ hell hrho ht₁ hl hr hmax (by omega)
    rw [hE,hpr.1,hpr.2.1] at hc
    norm_num at hc

#print axioms saturated_left_minimum
#print axioms saturated_right_maximum
#print axioms crossed_reflections
#print axioms saturated_left_capacity
#print axioms saturated_right_capacity
#print axioms asymmetric_twelve_impossible




/-- Count two distinguished rows once, leaving the other rectangle. -/
theorem two_rows_capacity (E : Finset Edge) (L M : Finset ℤ) (u v : ℤ)
    (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v)
    (hsub : E ⊆ L ×ˢ M) :
    E.card ≤ (L.card-2)*M.card+(row E u M).card+(row E v M).card := by
  classical
  let P := (L.erase u).erase v ×ˢ M
  let U := ({u} : Finset ℤ) ×ˢ row E u M
  let V := ({v} : Finset ℤ) ×ˢ row E v M
  have hv' : v ∈ L.erase u := Finset.mem_erase.mpr ⟨Ne.symm hne,hv⟩
  have hcov : E ⊆ P ∪ U ∪ V := by
    rintro ⟨x,t⟩ he
    obtain ⟨hx,ht⟩ := Finset.mem_product.mp (hsub he)
    by_cases hxu : x=u
    · subst x
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨by simp,mem_row.mpr ⟨ht,he⟩⟩))
    · by_cases hxv : x=v
      · subst x
        exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨by simp,mem_row.mpr ⟨ht,he⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr
            ⟨hxv,Finset.mem_erase.mpr ⟨hxu,hx⟩⟩,ht⟩))
  have hc := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hp : P.card=(L.card-2)*M.card := by
    simp only [P,Finset.card_product,Finset.card_erase_of_mem hv',Finset.card_erase_of_mem hu]
    congr 1
  have hU : U.card=(row E u M).card := by
    simp only [U,Finset.card_product,Finset.card_singleton,Nat.one_mul]
  have hV : V.card=(row E v M).card := by
    simp only [V,Finset.card_product,Finset.card_singleton,Nat.one_mul]
  rw [hp,hU,hV] at hc
  exact hc

theorem two_cols_capacity (E : Finset Edge) (L M : Finset ℤ) (u v : ℤ)
    (hu : u ∈ M) (hv : v ∈ M) (hne : u ≠ v)
    (hsub : E ⊆ L ×ˢ M) :
    E.card ≤ L.card*(M.card-2)+(col E u L).card+(col E v L).card := by
  classical
  let P := L ×ˢ (M.erase u).erase v
  let U := col E u L ×ˢ ({u} : Finset ℤ)
  let V := col E v L ×ˢ ({v} : Finset ℤ)
  have hv' : v ∈ M.erase u := Finset.mem_erase.mpr ⟨Ne.symm hne,hv⟩
  have hcov : E ⊆ P ∪ U ∪ V := by
    rintro ⟨t,x⟩ he
    obtain ⟨ht,hx⟩ := Finset.mem_product.mp (hsub he)
    by_cases hxu : x=u
    · subst x
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨mem_col.mpr ⟨ht,he⟩,by simp⟩))
    · by_cases hxv : x=v
      · subst x
        exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨mem_col.mpr ⟨ht,he⟩,by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨ht,Finset.mem_erase.mpr
            ⟨hxv,Finset.mem_erase.mpr ⟨hxu,hx⟩⟩⟩))
  have hc := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hp : P.card=L.card*(M.card-2) := by
    simp only [P,Finset.card_product,Finset.card_erase_of_mem hv',Finset.card_erase_of_mem hu]
    congr 1
  have hU : U.card=(col E u L).card := by
    simp only [U,Finset.card_product,Finset.card_singleton,Nat.mul_one]
  have hV : V.card=(col E v L).card := by
    simp only [V,Finset.card_product,Finset.card_singleton,Nat.mul_one]
  rw [hp,hU,hV] at hc
  exact hc

/-- The balanced 3/5/3 profile is also impossible. Near-saturation,
not merely full rectangles, forces the two crossed reflected gaps. -/
theorem balanced_twelve_impossible {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F)
    (hL : L.card=3) (hM : M.card=5) (hR : R.card=3)
    (hE : E.card=12) (hF : F.card=12) : False := by
  classical
  have Ln : L.Nonempty := Finset.card_pos.mp (by omega)
  have Mn : M.Nonempty := Finset.card_pos.mp (by omega)
  have Rn : R.Nonempty := Finset.card_pos.mp (by omega)
  let ell := L.min' Ln
  let rho := R.max' Rn
  let a := M.min' Mn
  let e := M.max' Mn
  have hell : ell ∈ L := Finset.min'_mem _ _
  have hrho : rho ∈ R := Finset.max'_mem _ _
  have ha : a ∈ M := Finset.min'_mem _ _
  have he : e ∈ M := Finset.max'_mem _ _
  have hl : ∀ w ∈ L, ell ≤ w := fun w hw => Finset.min'_le _ _ hw
  have hr : ∀ z ∈ R, z ≤ rho := fun z hz => Finset.le_max' _ _ hz
  have hmin : ∀ t ∈ M, a ≤ t := fun t ht => Finset.min'_le _ _ ht
  have hmax : ∀ t ∈ M, t ≤ e := fun t ht => Finset.le_max' _ _ ht
  have hae : a ≠ e := by
    intro heq
    have hc : M.card ≤ 1 := Finset.card_le_one.mpr (by
      intro x hx y hy
      have hx₁ := hmin x hx
      have hx₂ := hmax x hx
      have hy₁ := hmin y hy
      have hy₂ := hmax y hy
      omega)
    omega
  have hd2 : (row F a R).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hxF := (mem_row.mp hx).2
    have hyF := (mem_row.mp hy).2
    have hxL := (low_predecessor h a hmin hxF).1
    have hyL := (low_predecessor h a hmin hyF).1
    have hn : 2*a-x ≠ 2*a-y := by omega
    have hxc := low_row_card h a x hmin hxF
    have hyc := low_row_card h a y hmin hyF
    have hc := two_rows_capacity E L M (2*a-x) (2*a-y) hxL hyL hn h.left_sub
    rw [hE,hL,hM] at hc
    omega
  have hd1 : (col E e L).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hxE := (mem_col.mp hx).2
    have hyE := (mem_col.mp hy).2
    have hxR := (high_successor h e hmax hxE).1
    have hyR := (high_successor h e hmax hyE).1
    have hn : 2*e-x ≠ 2*e-y := by omega
    have hxc := high_col_card h e x hmax hxE
    have hyc := high_col_card h e y hmax hyE
    have hc := two_cols_capacity F M R (2*e-x) (2*e-y) hxR hyR hn h.right_sub
    rw [hF,hM,hR] at hc
    omega
  have hstripE := strip_capacity E L M ell e hell he h.left_sub
  have hstripF := strip_capacity F M R a rho ha hrho h.right_sub
  have hmid := midpoint_strips h ell rho hell hrho hl hr
  have hcapE := hstripE.1
  have hcapF := hstripF.1
  rw [hE,hL,hM] at hcapE
  rw [hF,hM,hR] at hcapF
  have hA : (row E ell M).card=3 := by omega
  have hB : (col F rho M).card=3 := by omega
  have hD1 : (col E e L).card=1 := by omega
  have hD2 : (row F a R).card=1 := by omega
  obtain ⟨hEoff,hnEcorner⟩ := hstripE.2 (by rw [hE,hL,hM,hA,hD1])
  obtain ⟨hFoff,_⟩ := hstripF.2 (by rw [hF,hM,hR,hD2,hB])
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (row F a R).card by omega)
  have hzF := (mem_row.mp hz).2
  obtain ⟨w0L,_⟩ := low_predecessor h a hmin hzF
  have hw0 : 2*a-z=ell := by
    by_contra hne
    have hsub : M.erase e ⊆ row E (2*a-z) M := by
      intro t ht
      exact mem_row.mpr ⟨Finset.mem_of_mem_erase ht,hEoff
        (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hne,w0L⟩,ht⟩)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem he,hM] at hc
    have := low_row_card h a z hmin hzF
    omega
  have hzmin : ∀ y ∈ R, z ≤ y := by
    have hs := low_row_image h a z hmin hzF
    rw [hw0] at hs
    have hi : Function.Injective (fun t : ℤ => 2*t-ell) := by
      intro i j hij
      change 2*i-ell=2*j-ell at hij
      omega
    have hc := Finset.card_image_of_injective (row E ell M) hi
    have hfull : (row E ell M).image (fun t => 2*t-ell)=R :=
      Finset.eq_of_subset_of_card_le hs (by omega)
    intro y hy
    rw [← hfull] at hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    have := hmin t (mem_row.mp ht).1
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (col E e L).card by omega)
  obtain ⟨hwL,hwE⟩ := mem_col.mp hw
  obtain ⟨w1R,_⟩ := high_successor h e hmax hwE
  have hw1 : 2*e-w=rho := by
    by_contra hne
    have hsub : M.erase a ⊆ col F (2*e-w) M := by
      intro t ht
      exact mem_col.mpr ⟨Finset.mem_of_mem_erase ht,hFoff
        (Finset.mem_product.mpr ⟨ht,Finset.mem_erase.mpr ⟨hne,w1R⟩⟩)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha,hM] at hc
    have := high_col_card h e w hmax hwE
    omega
  have hwmax : ∀ y ∈ L, y ≤ w := by
    have hs := high_col_image h e w hmax hwE
    rw [hw1] at hs
    have hi : Function.Injective (fun t : ℤ => 2*t-rho) := by
      intro i j hij
      change 2*i-rho=2*j-rho at hij
      omega
    have hc := Finset.card_image_of_injective (col F rho M) hi
    have hfull : (col F rho M).image (fun t => 2*t-rho)=L :=
      Finset.eq_of_subset_of_card_le hs (by omega)
    intro y hy
    rw [← hfull] at hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    have := hmax t (mem_col.mp ht).1
    omega
  have hwn : w ≠ ell := by
    intro heq
    exact hnEcorner (heq ▸ hwE)
  have hw' : w ∈ L.erase ell := Finset.mem_erase.mpr ⟨hwn,hwL⟩
  have hother : ((L.erase ell).erase w).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hw',Finset.card_erase_of_mem hell,hL]
    decide)
  obtain ⟨v,hv⟩ := hother
  obtain ⟨hvw,hv'⟩ := Finset.mem_erase.mp hv
  obtain ⟨hvn,hvL⟩ := Finset.mem_erase.mp hv'
  have hvlt : v<w := lt_of_le_of_ne (hwmax v hvL) hvw
  have ha' : a ∈ M.erase e := Finset.mem_erase.mpr ⟨hae,ha⟩
  have hvE : (v,a) ∈ E := hEoff (Finset.mem_product.mpr ⟨hv',ha'⟩)
  have hwEa : (w,a) ∈ E := hEoff (Finset.mem_product.mpr ⟨hw',ha'⟩)
  have succM (u : ℤ) (hu : u ∈ L) (hun : u ≠ ell) (hed : (u,a) ∈ E) :
      2*a-u ∈ M := by
    have hs := h.succ u a hed
    have hlt := h.LM u hu a ha
    have hul := hl u hu
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_union.mp hs with hs | hs
      · have := h.LM _ hs a ha
        omega
      · exact hs
    · have := hzmin _ hs
      omega
  have hvM := succM v hvL hvn hvE
  have hwM := succM w hwL hwn hwEa
  have hww : 2*a-w ≠ e := by
    have := hmax _ hvM
    omega
  have hcross₁ : (v,2*a-w) ∈ E := hEoff (Finset.mem_product.mpr ⟨hv',Finset.mem_erase.mpr ⟨hww,hwM⟩⟩)
  have hcross₂ : (w,2*a-v) ∈ E := by
    by_cases heq : 2*a-v=e
    · rw [heq]
      exact hwE
    · exact hEoff (Finset.mem_product.mpr ⟨hw',Finset.mem_erase.mpr ⟨heq,hvM⟩⟩)
  exact crossed_reflections E a v w hvw h.gap_left hcross₁ hcross₂

#print axioms two_rows_capacity
#print axioms two_cols_capacity
#print axioms balanced_twelve_impossible

end Erdos650Twelve


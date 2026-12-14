import PacketClosure
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Combinatorics.Hall.Finite

/-! From an arbitrary Hall deficit to an unrefuted ordered family.
The exceptional label N is deleted only when N divides k. -/
set_option autoImplicit false
namespace PacketRanks
open WindowBudget Finset

variable {n L H : ℕ} {k N : ℤ} {D A : Marks} {strict : Bool}

private lemma boundary (x : ℕ → ℤ) (inc : ∀ i j, i < j → j < n → x i < x j)
    (p : ℤ) {a b : ℕ} (ha : a < n) (hb : b < n) (u : x a ≤ p) (v : p < x b) :
    ∃ i, 0 < i ∧ i < n ∧ x (i-1) ≤ p ∧ p < x i ∧
      (∀ j, j < n → x j ≤ p → j < i) ∧
      ((∃ j, j < n ∧ x j = p) → x (i-1) = p) := by
  classical
  have existsAbove : ∃ i, i < n ∧ p < x i := ⟨b,hb,v⟩
  let i := Nat.find existsAbove
  have hi : i < n ∧ p < x i := Nat.find_spec existsAbove
  have before (j : ℕ) (hj : j < n) (e : x j ≤ p) : j < i := by
    rcases lt_trichotomy j i with h|h|h
    · exact h
    · subst j; omega
    · have := inc _ _ h hj
      omega
  have := before a ha u
  have low : x (i-1) ≤ p := by
    by_contra! t
    exact Nat.find_min existsAbove (show i-1 < i by omega) ⟨by omega,t⟩
  refine ⟨i,by omega,hi.1,low,hi.2,before,?_⟩
  rintro ⟨j,hj,e⟩
  have := before j hj e.le
  by_cases q : j=i-1
  · exact q ▸ e
  have := inc j (i-1) (by omega) (by omega)
  omega

theorem rankWindow (d : Data k N D A) (pos : D.Nonempty)
    (inside : A ⊆ Ioo k (k+3*N)) (size : A.card = n)
    (small : n ≤ 15) (many : n ≤ D.card)
    (omitN : strict = true → N ∉ D)
    (anchor : strict = true → k+N ∈ A ∧ k+2*N ∈ A) :
    ∃ x L H, Ranked k D A x n L H strict := by
  let x : ℕ → ℤ := fun i => if h : i < n then A.orderEmbOfFin size ⟨i,h⟩ - k else N
  have xn : x n = N := by simp [x]
  have rank (z : ℤ) (hz : z ∈ A) : ∃ i, i < n ∧ x i = z-k := by
    have m : z ∈ Set.range (A.orderEmbOfFin size) := by
      rw [range_orderEmbOfFin]
      exact hz
    obtain ⟨i,rfl⟩ := m
    exact ⟨i.val,i.isLt,by simp [x,i.isLt]⟩
  have inc (i j : ℕ) (ij : i < j) (jr : j < n) : x i < x j := by
    have ir := ij.trans jr
    simp only [x,dif_pos ir,dif_pos jr]
    exact sub_lt_sub_right ((A.orderEmbOfFin size).strictMono
      (show (⟨i,ir⟩ : Fin n) < ⟨j,jr⟩ from ij)) k
  have bounds (i : ℕ) (hi : i < n) : 0 < x i ∧ x i < 3*N := by
    have := mem_Ioo.mp (inside (A.orderEmbOfFin_mem size ⟨i,hi⟩))
    simp only [x,dif_pos hi]
    omega
  obtain ⟨a,ha⟩ := pos
  have := d.bounds a ha
  obtain ⟨l,m⟩ := mem_product.mp (d.cuts.1.1.inside (mem_image_of_mem (edge (k+N)) ha))
  have r := (mem_product.mp (d.cuts.2.1.inside (mem_image_of_mem (edge (k+2*N)) ha))).2
  obtain ⟨lp,_,ll⟩ := mem_filter.mp l
  obtain ⟨mp,ml,mh⟩ := mem_filter.mp m
  obtain ⟨rp,rh,_⟩ := mem_filter.mp r
  obtain ⟨i,ir,ix⟩ := rank _ lp
  obtain ⟨j,jr,jx⟩ := rank _ mp
  obtain ⟨z,zr,zx⟩ := rank _ rp
  obtain ⟨L,pl,Ln,lo,hi,_,al⟩ := boundary x inc N ir jr (by omega) (by omega)
  obtain ⟨H,_,Hn,lo',hi',bt,ah⟩ := boundary x inc (2*N) jr zr (by omega) (by omega)
  have jh := bt j jr (by omega)
  have lh : L < H := by
    by_contra! e
    by_cases q : j = L-1
    · rw [q] at jx; omega
    have := inc j (L-1) (by omega) (by omega)
    omega
  refine ⟨x,L,H,⟨⟨pl,lh,Hn⟩,inc,?_,?_,?_⟩,xn.symm ▸ d,by omega,by omega,rank,?_⟩
  · have := bounds 0 (by omega)
    have := bounds (n-1) (by omega)
    omega
  · omega
  · intro e
    obtain ⟨u,ur,ux⟩ := rank _ (anchor e).1
    obtain ⟨v,vr,vx⟩ := rank _ (anchor e).2
    rw [xn]
    exact ⟨al ⟨u,ur,by omega⟩,ah ⟨v,vr,by omega⟩⟩
  · rw [xn]
    exact omitN

/-- Rank-only obligations. The fourteen-label replay only tests the cutoff 13. -/
def CoverageThrough (cap : ℕ) : Prop :=
  ∀ n L H : ℕ, n ≤ cap → 0 < L → L < H → H < n →
    ∀ (strict : Bool) (S : Family), Search n L H strict (if strict then n else n+1) S →
      Clash n S

abbrev Coverage := CoverageThrough 13
abbrev Coverage16 := CoverageThrough 15

def Multiples (k N a : ℤ) : Marks := (Ioo k (k+3*N)).filter (fun z => a ∣ z)

/-- Any deficit contains one with exactly one more label than marks,
allowing the ambient marked set to retain unused multiples. -/
theorem deficitThrough {cap : ℕ} (hc : cap ≤ 15) (size : D.card ≤ cap+1) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N)
    (bad : (D.biUnion (Multiples k N)).card < D.card) :
    ∃ n L H, n ≤ cap ∧ 0 < L ∧ L < H ∧ H < n ∧
      ∃ (s : Bool) (S : Family), Search n L H s (if s then n else n+1) S ∧ ¬ Clash n S := by
  let A := D.biUnion (Multiples k N)
  let n := A.card
  change n < D.card at bad
  have small : n ≤ cap := by omega
  have inside : A ⊆ Ioo k (k+3*N) := by
    intro z hz
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp ha).1
  obtain ⟨B,sub,sizeB⟩ := exists_subset_card_eq (show n+1 ≤ D.card by omega)
  have covers (a : ℤ) (ha : a ∈ B) (z : ℤ) (dvd : a ∣ z)
      (lo : k < z) (hi : z < k+3*N) : z ∈ A :=
    mem_biUnion.mpr ⟨a,sub ha,mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,dvd⟩⟩
  suffices aux : ∃ (s : Bool) (E : Marks), Data k N E A ∧ E.Nonempty ∧
      E.card = (if s then n else n+1) ∧ (s = true → N ∉ E) ∧
      (s = true → k+N ∈ A ∧ k+2*N ∈ A) by
    obtain ⟨s,E,d,p,sz,remN,anc⟩ := aux
    obtain ⟨x,L,H,r⟩ := rankWindow d p inside rfl (small.trans hc) (by change n ≤ _; split_ifs at sz <;> omega) remN anc
    obtain ⟨S,t,u⟩ := r.escape
    rw [sz] at t
    exact ⟨n,L,H,small,r.frame.sizes.1,r.frame.sizes.2.1,r.frame.sizes.2.2,s,S,t,u⟩
  by_cases exc : N ∈ B ∧ N ∣ k
  · have np := (bound N (sub exc.1)).1
    have an : k+N ∈ A ∧ k+2*N ∈ A :=
      ⟨covers _ exc.1 _ (Int.dvd_add exc.2 (dvd_refl N)) (by omega) (by omega),
       covers _ exc.1 _ (Int.dvd_add exc.2 (Int.dvd_mul_left _ _)) (by omega) (by omega)⟩
    have pos : 0 < n := card_pos.mpr ⟨_,an.1⟩
    have sz : (B.erase N).card = n := by rw [card_erase_of_mem exc.1,sizeB]; omega
    refine ⟨true,B.erase N,⟨?_,?_,?_⟩,card_pos.mp (sz.symm ▸ pos),sz,fun _ => notMem_erase _ _,fun _ => an⟩
    · exact fun a ha => bound a (sub (mem_of_mem_erase ha))
    · exact fun h => (notMem_erase _ _ h).elim
    · exact fun a ha => covers a (mem_of_mem_erase ha)
  · exact ⟨false,B,⟨fun a ha => bound a (sub ha),fun h e => exc ⟨h,e⟩,covers⟩,
      card_pos.mp (by omega),sizeB,by simp,by simp⟩

theorem matchingThrough {cap : ℕ} (hc : cap ≤ 15) (h : CoverageThrough cap) (k N : ℤ) (D : Marks)
    (size : D.card ≤ cap+1) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N) :
    ∃ f : D → ℤ, Function.Injective f ∧
      ∀ a : D, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a := by
  let t : D → Marks := fun a => Multiples k N a.val
  have hall (U : Finset D) : U.card ≤ (U.biUnion t).card := by
    let B := U.image Subtype.val
    have sub : B ⊆ D := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact b.property
    have eq : B.biUnion (Multiples k N) = U.biUnion t := by
      ext z
      simp [B,t]
    have card : B.card = U.card := card_image_of_injective _ Subtype.val_injective
    by_contra! w
    rw [←eq,←card] at w
    obtain ⟨n,L,H,hn,lp,lh,hr,s,S,r,c⟩ :=
      deficitThrough hc ((card_le_card sub).trans size) (fun a ha => bound a (sub ha)) w
    exact c (h n L H hn lp lh hr s S r)
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨f,inj,fun a => ?_⟩
  obtain ⟨v,d⟩ := mem_filter.mp (hf a)
  exact ⟨(mem_Ioo.mp v).1,(mem_Ioo.mp v).2,d⟩

theorem deficit (size : D.card ≤ 14) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N)
    (bad : (D.biUnion (Multiples k N)).card < D.card) :
    ∃ n L H, n ≤ 13 ∧ 0 < L ∧ L < H ∧ H < n ∧
      ∃ (s : Bool) (S : Family), Search n L H s (if s then n else n+1) S ∧ ¬ Clash n S := by
  exact deficitThrough (cap:=13) (by decide) size bound bad

theorem matching_of_coverage (h : Coverage) (k N : ℤ) (D : Marks)
    (size : D.card ≤ 14) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N) :
    ∃ f : D → ℤ, Function.Injective f ∧
      ∀ a : D, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a := by
  exact matchingThrough (by decide) h k N D size bound

theorem matching_sixteen (h : Coverage16) (k N : ℤ) (D : Marks)
    (size : D.card ≤ 16) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N) :
    ∃ f : D → ℤ, Function.Injective f ∧
      ∀ a : D, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a := by
  exact matchingThrough (by decide) h k N D size bound

/-- A label below 3N/10 cannot belong to any Hall-deficient subfamily
of size at most sixteen. The deleted N is always above this cutoff. -/
theorem deficit_large (size : D.card ≤ 16) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N)
    (bad : (D.biUnion (Multiples k N)).card < D.card) :
    ∀ a ∈ D, 3*N ≤ 10*a := by
  let A := D.biUnion (Multiples k N)
  change A.card < D.card at bad
  have d : Data k N (D.erase N) A := by
    refine ⟨fun a ha => bound a (mem_of_mem_erase ha),fun h => (notMem_erase _ _ h).elim,?_⟩
    intro a ha z dvd lo hi
    exact mem_biUnion.mpr ⟨a,mem_of_mem_erase ha,mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,dvd⟩⟩
  have many : A.card ≤ (D.erase N).card := by
    by_cases e : N ∈ D
    · rw [card_erase_of_mem e]; omega
    · rw [erase_eq_of_notMem e]; omega
  intro a ha
  by_cases e : a=N
  · have := (bound a ha).1
    omega
  exact d.step_lower (mem_erase.mpr ⟨e,ha⟩) (by omega) many

def CanMatch (k N : ℤ) (D : Marks) :=
  ∃ f : D → ℤ, Function.Injective f ∧
    ∀ a : D, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a

/-- Exact deletion at the same origin and scale. A new matching may
reassign the large labels when the small labels are restored. -/
theorem strip_small (k N : ℤ) (D : Marks) (size : D.card ≤ 16)
    (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N) :
    CanMatch k N D ↔ CanMatch k N (D.filter fun a => 3*N ≤ 10*a) := by
  let G := D.filter fun a => 3*N ≤ 10*a
  constructor
  · rintro ⟨f,inj,hf⟩
    let e : G → D := fun a => ⟨a.val,(mem_filter.mp a.property).1⟩
    exact ⟨fun a => f (e a),fun _ _ t => Subtype.ext (congrArg (fun z : D => z.val) (inj t)),
      fun a => hf (e a)⟩
  · intro h
    change CanMatch k N G at h
    obtain ⟨g,inj,hg⟩ := h
    let t : D → Marks := fun a => Multiples k N a.val
    have hall (U : Finset D) : U.card ≤ (U.biUnion t).card := by
      let B := U.image Subtype.val
      have sub : B ⊆ D := by
        intro a ha
        obtain ⟨b,_,rfl⟩ := mem_image.mp ha
        exact b.property
      have eq : B.biUnion (Multiples k N) = U.biUnion t := by
        ext z
        simp [B,t]
      have card : B.card = U.card := card_image_of_injective _ Subtype.val_injective
      by_contra! w
      rw [←eq,←card] at w
      have large := deficit_large ((card_le_card sub).trans size)
        (fun a ha => bound a (sub ha)) w
      let e : B → G := fun a => ⟨a.val,mem_filter.mpr ⟨sub a.property,large _ a.property⟩⟩
      have le : B.card ≤ (B.biUnion (Multiples k N)).card := by
        have hcard : B.attach.card = B.card := by simp
        rw [← hcard]
        apply card_le_card_of_injOn (fun a => g (e a))
        · intro a _
          obtain ⟨lo,hi,dvd⟩ := hg (e a)
          exact mem_biUnion.mpr ⟨a.val,a.property,mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,dvd⟩⟩
        · intro a _ b _ t'
          exact Subtype.ext (congrArg (fun z : G => z.val) (inj t'))
      exact (not_lt_of_ge le) w
    obtain ⟨f,fi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
    refine ⟨f,fi,fun a => ?_⟩
    obtain ⟨v,d⟩ := mem_filter.mp (hf a)
    exact ⟨(mem_Ioo.mp v).1,(mem_Ioo.mp v).2,d⟩

/-- No profile needs enumeration unless both cut grids can hold the labels. -/
def Room (n L H : ℕ) (s : Bool) : Prop :=
  let q := if s then n else n+1
  q ≤ L * (H-L-(if s then 1 else 0)) ∧ q ≤ (H-L)*(n-H)

theorem Search.room {s : Bool} {S : Family}
    (p : Search n L H s (if s then n else n+1) S) : Room n L H s := by
  have left : S.card ≤ ((range L) ×ˢ (range (H-L-(if s then 1 else 0)))).card := by
    apply card_le_card_of_injOn (fun b : Block => (b.i,b.u-L))
    · intro b hb
      obtain ⟨il,lu,uv,vh,_,_,st,_⟩ := p.shape b hb
      refine mem_product.mpr ⟨mem_range.mpr il,mem_range.mpr ?_⟩
      change b.u-L < H-L-(if s then 1 else 0)
      split
      · next es => have := st es; omega
      · omega
    · intro b hb d hd eq
      have lu := (p.shape b hb).2.1
      have ld := (p.shape d hd).2.1
      change (b.i,b.u-L) = (d.i,d.u-L) at eq
      obtain ⟨i,u⟩ := Prod.mk.inj eq
      exact p.uniqueL b hb d hd i (by omega)
  have right : S.card ≤ ((range (H-L)) ×ˢ (range (n-H))).card := by
    apply card_le_card_of_injOn (fun b : Block => (b.v-L,b.j-H))
    · intro b hb
      obtain ⟨_,lu,uv,vh,hj,jn,_⟩ := p.shape b hb
      exact mem_product.mpr ⟨mem_range.mpr (show b.v-L < H-L by omega),
        mem_range.mpr (show b.j-H < n-H by omega)⟩
    · intro b hb d hd eq
      obtain ⟨_,lu,uv,_,hj,_⟩ := p.shape b hb
      obtain ⟨_,lu',uv',_,hj',_⟩ := p.shape d hd
      change (b.v-L,b.j-H) = (d.v-L,d.j-H) at eq
      obtain ⟨v,j⟩ := Prod.mk.inj eq
      exact p.uniqueR b hb d hd (by omega) (by omega)
  rw [p.count,card_product,card_range,card_range] at left right
  exact ⟨left,right⟩

theorem coverage_room (h : ∀ n L H : ℕ, n ≤ 15 → 0 < L → L < H → H < n →
    ∀ (s : Bool) (S : Family), Room n L H s →
      Search n L H s (if s then n else n+1) S → Clash n S) : Coverage16 :=
  fun n L H hn l m r s S p => h n L H hn l m r s S p.room p

end PacketRanks
#print axioms PacketRanks.Search.room
#print axioms PacketRanks.coverage_room
#print axioms PacketRanks.deficit_large
#print axioms PacketRanks.strip_small
#print axioms PacketRanks.deficitThrough
#print axioms PacketRanks.matchingThrough
#print axioms PacketRanks.matching_sixteen
#print axioms PacketRanks.rankWindow
#print axioms PacketRanks.deficit
#print axioms PacketRanks.matching_of_coverage

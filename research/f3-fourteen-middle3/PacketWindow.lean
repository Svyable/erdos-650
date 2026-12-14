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

/-- A comparison table for directed differences. All slots that matter
are below n. Ties are two weak comparisons. -/
def Table (n : ℕ) (S : Family) (r : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ i < n, ∀ j < n, ∀ a < n, ∀ b < n, r i j a b ∨ r a b i j) ∧
  (∀ i < n, ∀ j < n, ∀ a < n, ∀ b < n, ∀ c < n, ∀ d < n,
    r i j a b → r a b c d → r i j c d) ∧
  (∀ i < n, ∀ j < n, ∀ a < n, ∀ b < n, r i j a b ↔ r i a j b) ∧
  (∀ i < n, ∀ j < n, ∀ a < n, ∀ b < n, ∀ c < n, ∀ d < n,
    r i j a b → r j c b d → r i c a d ∧ (r a d i c → r a b i j ∧ r b d j c)) ∧
  (∀ i < n, ∀ j < n, ∀ a < n, r a i a j ↔ i ≤ j) ∧
  (∀ i t j, Extended S i t j → r i t t j ∧ r t j i t) ∧
  (∀ b ∈ S, ∀ c ∈ S, r b.i b.u c.i c.u → r c.i c.u b.i b.u → b=c) ∧
  (∀ b ∈ S, Long b → ∃ w < b.i, ∃ z < n, b.j < z ∧
    r w b.i b.i b.u ∧ r b.i b.u w b.i ∧ r b.v b.j b.j z ∧ r b.j z b.v b.j)

theorem Model.table {x : ℕ → ℤ} {S : Family} (h : Model x n L H strict S) :
    Table n S (fun i j a b => x j - x i ≤ x b - x a) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intros;omega
  · intros;omega
  · intros;omega
  · intros;omega
  · intro i hi j hj a _
    constructor
    · intro u
      by_contra! g
      have := h.frame.increasing j i g hi
      omega
    · intro v
      have := h.frame.le v hj
      omega
  · intro i t j p
    have := h.ap p
    omega
  · intro b hb c hc e f
    exact h.unique b hb c hc (by omega)
  intro b hb g
  obtain ⟨a,q⟩ := h.blocks b hb
  obtain ⟨w,z,wi,jz,zn,l,r⟩ := q.extra g
  obtain ⟨u,_,_,v⟩ := q.ap
  exact ⟨w,wi,z,zn,jz,by omega,by omega,by omega,by omega⟩

/-- A footprint contains all ranks reached by the label. An interior
step cannot be skipped, even if no cut records that step. -/
def Footprints (n : ℕ) (S : Family) (r : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ b ∈ S, ∃ P : Finset ℕ, P ⊆ range n ∧ P.card ≤ 9 ∧ b.i ∈ P ∧
    (∀ i ∈ P, ∀ j ∈ P, i < j → r b.i b.u i j) ∧
    (∀ i ∈ P, ∀ j < n, r b.i b.u i j → ∃ t ∈ P, i < t ∧ t ≤ j ∧
        r i t b.i b.u ∧ r b.i b.u i t) ∧
    (∀ i ∈ P, ∀ j < n, r b.i b.u j i → ∃ t ∈ P, j ≤ t ∧ t < i ∧
        r t i b.i b.u ∧ r b.i b.u t i)

theorem Ranked.footprints {x : ℕ → ℤ} {S : Family} (h : Ranked k D A x n L H strict)
    (o : ∀ b ∈ S, ∃ a ∈ D, Realizes x n L H strict a b ∧ a ∣ x b.i + k) :
    Footprints n S (fun i j a b => x j - x i ≤ x b - x a) := by
  intro b hb
  obtain ⟨a,ha,u,dv⟩ := o b hb
  have step := u.ap.1
  have pos := u.step.1
  have f := h.frame
  have ends := f.ends
  have sizes := f.sizes
  have bounds (i : ℕ) (hi : i < n) : 0 < x i ∧ x i < 3*x n := by
    have := f.le (Nat.zero_le i) hi
    have := f.le (show i ≤ n-1 by omega) (by omega)
    omega
  let P := (range n).filter fun i => a ∣ x i + k
  have sub : P ⊆ range n := filter_subset _ _
  have small (i : ℕ) (hi : i ∈ P) := mem_range.mp (sub hi)
  have cap : P.card ≤ 9 := by
    let g := fun i : ℕ => x i + k
    have inj : Set.InjOn g ↑P := by
      intro i hi j hj eq
      unfold g at eq
      exact f.inject (small i hi) (small j hj) (by omega)
    have inc : P.image g ⊆ part a A := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have p : a ∣ g i := (mem_filter.mp hi).2
      have := bounds i (small i hi)
      exact mem_filter.mpr ⟨h.data.covers a ha _ p (by unfold g;omega) (by unfold g;omega),p⟩
    rw [← card_image_of_injOn inj]
    exact (card_le_card inc).trans (h.data.markCap ha h.marks h.labels)
  have reach (y : ℤ) (d : a ∣ y) (l : k < y) (r : y < k+3*x n) :
      ∃ t ∈ P, x t = y-k := by
    obtain ⟨t,tr,tx⟩ := h.rank y (h.data.covers a ha y d l r)
    exact ⟨t,mem_filter.mpr ⟨mem_range.mpr tr,by rw [tx,Int.sub_add_cancel];exact d⟩,tx⟩
  have bi : b.i < n := u.shape.1.trans (sizes.2.1.trans sizes.2.2)
  refine ⟨P,sub,cap,mem_filter.mpr ⟨mem_range.mpr bi,dv⟩,?_,?_,?_⟩
  · intro i hi j hj ij
    have lt := f.increasing i j ij (small j hj)
    have d : a ∣ (x j+k)-(x i+k) := Int.dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2
    have := Int.le_of_dvd (by omega : 0 < (x j+k)-(x i+k)) d
    omega
  · intro i hi j hj large
    have := bounds i (small i hi)
    have := bounds j hj
    obtain ⟨t,ht,tx⟩ := reach (x i+k+a) (Int.dvd_add (mem_filter.mp hi).2 (dvd_refl a))
      (by omega) (by omega)
    have le : t ≤ j := by
      by_contra! bad
      have := f.increasing j t bad (small t ht)
      omega
    exact ⟨t,ht,f.reflect (small i hi) (by omega),le,by omega,by omega⟩
  intro i hi j hj large
  have := bounds i (small i hi)
  have := bounds j hj
  obtain ⟨t,ht,tx⟩ := reach (x i+k-a) (Int.dvd_sub (mem_filter.mp hi).2 (dvd_refl a))
    (by omega) (by omega)
  have le : j ≤ t := by
    by_contra! bad
    have := f.increasing t j bad hj
    omega
  exact ⟨t,ht,le,f.reflect (small t ht) (by omega),by omega,by omega⟩

/-- A bounded, rank-only covering problem for all Hall sizes up to sixteen. -/
def Coverage : Prop :=
  ∀ n L H : ℕ, n ≤ 15 → 0 < L → L < H → H < n →
    ∀ (strict : Bool) (S : Family), Search n L H strict (if strict then n else n+1) S →
      Candidate n L H strict S → (∃ r, Table n S r ∧ Footprints n S r) → Clash n S

def Multiples (k N a : ℤ) : Marks := (Ioo k (k+3*N)).filter (fun z => a ∣ z)

/-- Any deficit contains one with exactly one more label than marks,
allowing the ambient marked set to retain unused multiples. -/
theorem deficit (size : D.card ≤ 16) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N)
    (bad : (D.biUnion (Multiples k N)).card < D.card) :
    ∃ n L H, n ≤ 15 ∧ 0 < L ∧ L < H ∧ H < n ∧
      ∃ (s : Bool) (S : Family), Search n L H s (if s then n else n+1) S ∧ Candidate n L H s S ∧ (∃ r, Table n S r ∧ Footprints n S r) ∧ ¬ Clash n S := by
  let A := D.biUnion (Multiples k N)
  let n := A.card
  change n < D.card at bad
  have small : n ≤ 15 := by omega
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
    obtain ⟨x,L,H,r⟩ := rankWindow d p inside rfl small (by change n ≤ _; split_ifs at sz <;> omega) remN anc
    obtain ⟨S,t,u,o⟩ := r.withOrigins
    rw [sz] at t
    have c := u.candidate
    have search : Search n L H s (if s then n else n+1) S :=
      ⟨t,c.uniqueL,c.uniqueR,c.shape,fun _ _ _ _ _ _ a b =>
        (c.order _ _ _ (.inl a) _ _ _ (.inl b)).1⟩
    exact ⟨n,L,H,small,r.frame.sizes.1,r.frame.sizes.2.1,r.frame.sizes.2.2,s,S,search,c,⟨_,u.table,r.footprints o⟩,u.noClash⟩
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

theorem matching_of_coverage (h : Coverage) (k N : ℤ) (D : Marks)
    (size : D.card ≤ 16) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N) :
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
    obtain ⟨n,L,H,hn,lp,lh,hr,s,S,r,ca,tbl,c⟩ :=
      deficit ((card_le_card sub).trans size) (fun a ha => bound a (sub ha)) w
    exact c (h n L H hn lp lh hr s S r ca tbl)
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨f,inj,fun a => ?_⟩
  obtain ⟨v,d⟩ := mem_filter.mp (hf a)
  exact ⟨(mem_Ioo.mp v).1,(mem_Ioo.mp v).2,d⟩

end PacketRanks
#print axioms PacketRanks.rankWindow
#print axioms PacketRanks.deficit
#print axioms PacketRanks.matching_of_coverage
#print axioms PacketRanks.Model.table
#print axioms PacketRanks.Ranked.footprints

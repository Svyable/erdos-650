import SixteenApex
import PacketWindow

/-! Model-form coverage at any size bound feeds the exact value of f3.
`Covers M` is what `KernelCoverage.kernel_coverage` proves for `NMAX = M`:
no model of a full-size search exists on any Hall profile with at most `M`
marks. From it, every marked set of at most `M+1` labels has a matching,
so `f3 m = m` for `m ≤ M+1`. -/
set_option autoImplicit false
namespace KernelBridge
open PacketSixteen WindowBudget Finset Erdos650Three

def Covers (M : ℕ) : Prop :=
  ∀ n L H : ℕ, n ≤ M → 0 < L → L < H → H < n → ∀ (s : Bool) (x : ℕ → ℤ) (S : Family),
    Model x n L H s S → Search n L H s (if s then n else n + 1) S → False

/-- Coverage of actual ranked windows permits reflection before rows are chosen. -/
def RankedCovers (M : ℕ) : Prop :=
  ∀ n L H : ℕ, n ≤ M → ∀ (s : Bool) (k : ℤ) (D A : Marks) (x : ℕ → ℤ),
    Ranked k D A x n L H s → D.card = (if s then n else n+1) → False

variable {k N : ℤ} {D : Marks}

theorem deficit_ranked (M : ℕ) (hM : M ≤ 15) (size : D.card ≤ M+1)
    (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N)
    (bad : (D.biUnion (Multiples k N)).card < D.card) :
    ∃ n L H, n ≤ M ∧ ∃ (s : Bool) (E A : Marks) (x : ℕ → ℤ),
      Ranked k E A x n L H s ∧ E.card = (if s then n else n+1) := by
  let A := D.biUnion (Multiples k N)
  let n := A.card
  change n < D.card at bad
  have smallM : n ≤ M := by omega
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
    exact ⟨n,L,H,smallM,s,E,A,x,r,sz⟩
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

theorem deficit_model (M : ℕ) (hM : M ≤ 15) (size : D.card ≤ M+1) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N)
    (bad : (D.biUnion (Multiples k N)).card < D.card) :
    ∃ n L H, n ≤ M ∧ 0 < L ∧ L < H ∧ H < n ∧
      ∃ (s : Bool) (x : ℕ → ℤ) (S : Family), Model x n L H s S ∧
        Search n L H s (if s then n else n+1) S := by
  obtain ⟨n,L,H,hn,s,E,A,x,r,sz⟩ := deficit_ranked M hM size bound bad
  obtain ⟨S,card,m⟩ := r.model
  rw [sz] at card
  exact ⟨n,L,H,hn,r.frame.sizes.1,r.frame.sizes.2.1,r.frame.sizes.2.2,s,x,S,m,
    ⟨card,m.candidate.uniqueL,m.candidate.uniqueR,m.candidate.shape,fun _ _ _ _ _ _ a b =>
      (m.candidate.order _ _ _ (.inl a) _ _ _ (.inl b)).1⟩⟩

theorem Covers.ranked {M : ℕ} (h : Covers M) : RankedCovers M := by
  intro n L H hn s k D A x r sz
  obtain ⟨S,card,m⟩ := r.model
  rw [sz] at card
  exact h n L H hn r.frame.sizes.1 r.frame.sizes.2.1 r.frame.sizes.2.2 s x S m
    ⟨card,m.candidate.uniqueL,m.candidate.uniqueR,m.candidate.shape,fun _ _ _ _ _ _ a b =>
      (m.candidate.order _ _ _ (.inl a) _ _ _ (.inl b)).1⟩

theorem matching_of_ranked_closes (M : ℕ) (hM : M ≤ 15) (h : RankedCovers M) (k N : ℤ) (D : Marks)
    (size : D.card ≤ M+1) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N) :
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
    obtain ⟨n,L,H,hn,s,E,A,x,r,sz⟩ :=
      deficit_ranked M hM ((card_le_card sub).trans size) (fun a ha => bound a (sub ha)) w
    exact h n L H hn s k E A x r sz
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨f,inj,fun a => ?_⟩
  obtain ⟨v,d⟩ := mem_filter.mp (hf a)
  exact ⟨(mem_Ioo.mp v).1,(mem_Ioo.mp v).2,d⟩

theorem matching_of_closes (M : ℕ) (hM : M ≤ 15) (h : Covers M) (k N : ℤ) (D : Marks)
    (size : D.card ≤ M+1) (bound : ∀ a ∈ D, 0 < a ∧ a ≤ N) :
    ∃ f : D → ℤ, Function.Injective f ∧
      ∀ a : D, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a :=
  matching_of_ranked_closes M hM h.ranked k N D size bound

theorem good_of_ranked_closes (M : ℕ) (hM : M ≤ 15) (cover : RankedCovers M) {m : ℕ} (hm : m ≤ M+1) :
    Good m m := by
  classical
  intro N A hA size x hx
  let D : Finset ℤ := A.image (fun a : ℕ => (a : ℤ))
  have castInj : Function.Injective (fun a : ℕ => (a : ℤ)) := by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    omega
  have ds : D.card = m := (card_image_of_injective _ castInj).trans size
  have bd (a : ℤ) (ha : a ∈ D) : 0 < a ∧ a ≤ (N : ℤ) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨l,r⟩ := mem_Icc.mp (hA hv)
    omega
  let k : ℤ := ⌊x⌋
  have lo : (k : ℝ) ≤ x := Int.floor_le x
  have hi : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have kp : 1 ≤ k := Int.le_floor.mpr (by simpa using hx)
  obtain ⟨f,inj,hf⟩ := matching_of_ranked_closes M hM cover k N D (by omega) bd
  let e : Fin m ≃ D := (Fintype.equivFinOfCardEq (show Fintype.card D = m by rw [Fintype.card_coe,ds])).symm
  have pos (i : Fin m) := (bd _ (e i).property).1
  have fp (i : Fin m) : 0 < f (e i) := by have := (hf (e i)).1; omega
  refine ⟨fun i => (e i).val.toNat,fun i => (f (e i)).toNat,?_,?_,?_,?_,?_⟩
  · intro i j he
    apply e.injective
    apply Subtype.ext
    have := pos i
    have := pos j
    dsimp only at he
    omega
  · intro i j he
    apply e.injective
    apply inj
    have := fp i
    have := fp j
    dsimp only at he
    omega
  · intro i
    obtain ⟨v,hv,eq⟩ := mem_image.mp (e i).property
    change (e i).val.toNat ∈ A
    change (v : ℤ) = (e i).val at eq
    rw [←eq,Int.toNat_natCast]
    exact hv
  · intro i
    have p := fp i
    obtain ⟨l,r,_⟩ := hf (e i)
    have left : (k : ℝ)+1 ≤ ((f (e i)).toNat : ℝ) := by
      exact_mod_cast (show k+1 ≤ ((f (e i)).toNat : ℤ) by omega)
    have right : ((f (e i)).toNat : ℝ) < (k : ℝ)+3*N := by
      exact_mod_cast (show ((f (e i)).toNat : ℤ) < k+3*N by omega)
    exact ⟨hi.trans_le left,right.trans_le (by linarith)⟩
  · intro i
    have p := pos i
    have q := fp i
    have dvd : (((e i).val.toNat : ℕ) : ℤ) ∣ (((f (e i)).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg p.le,Int.toNat_of_nonneg q.le]
      exact (hf (e i)).2.2
    exact_mod_cast dvd

theorem good_of_closes (M : ℕ) (hM : M ≤ 15) (cover : Covers M) {m : ℕ}
    (hm : m ≤ M+1) : Good m m :=
  good_of_ranked_closes M hM cover.ranked hm

theorem exact_of_ranked_closes (M : ℕ) (hM : M ≤ 15) (cover : RankedCovers M) {m : ℕ} (hm : m ≤ M+1) :
    f3 m = m := by
  refine le_antisymm (SixteenApex.f3_le m) ?_
  exact le_csSup (show BddAbove {r : ℕ | Good m r} from
    ⟨m,fun _ hr => SixteenApex.good_le hr⟩) (good_of_ranked_closes M hM cover hm)

theorem exact_of_closes (M : ℕ) (hM : M ≤ 15) (cover : Covers M) {m : ℕ}
    (hm : m ≤ M+1) : f3 m = m :=
  exact_of_ranked_closes M hM cover.ranked hm

/-- Full ranked-window coverage at 15 marks would identify the first failure. -/
theorem first_failure_of_ranked_closes (cover : RankedCovers 15) :
    IsLeast {m : ℕ | f3 m < m} 17 := by
  refine ⟨f3_seventeen_lt,?_⟩
  intro m h
  change f3 m < m at h
  by_contra! low
  exact h.ne (exact_of_ranked_closes 15 le_rfl cover (by omega))

/-- With coverage at 15 marks, the first failure is at 17. -/
theorem first_failure_of_closes (cover : Covers 15) : IsLeast {m : ℕ | f3 m < m} 17 := by
  refine ⟨f3_seventeen_lt,?_⟩
  intro m h
  change f3 m < m at h
  by_contra! low
  exact h.ne (exact_of_closes 15 le_rfl cover (by omega))

end KernelBridge
#print axioms KernelBridge.deficit_model
#print axioms KernelBridge.exact_of_closes
#print axioms KernelBridge.first_failure_of_closes


#print axioms KernelBridge.deficit_ranked
#print axioms KernelBridge.first_failure_of_ranked_closes

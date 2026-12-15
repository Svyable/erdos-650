import LocalCuts

/-! Simultaneous midpoint recovery in a cut, with no bound on its size. -/
set_option autoImplicit false
namespace ThreeEdge
open Finset Erdos650Three
variable {n : ℕ} {N : ℤ} {x : Fin n → ℤ} {E : Edges n} {G : Graph n}

def Recover (x : Fin n → ℤ) (S : Finset (Fin n)) (rank : Fin n → ℤ) : Prop :=
  ∀ i ∈ S, ∃ a b, 2*x i = x a + x b ∧
    (a ∈ S → rank i < rank a) ∧ (b ∈ S → rank i < rank b)

theorem Recover.pack {S : Finset (Fin n)} {rank : Fin n → ℤ}
    (h : Recover x S rank) (p : 0 < N) :
    Pack N x univ (2^S.card * 5^(n-S.card)) := by
  suffices aux : ∀ T : Finset (Fin n), T ⊆ S →
      Pack N x (univ \ T) (5^(n-S.card) * 2^(S.card-T.card)) →
      Pack N x univ (5^(n-S.card) * 2^S.card) by
    rw [Nat.mul_comm]
    apply aux S (Subset.refl _)
    simpa [card_sdiff_of_subset (subset_univ S)] using pack_base (x:=x) p (univ \ S)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro sub code
    rcases T.eq_empty_or_nonempty with rfl|ne
    · simpa using code
    obtain ⟨i,hi,top⟩ := exists_max_image T rank ne
    obtain ⟨a,b,eq,ha,hb⟩ := h i (sub hi)
    have aa : a ∉ T := fun e => (ha (sub e)).not_ge (top a e)
    have bb : b ∉ T := fun e => (hb (sub e)).not_ge (top b e)
    have t := code.mid (mem_sdiff.mpr ⟨mem_univ a,aa⟩)
      (mem_sdiff.mpr ⟨mem_univ b,bb⟩) (fun e => (mem_sdiff.mp e).2 hi) eq
    apply ih (T.erase i) (erase_ssubset hi) ((erase_subset _ _).trans sub)
    have card := card_le_card sub
    have seteq : univ \ T.erase i = insert i (univ \ T) := by
      ext j
      simp only [mem_sdiff,mem_univ,true_and,mem_erase,mem_insert]
      tauto
    rw [seteq,show S.card-(T.erase i).card = S.card-T.card+1 by
      rw [card_erase_of_mem hi]; have := card_pos.mpr ne; omega, pow_succ, ← Nat.mul_assoc,
      Nat.mul_comm _ 2]
    exact t

/-- Ignore the possible terminal edge (N,2N). Its removal costs at most
one edge. Both remaining cut sets have at least n edges. -/
theorem Local.many (w : Local N x E) :
    ∃ S rank, Recover x S rank ∧
      n ≤ (band x 0 N).card * S.card ∧ n ≤ (band x (2*N) (3*N)).card * S.card := by
  classical
  let L := band x 0 N
  let R := band x (2*N) (3*N)
  let C := (cut E x N).filter (fun p => x p.2 < 2*N)
  let U := C.image Prod.snd
  let V := (cut E x (2*N)).image Prod.fst
  have csize : n ≤ C.card := by
    have tiny : ((cut E x N) \ C).card ≤ 1 := by
      apply card_le_one.mpr
      rintro ⟨a,b⟩ h ⟨i,j⟩ g
      have terminal (p q : Fin n) (e : (p,q) ∈ (cut E x N) \ C) :
          x p = N ∧ x q = 2*N := by
        obtain ⟨u,v⟩ := mem_sdiff.mp e
        have nq : ¬ x q < 2*N := fun t => v (mem_filter.mpr ⟨u,t⟩)
        obtain ⟨edge,l,_⟩ := mem_filter.mp u
        change x p ≤ N at l
        have := w.step p q edge
        omega
      obtain ⟨aa,bb⟩ := terminal a b h
      obtain ⟨ii,jj⟩ := terminal i j g
      exact Prod.ext (w.injective (aa.trans ii.symm)) (w.injective (bb.trans jj.symm))
    have sz : ((cut E x N) \ C).card + C.card = n+1 :=
      (card_sdiff_add_card_eq_card (filter_subset _ _)).trans w.first
    omega
  have lu : n ≤ L.card * U.card := by
    rw [← card_product]
    apply csize.trans
    apply card_le_card
    rintro ⟨i,j⟩ h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(w.inside i).1,
      (mem_filter.mp (mem_filter.mp h).1).2.1⟩,mem_image_of_mem Prod.snd h⟩
  have vr : n ≤ R.card * V.card := by
    rw [Nat.mul_comm,← card_product]
    apply w.last.1.trans
    apply card_le_card
    rintro ⟨i,j⟩ h
    exact mem_product.mpr ⟨mem_image_of_mem Prod.fst h,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp h).2.2,(w.inside j).2.le⟩⟩
  have left : Recover x U x := by
    intro j hj
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hj
    obtain ⟨e,t⟩ := mem_filter.mp h
    obtain ⟨edge,l,r⟩ := mem_filter.mp e
    change x i ≤ N at l
    change x j < 2*N at t
    have st := w.step i j edge
    rcases w.next i j edge with exit|⟨k,f,a⟩
    · omega
    refine ⟨i,k,by change 2*x j = _; omega,?_,fun _ => (w.step j k f).1⟩
    intro hi
    obtain ⟨p,hp,eq⟩ := mem_image.mp hi
    have gt : N < x p.2 := (mem_filter.mp (mem_filter.mp hp).1).2.2
    change p.2 = i at eq
    rw [eq] at gt
    omega
  have right : Recover x V (fun i => -x i) := by
    intro i hi
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hi
    obtain ⟨edge,l,r⟩ := mem_filter.mp h
    change 2*N < x j at r
    have st := w.step i j edge
    rcases w.prev i j edge with exit|⟨k,f,a⟩
    · omega
    refine ⟨j,k,by change 2*x i = _; omega,?_,fun _ => neg_lt_neg (w.step k i f).1⟩
    intro hj
    obtain ⟨p,hp,eq⟩ := mem_image.mp hj
    have le : x p.1 ≤ 2*N := (mem_filter.mp hp).2.1
    change p.1 = j at eq
    rw [eq] at le
    omega
  change ∃ S rank, Recover x S rank ∧ n ≤ L.card * S.card ∧ n ≤ R.card * S.card
  rcases le_total V.card U.card with h|h
  · exact ⟨U,x,left,lu,vr.trans (Nat.mul_le_mul_left _ h)⟩
  · exact ⟨V,_,right,lu.trans (Nat.mul_le_mul_left _ h),vr⟩

/-- Reconstruct any k forced by the smaller outer band. -/
theorem Model.profile_bits (m : Model G N x) (k : ℕ)
    (force : ∀ t : ℕ, n ≤ (band x 0 N).card * t →
      n ≤ (band x (2*N) (3*N)).card * t → k ≤ t) :
    Pack N x univ (2^k * 5^(n-k)) := by
  obtain ⟨F,w⟩ := local_iff.mpr ⟨G,m⟩
  obtain ⟨S,rank,h,a,b⟩ := w.many
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (force S.card a b)
  have t : Recover x T rank := by
    intro i hi
    obtain ⟨a,b,p,q,r⟩ := h i (sub hi)
    exact ⟨a,b,p,fun f => q (sub f),fun f => r (sub f)⟩
  simpa only [sz] using t.pack m.pos

theorem Model.three_bits (m : Model G N x) :
    Pack N x univ (8 * 5^(n-3)) := by
  obtain ⟨F,w⟩ := local_iff.mpr ⟨G,m⟩
  apply m.profile_bits 3
  intro t a b
  have mid : 0 < (band x N (2*N)).card := by
    by_contra! t
    have := w.profile.2.1
    rw [show (band x N (2*N)).card = 0 by omega,Nat.mul_zero] at this
    omega
  by_contra! e
  have := w.profile.1
  have := Nat.mul_le_mul_left (band x 0 N).card (show t ≤ 2 by omega)
  have := Nat.mul_le_mul_left (band x (2*N) (3*N)).card (show t ≤ 2 by omega)
  omega

/-- These bounds use the profile of the least-scale realization.
No preservation of the input profile by the shrinking map is needed. -/
theorem least_profile (h : Model G N x) :
    ∃ (M : ℤ) (y : Fin n → ℤ), Model G M y ∧
      ∀ k : ℕ, (∀ t : ℕ, n ≤ (band y 0 M).card * t →
        n ≤ (band y (2*M) (3*M)).card * t → k ≤ t) →
        M ≤ 5 * ((2^k * 5^(n-k) : ℕ) : ℤ) := by
  classical
  let P (j : ℕ) := ∃ y, Model G (j : ℤ) y
  have ex : ∃ j, P j := ⟨N.toNat,x,by rw [Int.toNat_of_nonneg h.pos.le]; exact h⟩
  obtain ⟨z,hz⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,z,hz,?_⟩
  intro k force
  by_contra! big
  obtain ⟨M,mp,mn,y,r⟩ := (hz.profile_bits k force).shrink hz big
  have p : P M.toNat := ⟨y,by rw [Int.toNat_of_nonneg mp.le]; exact r⟩
  have := Nat.find_min' ex p
  omega

theorem small_three (h : Model G N x) :
    ∃ M : ℤ, M ≤ 40 * (5 : ℤ)^(n-3) ∧ ∃ y, Model G M y := by
  classical
  let P (k : ℕ) := ∃ y, Model G (k : ℤ) y
  have ex : ∃ k, P k := ⟨N.toNat,x,by rw [Int.toNat_of_nonneg h.pos.le]; exact h⟩
  obtain ⟨z,hz⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,?_,z,hz⟩
  by_contra! big
  obtain ⟨M,mp,mn,y,r⟩ := hz.three_bits.shrink hz (by push_cast; omega)
  have p : P M.toNat := ⟨y,by rw [Int.toNat_of_nonneg mp.le]; exact r⟩
  have := Nat.find_min' ex p
  omega

def TriTest (r : ℕ) : Prop :=
  ∀ n < r, ∀ N : ℤ, 0 < N → N ≤ 40 * (5 : ℤ)^(n-3) →
    ∀ x : Fin n → ℤ, (∀ i, 0 < x i ∧ x i < 3*N) → Function.Injective x →
      (gaps N x).card ≤ n

theorem tri_iff (r : ℕ) : TriTest r ↔ Coverage r := by
  constructor
  · intro test n hn G N _ _ x model
    obtain ⟨M,b,y,m⟩ := small_three model
    exact ((graph_iff m.pos m.inside m.injective).mp ⟨G,m⟩).not_ge
      (test n hn M m.pos b y m.inside m.injective)
  · intro c n hn N hp _ x hi hx
    by_contra! t
    obtain ⟨G,m⟩ := (graph_iff hp hi hx).mpr t
    obtain ⟨M,b,y,u⟩ := small_model m
    exact c n hn G M u.pos b y u

theorem tri_threshold (test : TriTest 16) :
    IsLeast {m : ℕ | f3 m < m} 17 ∧ f3 17 = 16 ∧
    ∀ m, f3 m < m ↔ 17 ≤ m :=
  apex ((tri_iff 16).mp test)

end ThreeEdge
#print axioms ThreeEdge.Recover.pack
#print axioms ThreeEdge.Local.many
#print axioms ThreeEdge.Model.profile_bits
#print axioms ThreeEdge.least_profile
#print axioms ThreeEdge.Model.three_bits
#print axioms ThreeEdge.small_three
#print axioms ThreeEdge.tri_iff
#print axioms ThreeEdge.tri_threshold

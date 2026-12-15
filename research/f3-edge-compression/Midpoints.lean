import GapThreshold

/-! Use parity instead of a five-way residue bin at each recoverable midpoint. -/
set_option autoImplicit false
namespace ThreeEdge
open Finset Erdos650Three
set_option maxHeartbeats 800000
variable {n : ℕ} {N : ℤ} {x : Fin n → ℤ} {G : Graph n}

def Pack (N : ℤ) (x : Fin n → ℤ) (S : Finset (Fin n)) (B : ℕ) : Prop :=
  ∃ (c : ℕ → ℕ) (q : ℕ → Fin n → ℤ), (∀ t, c t < B) ∧
    ∀ u t, c u = c t → ∀ i ∈ S,
      let e := ((t : ℤ) - u) * x i - N * (q t i - q u i);
      -N < 5 * e ∧ 5 * e < N

theorem pack_base (pos : 0 < N) (S : Finset (Fin n)) : Pack N x S (5 ^ S.card) := by
  let r (t : ℕ) (i : Fin n) := ((t : ℤ) * x i) % N
  let b (t : ℕ) (i : Fin n) := (5 * r t i / N).toNat
  have bounds (t : ℕ) (i : Fin n) :
      (b t i : ℤ) * N ≤ 5 * r t i ∧ 5 * r t i < (b t i : ℤ) * N + N ∧ b t i < 5 := by
    have l : 0 ≤ r t i := Int.emod_nonneg _ pos.ne'
    have u : r t i < N := Int.emod_lt_of_pos _ pos
    have d : (b t i : ℤ) = 5 * r t i / N :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) pos.le)
    have a := Int.emod_add_mul_ediv (5 * r t i) N
    have m := Int.emod_nonneg (5 * r t i) pos.ne'
    have p := Int.emod_lt_of_pos (5 * r t i) pos
    have f : 5 * r t i / N < 5 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    rw [d, mul_comm]
    omega
  obtain ⟨c,hc,he⟩ := code S b (fun t i => (bounds t i).2.2)
  refine ⟨c,fun t i => (t : ℤ) * x i / N,hc,?_⟩
  intro u t eq i hi
  have h := bounds u i
  rw [he u t eq i hi] at h
  have g := bounds t i
  have e : ((t : ℤ) - u) * x i - N * ((t : ℤ) * x i / N - (u : ℤ) * x i / N) =
      r t i - r u i := by
    unfold r
    rw [Int.emod_def, Int.emod_def]
    ring
  dsimp only
  rw [e]
  omega

theorem Pack.mid {S : Finset (Fin n)} {B : ℕ} (p : Pack N x S B)
    {a b i : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hi : i ∉ S)
    (ap : 2 * x i = x a + x b) : Pack N x (insert i S) (2 * B) := by
  obtain ⟨c,q,hc,hq⟩ := p
  let z (t : ℕ) := q t a + q t b
  let bit (t : ℕ) := (z t % 2).toNat
  let r (t : ℕ) (j : Fin n) := if j = i then z t / 2 else q t j
  refine ⟨fun t => 2*c t + bit t,r,?_,?_⟩
  · intro t
    change 2*c t + bit t < 2*B
    have := hc t
    unfold bit
    omega
  intro u t h j hj
  change 2*c u + bit u = 2*c t + bit t at h
  unfold bit at h
  have eq : c u = c t := by omega
  rcases mem_insert.mp hj with hji|hj
  · subst j
    have ea := hq u t eq a ha
    have eb := hq u t eq b hb
    have par : 2 * (z t / 2 - z u / 2) = z t - z u := by omega
    have e : 2 * (((t : ℤ) - u) * x i - N * (z t / 2 - z u / 2)) =
        (((t : ℤ) - u) * x a - N * (q t a - q u a)) +
        (((t : ℤ) - u) * x b - N * (q t b - q u b)) := by
      have p1 := congrArg (fun w : ℤ => ((t : ℤ) - u) * w) ap
      have p2 := congrArg (fun w : ℤ => N * w) par
      dsimp only [z] at p1 p2 ⊢
      linarith only [p1,p2]
    simp only [r,if_pos rfl]
    dsimp only at ea eb
    omega
  · have ne : j ≠ i := fun hji => hi (hji ▸ hj)
    simpa only [r,if_neg ne] using hq u t eq j hj

theorem Pack.shrink {B : ℕ} (p : Pack N x univ B) (m : Model G N x)
    (large : 5 * (B : ℤ) < N) : ∃ M : ℤ, 0 < M ∧ M < N ∧ ∃ y, Model G M y := by
  obtain ⟨c,q,hc,hq⟩ := p
  have collision : ∃ u t : ℕ, u < t ∧ t ≤ B ∧ c u = c t := by
    by_contra! h
    let f : Fin (B+1) → Fin B := fun t => ⟨c t, hc t⟩
    have inj : Function.Injective f := by
      intro i j e
      have eq : c i = c j := congrArg Fin.val e
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with l|l|l
      · exact (h i j l (by omega) eq).elim
      · exact l
      exact (h j i l (by omega) eq.symm).elim
    have := Fintype.card_le_of_injective f inj
    simp at this
  obtain ⟨u,t,lt,le,eq⟩ := collision
  let M := N - ((t : ℤ) - u)
  have mp : 0 < M := by unfold M; omega
  have mn : M < N := by unfold M; omega
  let y (i : Fin n) := x i - (q t i - q u i)
  refine ⟨M,mp,mn,y,move m mp mn ?_⟩
  intro i
  have e := hq u t eq i (mem_univ i)
  dsimp only at e
  rw [show N * y i - M * x i = ((t : ℤ) - u) * x i - N * (q t i - q u i) by
    unfold y M
    ring]
  unfold M
  omega

/-- Even after one vertex is forbidden, an arithmetic triple remains.
Otherwise every distinguished gap is N or a distance to that vertex. -/
theorem Model.avoids (m : Model G N x) (v : Fin n) :
    ∃ i a b : Fin n, i ≠ v ∧ a ≠ v ∧ b ≠ v ∧ a ≠ i ∧ b ≠ i ∧
      2 * x i = x a + x b := by
  classical
  by_contra! none
  let d (j : Fin n) := if j = v then N else |x j - x v|
  have rep (k : Fin (n+1)) : ∃ j, d j = x (G.dst k) - x (G.src k) := by
    let i := G.src k
    let j := G.dst k
    change ∃ w, d w = x j - x i
    have e : G.edge i j := G.used k
    obtain ⟨l,r⟩ := m.step i j e
    by_cases iv : i = v
    · have jv : j ≠ v := by intro t; rw [iv,t] at l; omega
      exact ⟨j, by rw [iv]; simp [d,jv,abs_of_pos (show 0 < x j - x v by rw [iv] at l; omega)]⟩
    by_cases jv : j = v
    · refine ⟨i,?_⟩
      rw [jv] at l ⊢
      simp only [d,if_neg iv,abs_of_neg (show x i - x v < 0 by omega)]
      omega
    rcases m.prev i j e with h|⟨w,f,t⟩
    · rcases m.next i j e with u|⟨w,f,t⟩
      · exact ⟨v,by simp only [d,if_pos rfl]; omega⟩
      have lw := (m.step j w f).1
      by_cases wv : w = v
      · rw [wv] at t lw
        refine ⟨j,?_⟩
        simp only [d,if_neg jv,abs_of_neg (show x j - x v < 0 by omega)]
        omega
      exact (none j i w jv iv wv (by intro a; rw [a] at l; omega)
        (by intro a; rw [a] at lw; omega) (by omega)).elim
    · have lw := (m.step w i f).1
      by_cases wv : w = v
      · rw [wv] at t lw
        refine ⟨i,?_⟩
        simp only [d,if_neg iv,abs_of_pos (show 0 < x i - x v by omega)]
        omega
      exact (none i w j iv wv jv (by intro a; rw [a] at lw; omega)
        (by intro a; rw [a] at l; omega) (by omega)).elim
  choose f hf using rep
  have fi : Function.Injective f := by
    intro k l e
    apply m.different
    exact (hf k).symm.trans ((congrArg d e).trans (hf l))
  have := Fintype.card_le_of_injective f fi
  simp at this

theorem Model.two_bits (m : Model G N x) : Pack N x univ (2 * (2 * 5^(n-2))) := by
  obtain ⟨i,a,b,_,_,_,ai,bi,p⟩ := m.avoids (G.src 0)
  obtain ⟨j,c,d,ji,ci,di,cj,dj,q⟩ := m.avoids i
  let S := (univ.erase i).erase j
  have card : S.card = n - 2 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨ji,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have base : Pack N x S (5^(n-2)) := by rw [← card]; exact pack_base m.pos S
  have t : Pack N x (univ.erase i) (2 * 5^(n-2)) := by
    have h := base.mid (by simp [S,cj,ci] : c ∈ S) (by simp [S,dj,di] : d ∈ S)
      (by simp [S] : j ∉ S) q
    rwa [show insert j S = univ.erase i from insert_erase (mem_erase.mpr ⟨ji,mem_univ _⟩)] at h
  have h := t.mid (by simp [ai] : a ∈ univ.erase i) (by simp [bi] : b ∈ univ.erase i)
    (by simp : i ∉ univ.erase i) p
  rwa [insert_erase (mem_univ i)] at h

theorem small_two (h : Model G N x) :
    ∃ M : ℤ, M ≤ 20 * (5 : ℤ)^(n-2) ∧ ∃ y, Model G M y := by
  classical
  let P (k : ℕ) := ∃ y, Model G (k : ℤ) y
  have ex : ∃ k, P k := ⟨N.toNat,x,by rw [Int.toNat_of_nonneg h.pos.le]; exact h⟩
  obtain ⟨z,hz⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,?_,z,hz⟩
  by_contra! big
  obtain ⟨M,mp,mn,y,r⟩ := hz.two_bits.shrink hz (by push_cast; omega)
  have p : P M.toNat := ⟨y,by rw [Int.toNat_of_nonneg mp.le]; exact r⟩
  have := Nat.find_min' ex p
  omega

def ShortTest (r : ℕ) : Prop :=
  ∀ n < r, ∀ N : ℤ, 0 < N → N ≤ 20 * (5 : ℤ)^(n-2) →
    ∀ x : Fin n → ℤ, (∀ i, 0 < x i ∧ x i < 3*N) → Function.Injective x →
      (gaps N x).card ≤ n

theorem short_iff (r : ℕ) : ShortTest r ↔ Coverage r := by
  constructor
  · intro test n hn G N _ _ x model
    obtain ⟨M,b,y,m⟩ := small_two model
    exact ((graph_iff m.pos m.inside m.injective).mp ⟨G,m⟩).not_ge
      (test n hn M m.pos b y m.inside m.injective)
  · intro c n hn N hp _ x hi hx
    by_contra! t
    obtain ⟨G,m⟩ := (graph_iff hp hi hx).mpr t
    obtain ⟨M,b,y,u⟩ := small_model m
    exact c n hn G M u.pos b y u

theorem short_threshold (test : ShortTest 16) :
    IsLeast {m : ℕ | f3 m < m} 17 ∧ f3 17 = 16 ∧
    ∀ m, f3 m < m ↔ 17 ≤ m :=
  apex ((short_iff 16).mp test)

end ThreeEdge
#print axioms ThreeEdge.Model.avoids
#print axioms ThreeEdge.Model.two_bits
#print axioms ThreeEdge.small_two
#print axioms ThreeEdge.short_iff
#print axioms ThreeEdge.short_threshold
